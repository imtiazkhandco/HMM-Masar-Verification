import base64
import csv
import io
import json
import multiprocessing
import os
import re
import ssl
import subprocess
import tempfile
import threading
import time
import tkinter as tk
import urllib.error
import urllib.request
from concurrent.futures import ProcessPoolExecutor, as_completed
from datetime import datetime
from tkinter import ttk, filedialog, messagebox, simpledialog
from urllib.parse import quote
from PIL import Image, ImageTk, ImageOps, ImageEnhance
from openpyxl import load_workbook, Workbook
from playwright.sync_api import sync_playwright

APP_VERSION = "1.0.23"
GITHUB_REPO = "imtiazkhandco/HMM-Masar-Verification"
GITHUB_BRANCH = "main"
GITHUB_RAW_URL = f"https://raw.githubusercontent.com/{GITHUB_REPO}/{GITHUB_BRANCH}/data_with_pdf_comparison.py"
LICENSE_FILE_PATH = "licenses.json"
LICENSE_URL = f"https://raw.githubusercontent.com/{GITHUB_REPO}/{GITHUB_BRANCH}/{LICENSE_FILE_PATH}"

APP_DATA_DIR = os.path.join(os.path.expanduser("~"), "MasarHmsVerifier")
LOCAL_SCRIPT_PATH = os.path.join(APP_DATA_DIR, "data_with_pdf_comparison.py")
LOCAL_LICENSE_FILE = os.path.join(APP_DATA_DIR, "license.key")
LOCAL_ADMIN_TOKEN_FILE = os.path.join(APP_DATA_DIR, "github_admin.token")
LAST_PATHS_FILE = os.path.join(APP_DATA_DIR, "last_paths.json")

try:
    import pymupdf as fitz
except Exception:
    try:
        import fitz
    except Exception:
        fitz = None

try:
    from pypdf import PdfReader
except Exception:
    PdfReader = None

try:
    from rapidocr_onnxruntime import RapidOCR
    _RAPID_OCR = RapidOCR()
except Exception:
    _RAPID_OCR = None

try:
    import pytesseract
except Exception:
    pytesseract = None

HMS_PORTAL_URL = "https://hajj.mora.gov.pk/admin/masar/applicants"
HMS_EDIT_DETAILS_URL = "https://hajj.mora.gov.pk/admin/applicants/edit-details?search={cnic}"
NUSUK_MASAR_URL = "https://masar.nusuk.sa/pub/login"
LIVE_DOWNLOAD_DIR = os.path.join(os.getcwd(), "live_masar_exports")
OUT_XLSX = "masar_hms_live_verification.xlsx"
OUT_CSV = "masar_hms_live_verification.csv"
COMMENTS_FILE = "saved_comments.json"

DEFAULT_AUDIT_REASON = "name changed as per passport"
DEFAULT_AUDIT_REASON_WITH_PP = "name and passport changed as per passport"

DEFAULT_COMMENTS = [
    "VERIFIED MATCH",
    "NAME SPELLING MISMATCH",
    "UPDATED ON MASAR",
    "MASAR UPDATED",
    "UPDATED ON HMS",
    "OLD PP UPLOADED",
    "PP UPDATION REQUIRED",
    "NOT IN MASAR LIVE",
]

MASAR_EXPORT_HEADERS = [
    "Applicant Number",
    "Pilgrim Name",
    "Service Provider Company",
    "Visa Status",
    "MOFA Application Number",
    "Group Reference Number",
    "Passport number",
    "Visa Number",
    "Fingerprint Status",
    "Permit ID",
]

# Pakistani passports = 2 letters + 7 digits (9 chars total); older/foreign 1-letter = 1 letter + 7-8 digits
PASSPORT_RE = re.compile(r"\b([A-Z]{2}\d{7}|[A-Z]\d{7,8})\b")
MOFA_RE = re.compile(r"\b(\d{7,10})\b")
VISA_RE = re.compile(r"\b(New|Draft|Cancelled|Canceled|Issued|Rejected|Pending|Approved)\b", re.IGNORECASE)
GROUP_CODES = {"FSD", "ISB", "KHI", "RYK", "SKT", "LAHORE", "LHR", "MLN"}

_CAPTURED_MASAR_REQ: dict | None = None


# ==============================================================================
# SSL-SAFE URL HELPER (FALLBACK FOR MISSING LOCAL ISSUER CERTS)
# ==============================================================================

def _open_url_safe(req_or_url, timeout: int = 10):
    """Opens a URL or urllib Request, falling back to an unverified SSL context if local certs fail."""
    if isinstance(req_or_url, str):
        req = urllib.request.Request(req_or_url, headers={"Cache-Control": "no-cache"})
    else:
        req = req_or_url
    try:
        return urllib.request.urlopen(req, timeout=timeout)
    except urllib.error.URLError as e:
        if "CERTIFICATE_VERIFY_FAILED" in str(e):
            ctx = ssl._create_unverified_context()
            return urllib.request.urlopen(req, timeout=timeout, context=ctx)
        raise


# ==============================================================================
# ONLINE LICENSE KEY, OFFICE HOURS, SUPER ADMIN & LAST-USED PATHS
# ==============================================================================

def fetch_online_licenses() -> dict:
    with _open_url_safe(f"{LICENSE_URL}?t={int(time.time())}", timeout=8) as resp:
        return json.loads(resp.read().decode("utf-8"))


def is_within_allowed_hours(entry: dict) -> tuple[bool, str]:
    """
    Returns (allowed, message). Super admins and keys with allow_after_hours=True bypass the time window.
    """
    if str(entry.get("role", "operator")).lower() == "super":
        return True, ""
    if entry.get("allow_after_hours") is True:
        return True, ""

    start_str = str(entry.get("start_hour", "08:00")).strip()
    end_str = str(entry.get("end_hour", "16:00")).strip()
    try:
        sh, sm = (int(x) for x in start_str.split(":"))
        eh, em = (int(x) for x in end_str.split(":"))
        now = datetime.now()
        now_mins = now.hour * 60 + now.minute
        start_mins = sh * 60 + sm
        end_mins = eh * 60 + em
        if start_mins <= now_mins < end_mins:
            return True, ""
        return False, (
            f"Not Office Timing.\n\n"
            f"Your allowed working hours are {start_str} to {end_str}.\n"
            f"Current system time: {now.strftime('%I:%M %p')}.\n\n"
            f"Please contact Imtiaz Khan IT Cell if you need after-hours permission."
        )
    except Exception:
        return True, ""


def verify_or_prompt_license(root: tk.Tk) -> tuple[bool, str]:
    saved_key = ""
    if os.path.isfile(LOCAL_LICENSE_FILE):
        try:
            with open(LOCAL_LICENSE_FILE, "r", encoding="utf-8") as f:
                saved_key = f.read().strip().upper()
        except Exception:
            saved_key = ""

    try:
        licenses = fetch_online_licenses()
    except Exception as e:
        if saved_key:
            return True, "operator"
        messagebox.showerror("Connection Error", f"Could not verify license key online:\n{e}")
        return False, ""

    if saved_key:
        entry = licenses.get(saved_key)
        if entry and entry.get("enabled") is True:
            time_ok, time_msg = is_within_allowed_hours(entry)
            if not time_ok:
                messagebox.showwarning("Not Office Timing", time_msg, parent=root)
                return False, ""
            return True, str(entry.get("role", "operator")).lower()
        messagebox.showerror(
            "License Disabled",
            f"Your key ({saved_key}) has been disabled by the administrator.\n\nContact Imtiaz Khan IT Cell."
        )
        return False, ""

    for _ in range(3):
        key = simpledialog.askstring(
            "Activation Required",
            "Enter your One-Time Activation Key:\n(Provided by Imtiaz Khan IT Cell)",
            parent=root,
        )
        if key is None:
            return False, ""
        key = key.strip().upper()
        entry = licenses.get(key)
        if entry and entry.get("enabled") is True:
            time_ok, time_msg = is_within_allowed_hours(entry)
            if not time_ok:
                messagebox.showwarning("Not Office Timing", time_msg, parent=root)
                return False, ""
            os.makedirs(os.path.dirname(LOCAL_LICENSE_FILE), exist_ok=True)
            with open(LOCAL_LICENSE_FILE, "w", encoding="utf-8") as f:
                f.write(key)
            role = str(entry.get("role", "operator")).lower()
            messagebox.showinfo(
                "Activated",
                f"Welcome {entry.get('operator', '')}!\n"
                f"Role: {'SUPER ADMIN' if role == 'super' else 'Operator'}\nLicense activated successfully."
            )
            return True, role
        messagebox.showwarning(
            "Invalid or Disabled Key",
            f"Key '{key}' is invalid or currently disabled.\nPlease try again or contact IT Cell."
        )
    return False, ""


def load_last_paths() -> dict:
    if os.path.isfile(LAST_PATHS_FILE):
        try:
            with open(LAST_PATHS_FILE, "r", encoding="utf-8") as f:
                return json.load(f)
        except Exception:
            pass
    return {"masar_path": "", "cnic_path": ""}


def save_last_paths(masar_path: str = "", cnic_path: str = ""):
    data = load_last_paths()
    if masar_path:
        data["masar_path"] = masar_path
    if cnic_path:
        data["cnic_path"] = cnic_path
    try:
        os.makedirs(APP_DATA_DIR, exist_ok=True)
        with open(LAST_PATHS_FILE, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2)
    except Exception:
        pass


def clean_passport(val: str) -> str:
    compact = re.sub(r"[^A-Z0-9]", "", str(val or "").upper())
    m = PASSPORT_RE.search(compact)
    return m.group(1) if m else compact


def normalize_cnic(val: str) -> str:
    digits = re.sub(r"\D", "", str(val or ""))
    return digits if len(digits) == 13 else ""


def format_cnic_hyphen(val: str) -> str:
    digits = normalize_cnic(val)
    if len(digits) == 13:
        return f"{digits[:5]}-{digits[5:12]}-{digits[12]}"
    return str(val or "").strip()


def normalize_name(name: str) -> str:
    cleaned = re.sub(r"[^A-Z\s]", " ", str(name or "").upper())
    return re.sub(r"\s+", " ", cleaned).strip()


def strip_trailing_group_ref(name_str: str, existing_group: str = "") -> tuple[str, str]:
    cleaned_name = normalize_name(name_str)
    group_ref = existing_group.strip().upper()
    if group_ref in ("-", "—", "NONE"):
        group_ref = ""

    tokens = cleaned_name.split()
    if len(tokens) >= 2 and tokens[-1] in GROUP_CODES:
        if not group_ref:
            group_ref = tokens[-1]
        cleaned_name = " ".join(tokens[:-1])

    return cleaned_name, group_ref


def collapse_repeated_name_parts(name_str: str) -> str:
    norm = normalize_name(name_str)
    if not norm:
        return ""

    tokens = norm.split()
    dedup_consec = []
    for tok in tokens:
        if not dedup_consec or dedup_consec[-1] != tok:
            dedup_consec.append(tok)

    n = len(dedup_consec)
    if n >= 2 and n % 2 == 0:
        half = n // 2
        if dedup_consec[:half] == dedup_consec[half:]:
            dedup_consec = dedup_consec[:half]

    if len(dedup_consec) >= 3:
        first_joined = "".join(dedup_consec[:-1])
        if first_joined == dedup_consec[-1]:
            dedup_consec = dedup_consec[:-1]

    return " ".join(dedup_consec)


def names_match(masar_name: str, given_name: str, surname: str) -> bool:
    m_norm = normalize_name(masar_name)
    g_norm = normalize_name(given_name)
    s_norm = normalize_name(surname)

    if not m_norm or (not g_norm and not s_norm):
        return False

    combo1 = normalize_name(f"{g_norm} {s_norm}")
    combo2 = normalize_name(f"{s_norm} {g_norm}")

    if m_norm in (combo1, combo2, g_norm, s_norm):
        return True

    m_tokens = sorted(m_norm.split())
    c_tokens = sorted(combo1.split())
    if m_tokens and m_tokens == c_tokens:
        return True

    m_collapsed = collapse_repeated_name_parts(m_norm)
    c1_collapsed = collapse_repeated_name_parts(combo1)
    c2_collapsed = collapse_repeated_name_parts(combo2)

    if m_collapsed and m_collapsed in (c1_collapsed, c2_collapsed):
        return True

    if m_collapsed and sorted(m_collapsed.split()) == sorted(c1_collapsed.split()):
        return True

    m_compact = m_norm.replace(" ", "")
    c1_compact = combo1.replace(" ", "")
    c2_compact = combo2.replace(" ", "")
    if m_compact and m_compact in (c1_compact * 2, c2_compact * 2):
        return True

    return False


# ==============================================================================
# PASSPORT MRZ (ICAO TD3) SURNAME, GIVEN NAME & PASSPORT NO EXTRACTOR
# ==============================================================================

def _parse_mrz_text_lines(raw_text: str) -> tuple[str, str, str]:
    if not raw_text:
        return "", "", ""

    given = ""
    surname = ""
    passport_no = ""

    lines = [re.sub(r"\s+", "", ln.upper()).replace("«", "<<").replace("‹", "<") for ln in raw_text.splitlines() if ln.strip()]

    for ln in lines:
        m_pp = re.search(r"\b([A-Z]{2}\d{7}|[A-Z]\d{7,8})\d<*PAK", ln)
        if m_pp:
            passport_no = clean_passport(m_pp.group(1))
            break
    if not passport_no:
        for ln in lines:
            if "PAK" in ln and "<<" not in ln:
                m_pp2 = PASSPORT_RE.search(ln)
                if m_pp2:
                    passport_no = clean_passport(m_pp2.group(1))
                    break

    candidates = [ln for ln in lines if "<<" in ln and (ln.startswith("P") or "PAK" in ln[:8] or len(ln) >= 24)]
    if not candidates:
        merged = "".join(lines)
        m = re.search(r"P[A-Z<][A-Z]{3}([A-Z<]{2,39}<<[A-Z<]{2,39})", merged)
        if m:
            candidates.append("P<PAK" + m.group(1))

    for line in candidates:
        m_prefix = re.search(r"P[<A-Z][A-Z]{3}([A-Z0-9<]+)", line)
        name_zone = m_prefix.group(1) if m_prefix else line

        if "<<" not in name_zone:
            continue

        parts = name_zone.split("<<", 1)
        raw_surname = parts[0]
        raw_given = re.split(r"<{3,}|[0-9]{2,}", parts[1])[0]

        surname = re.sub(r"\s+", " ", re.sub(r"[^A-Z]", " ", raw_surname.replace("<", " "))).strip()
        given = re.sub(r"\s+", " ", re.sub(r"[^A-Z]", " ", raw_given.replace("<", " "))).strip()

        if given or surname:
            break

    return given, surname, passport_no


def _ocr_image_windows_winrt(img_path: str) -> str:
    ps_script = (
        "Add-Type -AssemblyName System.Runtime.WindowsRuntime; "
        "$null = [Windows.Storage.StorageFile, Windows.Storage, ContentType=WindowsRuntime]; "
        "$null = [Windows.Graphics.Imaging.BitmapDecoder, Windows.Graphics, ContentType=WindowsRuntime]; "
        "$null = [Windows.Media.Ocr.OcrEngine, Windows.Foundation, ContentType=WindowsRuntime]; "
        "Function Await($WinRtTask, $ResultType) { "
        "  $asTaskGeneric = ([System.WindowsRuntimeSystemExtensions].GetMethods() | ? { $_.Name -eq 'AsTask' -and $_.GetParameters().Count -eq 1 -and $_.GetParameters()[0].ParameterType.Name -eq 'IAsyncOperation`1' })[0]; "
        "  $asTask = $asTaskGeneric.MakeGenericMethod($ResultType); "
        "  $netTask = $asTask.Invoke($null, @($WinRtTask)); "
        "  $netTask.Wait(-1) | Out-Null; "
        "  $netTask.Result "
        "} "
        f"$file = Await ([Windows.Storage.StorageFile]::GetFileFromPathAsync('{img_path}')) ([Windows.Storage.StorageFile]); "
        "$stream = Await ($file.OpenAsync([Windows.Storage.FileAccessMode]::Read)) ([Windows.Storage.Streams.IRandomAccessStream]); "
        "$decoder = Await ([Windows.Graphics.Imaging.BitmapDecoder]::CreateAsync($stream)) ([Windows.Graphics.Imaging.BitmapDecoder]); "
        "$bitmap = Await ($decoder.GetSoftwareBitmapAsync()) ([Windows.Graphics.Imaging.SoftwareBitmap]); "
        "$engine = [Windows.Media.Ocr.OcrEngine]::TryCreateFromUserProfileLanguages(); "
        "$res = Await ($engine.RecognizeAsync($bitmap)) ([Windows.Media.Ocr.OcrResult]); "
        "$res.Lines | ForEach-Object { $_.Text }"
    )
    creation_flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    proc = subprocess.run(
        ["powershell", "-NoProfile", "-NonInteractive", "-Command", ps_script],
        capture_output=True,
        text=True,
        timeout=12,
        creationflags=creation_flags,
    )
    return proc.stdout or ""


def extract_mrz_from_scan_bytes(scan_bytes: bytes) -> tuple[str, str, str]:
    if not scan_bytes:
        return "", "", ""

    try:
        pil_img = Image.open(io.BytesIO(scan_bytes)).convert("RGB")
    except Exception:
        return "", "", ""

    crops = []
    for rot in (0, 180):
        rotated = pil_img if rot == 0 else pil_img.rotate(180, expand=True)
        rw, rh = rotated.size
        bottom_band = rotated.crop((0, int(rh * 0.55), rw, rh))
        gray = ImageOps.grayscale(bottom_band)
        enhanced = ImageEnhance.Contrast(gray).enhance(2.0)
        if enhanced.width < 1200:
            scale = 1200 / max(1, enhanced.width)
            enhanced = enhanced.resize((int(enhanced.width * scale), int(enhanced.height * scale)), Image.Resampling.LANCZOS)
        crops.append(enhanced)
        if rot == 0:
            crops.append(rotated)

    best_given, best_surname, best_pp = "", "", ""
    for img_cand in crops:
        ocr_text = ""
        if _RAPID_OCR is not None:
            try:
                buf = io.BytesIO()
                img_cand.save(buf, format="PNG")
                res, _ = _RAPID_OCR(buf.getvalue())
                if res:
                    ocr_text = "\n".join(item[1] for item in res)
            except Exception:
                ocr_text = ""

        if not ocr_text and pytesseract is not None:
            try:
                ocr_text = pytesseract.image_to_string(img_cand, config="--psm 6")
            except Exception:
                ocr_text = ""

        if not ocr_text and os.name == "nt":
            tmp_path = None
            try:
                with tempfile.NamedTemporaryFile(suffix=".png", delete=False) as tf:
                    tmp_path = tf.name
                img_cand.save(tmp_path, format="PNG")
                ocr_text = _ocr_image_windows_winrt(tmp_path)
            except Exception:
                ocr_text = ""
            finally:
                if tmp_path and os.path.isfile(tmp_path):
                    try:
                        os.remove(tmp_path)
                    except Exception:
                        pass

        given, surname, pp = _parse_mrz_text_lines(ocr_text)
        if given or surname:
            best_given, best_surname = given, surname
        if pp:
            best_pp = pp
        if (best_given or best_surname) and best_pp:
            break

    return best_given, best_surname, best_pp


# ==============================================================================
# NAVIGATION-SAFE LIVE MASAR API FETCHER (PASSIVE ATTACH + 10 RESTRICTED COLUMNS)
# ==============================================================================

MASAR_SINGLE_BATCH_JS = """
async ({ url, method, headers, bodyObj }) => {
  const cleanHeaders = {};
  for (const [k, v] of Object.entries(headers || {})) {
    const lk = k.toLowerCase();
    if (!lk.startsWith(':') && lk !== 'content-length' && lk !== 'host' && lk !== 'connection') {
      cleanHeaders[k] = v;
    }
  }
  const resp = await window.fetch(url, {
    method: method || 'POST',
    headers: cleanHeaders,
    body: JSON.stringify(bodyObj),
    credentials: 'include'
  });
  if (!resp.ok) {
    throw new Error('HTTP ' + resp.status);
  }
  return await resp.json();
}
"""


def _extract_list_and_total_py(node) -> tuple[list[dict], int]:
    best_list: list[dict] = []
    total = 0

    def _walk(obj):
        nonlocal best_list, total
        if isinstance(obj, list):
            if len(obj) > len(best_list) and obj and isinstance(obj[0], dict):
                best_list = obj
            return
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(v, (int, float)) and not isinstance(v, bool) and re.search(r"total|count|records|elements", k, re.I):
                    if int(v) > total:
                        total = int(v)
                elif isinstance(v, (dict, list)):
                    _walk(v)

    _walk(node)
    return best_list, total


def _normalize_masar_dto_row(r: dict) -> dict[str, str]:
    bio = r.get("hasBiometric")
    fp_str = "Yes" if bio is True or str(bio).lower() == "true" else "No"
    return {
        "Applicant Number": str(r.get("id") or "").strip(),
        "Pilgrim Name": str(r.get("fullNameEn") or r.get("fullNameAr") or "").strip(),
        "Service Provider Company": str(r.get("spcMeccaNameEn") or r.get("spcMeccaNameAr") or "").strip(),
        "Visa Status": str(r.get("stateNameEn") or r.get("stateNameAr") or "").strip(),
        "MOFA Application Number": str(r.get("applicationNo") or "").strip(),
        "Group Reference Number": str(r.get("groupReference") or "").strip(),
        "Passport number": str(r.get("passportNo") or "").strip(),
        "Visa Number": str(r.get("adVisaNumber") or "").strip(),
        "Fingerprint Status": fp_str,
        "Permit ID": str(r.get("permitNo") or "").strip(),
    }


def fetch_masar_live_via_console_api(masar_page, save_dir: str = LIVE_DOWNLOAD_DIR, status_cb=None) -> tuple[dict[str, dict], str]:
    global _CAPTURED_MASAR_REQ
    os.makedirs(save_dir, exist_ok=True)
    context = masar_page.context

    def _on_request(req):
        global _CAPTURED_MASAR_REQ
        try:
            if "list-normal-labour-applicants" in req.url and req.method.upper() == "POST":
                _CAPTURED_MASAR_REQ = {
                    "url": req.url,
                    "method": "POST",
                    "headers": req.all_headers(),
                    "body": req.post_data or "",
                }
        except Exception:
            pass

    masar_page.on("request", _on_request)

    try:
        if not _CAPTURED_MASAR_REQ:
            if status_cb:
                status_cb("Triggering table refresh on Masar to capture Pilgrims API...")

            clicked = False
            for sel in ["button:has(i.pi-refresh)", "button:has(.fa-refresh)", "button:has(svg[data-icon='sync'])"]:
                btn = masar_page.locator(sel).first
                if btn.count() > 0 and btn.is_visible():
                    btn.click(timeout=5000)
                    clicked = True
                    break

            if not clicked and status_cb:
                status_cb("Click the green Refresh (↻) button above the Masar Pilgrims table now...")

            deadline = time.time() + 25
            while not _CAPTURED_MASAR_REQ and time.time() < deadline:
                masar_page.wait_for_timeout(250)

        if not _CAPTURED_MASAR_REQ:
            raise RuntimeError(
                "Could not capture 'list-normal-labour-applicants'. Open Pilgrims List on Masar and click Refresh (↻) once."
            )

        cap = _CAPTURED_MASAR_REQ
        batch_size = 2000
        base_body = (
            json.loads(cap["body"])
            if cap["body"] and cap["body"].strip().startswith("{")
            else {"limit": batch_size, "offset": 0, "filterList": []}
        )

        clean_headers = {
            k: v for k, v in (cap["headers"] or {}).items()
            if not k.startswith(":") and k.lower() not in ("content-length", "host", "connection")
        }

        offset = 0
        all_records: list[dict] = []

        while True:
            # filterList must be empty: a passport filter left on the page would return 1 record
            batch_body = {**base_body, "filterList": [], "limit": batch_size, "offset": offset}
            if status_cb:
                status_cb(f"Fetching Masar API batch offset={offset} (limit={batch_size}, collected {len(all_records):,})...")

            json_data = None
            try:
                api_resp = context.request.post(
                    cap["url"],
                    headers=clean_headers,
                    data=json.dumps(batch_body),
                    timeout=60000,
                )
                if api_resp.ok:
                    json_data = api_resp.json()
            except Exception:
                json_data = None

            if json_data is None:
                for attempt in range(3):
                    try:
                        json_data = masar_page.evaluate(
                            MASAR_SINGLE_BATCH_JS,
                            {"url": cap["url"], "method": "POST", "headers": clean_headers, "bodyObj": batch_body},
                        )
                        break
                    except Exception as eval_err:
                        if "Execution context was destroyed" in str(eval_err) and attempt < 2:
                            try:
                                masar_page.wait_for_load_state("domcontentloaded", timeout=15000)
                            except Exception:
                                pass
                            time.sleep(1.0)
                            continue
                        raise

            resp_obj = (json_data or {}).get("response") or json_data or {}
            if isinstance(resp_obj, dict) and resp_obj.get("traceError") == "bot":
                raise RuntimeError(
                    "Masar WAF blocked the request ('traceError: bot'). "
                    "Ensure you logged into Masar in regular Chrome first and refresh the Masar page."
                )

            data_node = resp_obj.get("data") or {}
            batch_list = data_node.get("content") if isinstance(data_node, dict) else data_node
            if not isinstance(batch_list, list) or not batch_list:
                batch_list, total = _extract_list_and_total_py(json_data)
            else:
                total = int(data_node.get("totalElements") or data_node.get("totalCount") or 0)

            if not batch_list:
                break

            all_records.extend(batch_list)
            if total and len(all_records) >= total:
                break

            offset += len(batch_list)
            time.sleep(0.4)

        if not all_records:
            raise RuntimeError("Masar API returned 0 pilgrim records. Ensure Pilgrims List is open.")

        restricted_rows = [_normalize_masar_dto_row(r) for r in all_records]

        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        saved_csv = os.path.join(save_dir, f"masar_live_api_{stamp}_{len(restricted_rows)}.csv")

        with open(saved_csv, mode="w", encoding="utf-8-sig", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=MASAR_EXPORT_HEADERS)
            writer.writeheader()
            writer.writerows(restricted_rows)

        by_passport = index_flat_records_by_passport(restricted_rows)
        return by_passport, saved_csv
    finally:
        try:
            masar_page.remove_listener("request", _on_request)
        except Exception:
            pass


def index_flat_records_by_passport(restricted_rows: list[dict]) -> dict[str, dict]:
    by_passport = {}
    for row in restricted_rows:
        pp = clean_passport(row.get("Passport number", ""))
        if not pp:
            continue
        p_name, clean_grp = strip_trailing_group_ref(
            row.get("Pilgrim Name", ""),
            row.get("Group Reference Number", ""),
        )
        by_passport[pp] = {
            "name": p_name,
            "passport": pp,
            "mofa": re.sub(r"\D", "", row.get("MOFA Application Number", "")),
            "group": clean_grp,
            "visa_status": row.get("Visa Status", "").strip(),
        }
    return by_passport


# ==============================================================================
# MULTI-SHEET EXCEL / CSV / PDF LOCAL FILE PARSERS & IN-PLACE CSV UPDATERS
# ==============================================================================

def _parse_text_block_fallback(text: str) -> list[list[str]]:
    rows = []
    for raw_line in text.splitlines():
        line = re.sub(r"\s+", " ", raw_line).strip()
        if not line or "Pilgrim Name" in line or "Applicant Number" in line:
            continue
        p_match = PASSPORT_RE.search(line)
        if not p_match:
            continue
        pp = p_match.group(1).upper()
        before_pp = line[:p_match.start()].strip()
        after_pp = line[p_match.end():].strip()

        nums = MOFA_RE.findall(before_pp)
        app_no = nums[0] if len(nums) >= 1 else ""
        mofa_no = nums[1] if len(nums) >= 2 else (nums[0] if nums else "")

        name_part = before_pp
        if app_no:
            name_part = name_part.replace(app_no, " ", 1)
        if mofa_no:
            name_part = name_part.replace(mofa_no, " ", 1)

        p_name, group_ref = strip_trailing_group_ref(name_part)
        visa_m = VISA_RE.search(after_pp)
        visa_status = visa_m.group(1) if visa_m else ""
        rows.append([app_no, p_name, mofa_no, group_ref, pp, visa_status])
    return rows


def _extract_page_by_coordinates(page) -> list[list[str]]:
    words = page.get_text("words")
    if not words:
        return []

    header_y = None
    col_x = {}
    for w in words:
        txt = w[4].lower()
        if txt in ("pilgrim", "mofa", "passport"):
            header_y = w[1]
            break

    if header_y is not None:
        for w in words:
            if abs(w[1] - header_y) <= 8:
                txt = w[4].lower()
                if txt == "applicant" and "app" not in col_x:
                    col_x["app"] = w[0]
                elif txt == "pilgrim" and "name" not in col_x:
                    col_x["name"] = w[0]
                elif txt == "mofa" and "mofa" not in col_x:
                    col_x["mofa"] = w[0]
                elif txt == "reference" and "group" not in col_x:
                    col_x["group"] = w[0] - 25
                elif txt == "passport" and "pp" not in col_x:
                    col_x["pp"] = w[0]
                elif txt == "visa" and "visa" not in col_x:
                    col_x["visa"] = w[0]

    sorted_words = sorted(words, key=lambda item: (round(item[1] / 4.0), item[0]))
    visual_lines = []
    curr_line = []
    curr_y = None

    for w in sorted_words:
        if header_y is not None and w[1] <= header_y + 6:
            continue
        if curr_y is None or abs(w[1] - curr_y) <= 4.5:
            curr_line.append(w)
            if curr_y is None:
                curr_y = w[1]
        else:
            visual_lines.append(sorted(curr_line, key=lambda item: item[0]))
            curr_line = [w]
            curr_y = w[1]
    if curr_line:
        visual_lines.append(sorted(curr_line, key=lambda item: item[0]))

    if {"name", "mofa", "group", "pp"}.issubset(col_x.keys()):
        x_name_start = col_x["name"] - 5
        x_mofa_start = col_x["mofa"] - 10
        x_group_start = col_x["group"] - 10
        x_pp_start = col_x["pp"] - 10
        x_visa_start = col_x.get("visa", x_pp_start + 80) - 10

        extracted = []
        for line_words in visual_lines:
            line_str = " ".join(w[4] for w in line_words)
            p_m = PASSPORT_RE.search(line_str.upper())
            if not p_m:
                continue

            app_tokens, name_tokens, mofa_tokens, group_tokens, pp_tokens, visa_tokens = [], [], [], [], [], []
            for w in line_words:
                x0, tok = w[0], w[4]
                if x0 < x_name_start:
                    app_tokens.append(tok)
                elif x0 < x_mofa_start:
                    name_tokens.append(tok)
                elif x0 < x_group_start:
                    mofa_tokens.append(tok)
                elif x0 < x_pp_start:
                    group_tokens.append(tok)
                elif x0 < x_visa_start:
                    pp_tokens.append(tok)
                else:
                    visa_tokens.append(tok)

            app_no = re.sub(r"\D", "", "".join(app_tokens))
            mofa_no = re.sub(r"\D", "", "".join(mofa_tokens))
            pp = clean_passport("".join(pp_tokens)) or p_m.group(1).upper()
            raw_group = " ".join(group_tokens).strip().upper()
            if raw_group in ("-", "—", "NONE"):
                raw_group = ""
            p_name, group_ref = strip_trailing_group_ref(" ".join(name_tokens), raw_group)

            visa_m = VISA_RE.search(" ".join(visa_tokens))
            visa_status = visa_m.group(1) if visa_m else ""

            if pp:
                extracted.append([app_no, p_name, mofa_no, group_ref, pp, visa_status])
        if extracted:
            return extracted

    return _parse_text_block_fallback(page.get_text("text", sort=True))


def _worker_extract_page_chunk(args: tuple[str, int, int]) -> tuple[int, list[list[str]]]:
    pdf_path, start_page, end_page = args
    chunk_rows = []
    if fitz is not None:
        doc = fitz.open(pdf_path)
        for p_idx in range(start_page, end_page):
            chunk_rows.extend(_extract_page_by_coordinates(doc[p_idx]))
        doc.close()
    elif PdfReader is not None:
        reader = PdfReader(pdf_path)
        for p_idx in range(start_page, end_page):
            txt = reader.pages[p_idx].extract_text() or ""
            chunk_rows.extend(_parse_text_block_fallback(txt))
    return (end_page - start_page), chunk_rows


def read_tabular_file(file_path: str) -> list[list[str]]:
    ext = os.path.splitext(file_path)[1].lower()
    rows = []
    if ext in (".xlsx", ".xls"):
        wb = load_workbook(file_path, read_only=True, data_only=True)
        header_captured = False
        for ws in wb.worksheets:
            for r_idx, r in enumerate(ws.iter_rows(values_only=True)):
                if not r or not any(v is not None and str(v).strip() != "" for v in r):
                    continue
                str_row = ["" if v is None else str(v).strip() for v in r]
                if r_idx == 0 and "applicant number" in " ".join(c.lower() for c in str_row):
                    if header_captured:
                        continue
                    header_captured = True
                rows.append(str_row)
        wb.close()
        return rows

    raw_text = None
    for enc in ("utf-8-sig", "cp1252", "latin-1"):
        try:
            with open(file_path, mode="r", encoding=enc) as f:
                raw_text = f.read()
            break
        except UnicodeDecodeError:
            continue

    if raw_text is None:
        with open(file_path, mode="r", encoding="utf-8", errors="replace") as f:
            raw_text = f.read()

    lines = raw_text.splitlines()
    if not lines:
        return rows

    sample = "\n".join(lines[:20])
    try:
        dialect = csv.Sniffer().sniff(sample, delimiters=",;\t")
    except csv.Error:
        dialect = csv.excel

    for r in csv.reader(lines, dialect):
        rows.append([c.strip() for c in r])
    return rows


def update_masar_file_row(
    file_path: str,
    target_passport: str,
    new_pilgrim_name: str,
    old_passport: str = "",
) -> bool:
    if not file_path or not os.path.isfile(file_path):
        return False

    clean_target_pp = clean_passport(target_passport)
    clean_old_pp = clean_passport(old_passport) if old_passport else ""
    search_pps = {p for p in (clean_target_pp, clean_old_pp) if p}
    if not search_pps:
        return False

    ext = os.path.splitext(file_path)[1].lower()

    if ext == ".xlsx":
        wb = load_workbook(file_path)
        updated = False
        for ws in wb.worksheets:
            header_idx = None
            headers = []
            for r_i in range(1, min(11, ws.max_row + 1)):
                row_vals = [str(ws.cell(r_i, c_i).value or "").strip().lower() for c_i in range(1, ws.max_column + 1)]
                if any(k in " ".join(row_vals) for k in ("passport", "pilgrim", "mofa", "applicant")):
                    header_idx = r_i
                    headers = row_vals
                    break

            if header_idx is not None:
                pp_col = next((i + 1 for i, h in enumerate(headers) if "passport" in h and "hms" not in h), 7)
                name_col = next(
                    (i + 1 for i, h in enumerate(headers) if ("pilgrim" in h or "name" in h) and "company" not in h and "group" not in h),
                    2,
                )
                start_row = header_idx + 1
            else:
                pp_col, name_col, start_row = 7, 2, 1

            for r_i in range(start_row, ws.max_row + 1):
                cell_pp = clean_passport(ws.cell(r_i, pp_col).value)
                if cell_pp in search_pps:
                    if new_pilgrim_name:
                        ws.cell(r_i, name_col).value = new_pilgrim_name
                    if clean_target_pp:
                        ws.cell(r_i, pp_col).value = clean_target_pp
                    updated = True
                    break
            if updated:
                break

        if updated:
            wb.save(file_path)
        wb.close()
        return updated

    if ext == ".csv":
        raw_text = None
        used_enc = "utf-8-sig"
        for enc in ("utf-8-sig", "cp1252", "latin-1"):
            try:
                with open(file_path, mode="r", encoding=enc, newline="") as f:
                    raw_text = f.read()
                used_enc = enc
                break
            except UnicodeDecodeError:
                continue

        if raw_text is None:
            return False

        lines = raw_text.splitlines()
        if not lines:
            return False

        sample = "\n".join(lines[:20])
        try:
            dialect = csv.Sniffer().sniff(sample, delimiters=",;\t")
        except csv.Error:
            dialect = csv.excel

        rows = list(csv.reader(lines, dialect))
        header_idx = 0
        for i, r in enumerate(rows[:10]):
            joined = " ".join(c.lower() for c in r)
            if any(k in joined for k in ("passport", "pilgrim", "mofa", "applicant")):
                header_idx = i
                break

        first = [c.strip().lower() for c in rows[header_idx]]
        has_header = any(k in c for c in first for k in ("passport", "pilgrim", "mofa", "applicant"))

        if has_header:
            pp_col = next((i for i, h in enumerate(first) if "passport" in h and "hms" not in h), 6)
            name_col = next(
                (i for i, h in enumerate(first) if ("pilgrim" in h or "name" in h) and "company" not in h and "group" not in h),
                1,
            )
            start_idx = header_idx + 1
        else:
            pp_col, name_col, start_idx = 6, 1, 0

        updated = False
        for r_i in range(start_idx, len(rows)):
            r = rows[r_i]
            if pp_col < len(r) and clean_passport(r[pp_col]) in search_pps:
                if name_col < len(r) and new_pilgrim_name:
                    r[name_col] = new_pilgrim_name
                if clean_target_pp:
                    r[pp_col] = clean_target_pp
                updated = True
                break

        if updated:
            with open(file_path, mode="w", encoding=used_enc, newline="") as f:
                writer = csv.writer(f, delimiter=getattr(dialect, "delimiter", ","))
                writer.writerows(rows)
        return updated

    return False


def update_source_cnic_file_row(
    file_path: str,
    target_cnic: str,
    new_given: str,
    new_surname: str,
    new_combined: str,
    new_passport: str = "",
) -> bool:
    if not file_path or not os.path.isfile(file_path):
        return False

    norm_target = normalize_cnic(target_cnic)
    if not norm_target:
        return False

    ext = os.path.splitext(file_path)[1].lower()

    if ext == ".xlsx":
        wb = load_workbook(file_path)
        updated = False
        for ws in wb.worksheets:
            header_idx = None
            headers = []
            for r_i in range(1, min(11, ws.max_row + 1)):
                row_vals = [str(ws.cell(r_i, c_i).value or "").strip().lower() for c_i in range(1, ws.max_column + 1)]
                if any(k in " ".join(row_vals) for k in ("cnic", "passport", "name", "given", "surname")):
                    header_idx = r_i
                    headers = row_vals
                    break

            if header_idx is not None:
                cnic_col = next((i + 1 for i, h in enumerate(headers) if "cnic" in h), 1)
                given_col = next((i + 1 for i, h in enumerate(headers) if "given" in h or "first" in h), None)
                surname_col = next((i + 1 for i, h in enumerate(headers) if "sur" in h or "last" in h or "family" in h), None)
                hms_name_col = next((i + 1 for i, h in enumerate(headers) if "hms" in h and "name" in h and (i + 1) not in (given_col, surname_col)), None)
                full_name_col = next(
                    (i + 1 for i, h in enumerate(headers)
                     if ("name" in h or "pilgrim" in h)
                     and (i + 1) not in (given_col, surname_col, hms_name_col)
                     and "company" not in h and "masar" not in h),
                    None,
                )
                hms_pp_col = next((i + 1 for i, h in enumerate(headers) if "hms" in h and "passport" in h), None)
                pp_col = next((i + 1 for i, h in enumerate(headers) if "passport" in h and "hms" not in h), None)
                start_row = header_idx + 1
            else:
                cnic_col = 1
                given_col = None
                surname_col = None
                hms_name_col = None
                full_name_col = 3 if ws.max_column >= 3 else None
                hms_pp_col = None
                pp_col = 2 if ws.max_column >= 2 else None
                start_row = 1

            for r_i in range(start_row, ws.max_row + 1):
                cell_cnic = normalize_cnic(ws.cell(r_i, cnic_col).value)
                if cell_cnic == norm_target:
                    if given_col and new_given:
                        ws.cell(r_i, given_col).value = new_given
                    if surname_col and new_surname:
                        ws.cell(r_i, surname_col).value = new_surname
                    if hms_name_col and new_combined:
                        ws.cell(r_i, hms_name_col).value = new_combined
                    if full_name_col and new_combined:
                        ws.cell(r_i, full_name_col).value = new_combined
                    if new_passport:
                        if hms_pp_col:
                            ws.cell(r_i, hms_pp_col).value = new_passport
                        if pp_col:
                            ws.cell(r_i, pp_col).value = new_passport
                    updated = True
                    break
            if updated:
                break

        if updated:
            wb.save(file_path)
        wb.close()
        return updated

    if ext == ".csv":
        raw_text = None
        used_enc = "utf-8-sig"
        for enc in ("utf-8-sig", "cp1252", "latin-1"):
            try:
                with open(file_path, mode="r", encoding=enc, newline="") as f:
                    raw_text = f.read()
                used_enc = enc
                break
            except UnicodeDecodeError:
                continue

        if raw_text is None:
            return False

        lines = raw_text.splitlines()
        if not lines:
            return False

        sample = "\n".join(lines[:20])
        try:
            dialect = csv.Sniffer().sniff(sample, delimiters=",;\t")
        except csv.Error:
            dialect = csv.excel

        rows = list(csv.reader(lines, dialect))
        header_idx = 0
        for i, r in enumerate(rows[:10]):
            joined = " ".join(c.lower() for c in r)
            if any(k in joined for k in ("cnic", "passport", "name", "given", "surname", "pilgrim")):
                header_idx = i
                break

        first = [c.strip().lower() for c in rows[header_idx]]
        has_header = any(k in c for c in first for k in ("cnic", "name", "passport", "given", "surname", "pilgrim"))

        if has_header:
            cnic_col = next((i for i, h in enumerate(first) if "cnic" in h), 0)
            given_col = next((i for i, h in enumerate(first) if "given" in h or "first" in h), None)
            surname_col = next((i for i, h in enumerate(first) if "sur" in h or "last" in h or "family" in h), None)
            hms_name_col = next((i for i, h in enumerate(first) if "hms" in h and "name" in h and i not in (given_col, surname_col)), None)
            full_name_col = next(
                (i for i, h in enumerate(first)
                 if ("name" in h or "pilgrim" in h)
                 and i not in (given_col, surname_col, hms_name_col)
                 and "company" not in h and "masar" not in h),
                None,
            )
            hms_pp_col = next((i for i, h in enumerate(first) if "hms" in h and "passport" in h), None)
            pp_col = next((i for i, h in enumerate(first) if "passport" in h and "hms" not in h), None)
            start_idx = header_idx + 1
        else:
            cnic_col = 0
            given_col = None
            surname_col = None
            hms_name_col = None
            full_name_col = 2 if len(rows[0]) > 2 else None
            hms_pp_col = None
            pp_col = 1 if len(rows[0]) > 1 else None
            start_idx = 0

        updated = False
        for r_i in range(start_idx, len(rows)):
            r = rows[r_i]
            if cnic_col < len(r) and normalize_cnic(r[cnic_col]) == norm_target:
                if given_col is not None and given_col < len(r) and new_given:
                    r[given_col] = new_given
                if surname_col is not None and surname_col < len(r) and new_surname:
                    r[surname_col] = new_surname
                if hms_name_col is not None and hms_name_col < len(r) and new_combined:
                    r[hms_name_col] = new_combined
                if full_name_col is not None and full_name_col < len(r) and new_combined:
                    r[full_name_col] = new_combined
                if new_passport:
                    if hms_pp_col is not None and hms_pp_col < len(r):
                        r[hms_pp_col] = new_passport
                    if pp_col is not None and pp_col < len(r):
                        r[pp_col] = new_passport
                updated = True
                break

        if updated:
            with open(file_path, mode="w", encoding=used_enc, newline="") as f:
                writer = csv.writer(f, delimiter=getattr(dialect, "delimiter", ","))
                writer.writerows(rows)
        return updated

    return False


def parse_masar_file_by_passport(file_path: str, status_cb=None) -> dict[str, dict]:
    ext = os.path.splitext(file_path)[1].lower()
    by_passport = {}

    if ext == ".pdf":
        if fitz is not None:
            doc = fitz.open(file_path)
            total_pages = len(doc)
            doc.close()
        elif PdfReader is not None:
            reader = PdfReader(file_path)
            total_pages = len(reader.pages)
        else:
            raise RuntimeError("Install PyMuPDF to parse PDFs: pip install pymupdf")

        cpu_count = max(1, min(os.cpu_count() or 4, 8))
        chunk_size = max(10, (total_pages + cpu_count - 1) // cpu_count)
        chunks = [(file_path, s, min(total_pages, s + chunk_size)) for s in range(0, total_pages, chunk_size)]

        ordered = {}
        done_p = 0
        with ProcessPoolExecutor(max_workers=min(cpu_count, len(chunks))) as ex:
            futs = {ex.submit(_worker_extract_page_chunk, ch): ch[1] for ch in chunks}
            for fut in as_completed(futs):
                s_idx = futs[fut]
                cnt, rows = fut.result()
                ordered[s_idx] = rows
                done_p += cnt
                if status_cb:
                    status_cb(f"Parsing Masar PDF: {done_p}/{total_pages} pages...")

        for s_idx in sorted(ordered.keys()):
            for app_no, p_name, mofa_no, group_ref, pp, visa_status in ordered[s_idx]:
                if pp and pp not in by_passport:
                    by_passport[pp] = {
                        "name": p_name,
                        "passport": pp,
                        "mofa": mofa_no,
                        "group": group_ref,
                        "visa_status": visa_status,
                    }
        return by_passport

    rows = read_tabular_file(file_path)
    if not rows:
        return by_passport

    header_idx = 0
    for i, r in enumerate(rows[:10]):
        joined = " ".join(c.lower() for c in r)
        if any(k in joined for k in ("passport", "pilgrim", "mofa", "applicant", "given", "surname")):
            header_idx = i
            break

    first = [h.lower() for h in rows[header_idx]]
    has_header = any(
        any(k in h for k in ("name", "pilgrim", "passport", "mofa", "applicant", "given", "surname"))
        for h in first
    )

    given_col = next((i for i, h in enumerate(first) if "given" in h or "first" in h), None) if has_header else None
    surname_col = next((i for i, h in enumerate(first) if "sur" in h or "last" in h or "family" in h), None) if has_header else None
    name_col = next(
        (i for i, h in enumerate(first)
         if ("pilgrim" in h or "name" in h) and "company" not in h and "group" not in h
         and i not in (given_col, surname_col)),
        None
    ) if has_header else None
    pp_col = next((i for i, h in enumerate(first) if "passport" in h and "hms" not in h), None) if has_header else None
    mofa_col = next((i for i, h in enumerate(first) if "mofa" in h or "application" in h or "masar" in h), None) if has_header else None
    group_col = next((i for i, h in enumerate(first) if "reference" in h or "group" in h), None) if has_header else None
    visa_col = next((i for i, h in enumerate(first) if "visa" in h and "number" not in h), None) if has_header else None

    data_rows = rows[header_idx + 1:] if has_header else rows
    ignore_tokens = GROUP_CODES | {"NEW", "DRAFT", "CANCELLED", "TRUE", "FALSE", "UNDEFINED", "PAKISTAN", "MALE", "FEMALE"}

    for r in data_rows:
        if not any(r):
            continue
        pp = clean_passport(r[pp_col]) if (pp_col is not None and pp_col < len(r)) else ""
        if not pp or not PASSPORT_RE.fullmatch(pp):
            pp = ""
            for cell in r:
                cand = clean_passport(cell)
                if PASSPORT_RE.fullmatch(cand):
                    pp = cand
                    break
        if not pp:
            continue

        p_name = ""
        if name_col is not None and name_col < len(r) and normalize_name(r[name_col]):
            p_name = normalize_name(r[name_col])
        elif given_col is not None or surname_col is not None:
            g_v = normalize_name(r[given_col]) if (given_col is not None and given_col < len(r)) else ""
            s_v = normalize_name(r[surname_col]) if (surname_col is not None and surname_col < len(r)) else ""
            p_name = normalize_name(f"{g_v} {s_v}")

        if not p_name:
            for idx_c, cell in enumerate(r):
                if idx_c == pp_col:
                    continue
                cand = normalize_name(cell)
                if len(cand) >= 3 and cand not in ignore_tokens and not PASSPORT_RE.fullmatch(cand):
                    p_name = cand
                    break

        existing_grp = r[group_col].strip().upper() if (group_col is not None and group_col < len(r)) else ""
        p_name, clean_grp = strip_trailing_group_ref(p_name, existing_grp)
        mofa = re.sub(r"\D", "", r[mofa_col]) if (mofa_col is not None and mofa_col < len(r)) else ""
        visa_st = r[visa_col].strip() if (visa_col is not None and visa_col < len(r)) else ""

        by_passport[pp] = {
            "name": p_name,
            "passport": pp,
            "mofa": mofa,
            "group": clean_grp,
            "visa_status": visa_st,
        }

    return by_passport


def load_cnic_records(file_path: str) -> list[dict]:
    rows = read_tabular_file(file_path)
    if not rows:
        return []

    header_idx = 0
    for i, r in enumerate(rows[:10]):
        joined = " ".join(c.lower() for c in r)
        if any(k in joined for k in ("cnic", "passport", "name", "given", "surname", "pilgrim")):
            header_idx = i
            break

    first = [c.lower() for c in rows[header_idx]]
    has_header = any(k in c for c in first for k in ("cnic", "name", "passport", "given", "surname", "pilgrim"))

    if has_header:
        cnic_col = next((i for i, h in enumerate(first) if "cnic" in h), 0)
        hms_pp_col = next((i for i, h in enumerate(first) if "hms" in h and "passport" in h), None)
        pp_col = next((i for i, h in enumerate(first) if "passport" in h and "hms" not in h), None)
        given_col = next((i for i, h in enumerate(first) if "given" in h or "first" in h), None)
        surname_col = next((i for i, h in enumerate(first) if "sur" in h or "last" in h or "family" in h), None)
        hms_name_col = next((i for i, h in enumerate(first) if "hms" in h and "name" in h and i not in (given_col, surname_col)), None)
        full_name_col = next(
            (i for i, h in enumerate(first)
             if ("name" in h or "pilgrim" in h)
             and i not in (given_col, surname_col, hms_name_col)
             and "company" not in h and "masar" not in h),
            None,
        )
        data_rows = rows[header_idx + 1:]
    else:
        cnic_col = 0
        hms_pp_col = None
        pp_col = 1 if len(rows[0]) > 1 else None
        given_col = None
        surname_col = None
        hms_name_col = None
        full_name_col = 2 if len(rows[0]) > 2 else None
        data_rows = rows

    records = []
    for idx, r in enumerate(data_rows, start=1):
        if cnic_col >= len(r):
            continue
        cnic = format_cnic_hyphen(r[cnic_col])
        if not cnic:
            continue

        csv_pp = ""
        if hms_pp_col is not None and hms_pp_col < len(r):
            csv_pp = clean_passport(r[hms_pp_col])
        if not csv_pp and pp_col is not None and pp_col < len(r):
            csv_pp = clean_passport(r[pp_col])
        if not csv_pp or not PASSPORT_RE.fullmatch(csv_pp):
            for cell in r:
                cand = clean_passport(cell)
                if PASSPORT_RE.fullmatch(cand):
                    csv_pp = cand
                    break

        csv_given = normalize_name(r[given_col]) if (given_col is not None and given_col < len(r)) else ""
        csv_surname = normalize_name(r[surname_col]) if (surname_col is not None and surname_col < len(r)) else ""
        csv_full_name = ""
        if hms_name_col is not None and hms_name_col < len(r):
            csv_full_name = normalize_name(r[hms_name_col])
        elif full_name_col is not None and full_name_col < len(r):
            csv_full_name = normalize_name(r[full_name_col])

        if not csv_full_name and (csv_given or csv_surname):
            csv_full_name = normalize_name(f"{csv_given} {csv_surname}")
        elif csv_full_name and not (csv_given or csv_surname):
            parts = csv_full_name.split()
            csv_given = " ".join(parts[:-1]) if len(parts) > 1 else parts[0]
            csv_surname = parts[-1] if len(parts) > 1 else ""

        records.append({
            "idx": idx,
            "cnic": cnic,
            "csv_pp": csv_pp,
            "csv_given": csv_given,
            "csv_surname": csv_surname,
            "csv_full_name": csv_full_name,
            "masar_name": "-",
            "masar_pp": csv_pp or "-",
            "masar_mofa": "-",
            "masar_visa_status": "-",
            "hms_given": "-",
            "hms_surname": "-",
            "hms_combined": "-",
            "hms_pp": "-",
            "hms_mofa": "-",
            "hms_fetched": False,
            "mrz_parsed": False,
            "audit_checked": False,
            "prev_hms_name": "-",
            "prev_hms_pp": "-",
            "prev_tag": "",
            "status": "Pending",
            "comment": "",
            "tag": "PENDING",
            "scan_bytes": None,
        })

    return records


def load_saved_comments() -> list[str]:
    comments = list(DEFAULT_COMMENTS)
    if os.path.isfile(COMMENTS_FILE):
        try:
            with open(COMMENTS_FILE, "r", encoding="utf-8") as f:
                for item in json.load(f):
                    clean = str(item or "").strip().upper()
                    if clean and clean not in comments:
                        comments.append(clean)
        except Exception:
            pass
    return comments


def save_comment_to_history(comment_text: str, current_list: list[str]) -> list[str]:
    clean = str(comment_text or "").strip().upper()
    if not clean:
        return current_list
    if clean in current_list:
        current_list.remove(clean)
    current_list.insert(0, clean)
    try:
        with open(COMMENTS_FILE, "w", encoding="utf-8") as f:
            json.dump(current_list, f, indent=2)
    except Exception:
        pass
    return current_list


def merge_saved_verification(records: list[dict]) -> int:
    if not os.path.isfile(OUT_XLSX):
        return 0
    try:
        rows = read_tabular_file(OUT_XLSX)
        if len(rows) < 2:
            return 0
        header = [h.lower() for h in rows[0]]
        has_visa_col = "visa status" in header
        saved_map = {}
        for r in rows[1:]:
            if len(r) >= 10:
                c_norm = normalize_cnic(r[1])
                status_val = r[10] if has_visa_col and len(r) > 10 else r[9]
                if c_norm and status_val and status_val != "Pending" and not status_val.startswith("PENDING HMS"):
                    saved_map[c_norm] = r
        restored = 0
        for rec in records:
            c_norm = normalize_cnic(rec["cnic"])
            if c_norm in saved_map:
                sr = saved_map[c_norm]
                clean_m_name, _ = strip_trailing_group_ref(sr[2])
                rec["masar_name"] = clean_m_name or sr[2]
                rec["hms_given"] = sr[3]
                rec["hms_surname"] = sr[4]
                rec["hms_combined"] = sr[5]
                rec["masar_pp"] = sr[6]
                rec["hms_pp"] = sr[7]
                rec["hms_mofa"] = sr[8]
                if rec["hms_pp"] not in ("", "-"):
                    rec["hms_fetched"] = True
                if has_visa_col and len(sr) >= 12:
                    rec["masar_visa_status"] = sr[9] or "-"
                    rec["status"] = sr[10]
                    rec["comment"] = sr[11]
                else:
                    rec["status"] = sr[9]
                    rec["comment"] = sr[10] if len(sr) > 10 else ""
                if "OPERATOR FIXED" in rec["status"]:
                    rec["tag"] = "FIXED_ON_HMS"
                elif "STILL MISMATCH" in rec["status"]:
                    rec["tag"] = "STILL_MISMATCH"
                elif "VERIFIED MATCH" in rec["status"]:
                    rec["tag"] = "MATCH"
                elif "NOT FOUND" in rec["status"]:
                    rec["tag"] = "NOT_FOUND"
                else:
                    rec["tag"] = "MISMATCH"
                restored += 1
        return restored
    except Exception:
        return 0


# ==============================================================================
# SUPER ADMIN — ONLINE LICENSE KEY MANAGER GUI (GITHUB SYNC + OFFICE HOURS)
# ==============================================================================

class AdminLicenseManagerWindow:
    def __init__(self, parent: tk.Tk):
        self.win = tk.Toplevel(parent)
        self.win.title("Super Admin — License Key Manager (Imtiaz Khan IT Cell)")
        self.win.geometry("760x500")
        self.win.configure(bg="#0f172a")
        self.licenses: dict = {}
        self._build_ui()
        self._load_keys()

    def _build_ui(self):
        tk.Label(
            self.win, text="Online License Key Manager (GitHub Sync)",
            bg="#0f172a", fg="#fbbf24", font=("Segoe UI", 12, "bold")
        ).pack(anchor="w", padx=14, pady=(12, 6))

        cols = ("Key", "Operator", "Role", "Status", "Hours", "After Hours")
        self.tree = ttk.Treeview(self.win, columns=cols, show="headings", height=11)
        for c, w in [("Key", 160), ("Operator", 160), ("Role", 75), ("Status", 85), ("Hours", 95), ("After Hours", 90)]:
            self.tree.heading(c, text=c)
            self.tree.column(c, width=w, anchor="center" if c != "Operator" else "w")
        self.tree.pack(fill="both", expand=True, padx=14, pady=6)
        self.tree.tag_configure("ON", background="#064e3b", foreground="#ecfdf5")
        self.tree.tag_configure("OFF", background="#7f1d1d", foreground="#fee2e2")

        btns = tk.Frame(self.win, bg="#0f172a")
        btns.pack(fill="x", padx=14, pady=6)
        tk.Button(btns, text="✔ Enable Key", command=lambda: self._set_selected(True), bg="#059669", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="✖ Disable Key", command=lambda: self._set_selected(False), bg="#dc2626", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="🕒 Set Hours", command=self._set_hours, bg="#0284c7", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="🌙 Toggle After-Hours", command=self._toggle_after_hours, bg="#7c3aed", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="➕ Add Key", command=self._add_key, bg="#2563eb", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="🗑 Delete Key", command=self._delete_key, bg="#475569", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=5).pack(side="left", padx=2)
        tk.Button(btns, text="☁ Save to GitHub", command=self._save_to_github, bg="#d97706", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=10, pady=5).pack(side="right", padx=2)

        self.status_lbl = tk.Label(self.win, text="Loading licenses.json from GitHub...", bg="#0f172a", fg="#93c5fd", font=("Segoe UI", 9))
        self.status_lbl.pack(anchor="w", padx=14, pady=(0, 10))

    def _load_keys(self):
        try:
            self.licenses = fetch_online_licenses()
            self._refresh_tree()
            self.status_lbl.config(text=f"Loaded {len(self.licenses)} keys from GitHub.")
        except Exception as e:
            messagebox.showerror("Load Error", f"Could not load licenses.json:\n{e}", parent=self.win)

    def _refresh_tree(self):
        self.tree.delete(*self.tree.get_children())
        for k, v in sorted(self.licenses.items()):
            enabled = bool(v.get("enabled"))
            hrs = "Anytime" if v.get("role") == "super" else f"{v.get('start_hour', '08:00')}-{v.get('end_hour', '16:00')}"
            ah = "ALLOWED" if (v.get("role") == "super" or v.get("allow_after_hours")) else "BLOCKED"
            self.tree.insert(
                "", "end", iid=k,
                values=(k, v.get("operator", ""), v.get("role", "operator"), "ENABLED" if enabled else "DISABLED", hrs, ah),
                tags=("ON" if enabled else "OFF",),
            )

    def _set_selected(self, enabled: bool):
        sel = self.tree.selection()
        if not sel:
            return
        k = sel[0]
        self.licenses[k]["enabled"] = enabled
        self._refresh_tree()
        self.tree.selection_set(k)
        self.status_lbl.config(text=f"'{k}' set to {'ENABLED' if enabled else 'DISABLED'} — click '☁ Save to GitHub' to apply.")

    def _set_hours(self):
        sel = self.tree.selection()
        if not sel:
            return
        k = sel[0]
        cur_s = self.licenses[k].get("start_hour", "08:00")
        cur_e = self.licenses[k].get("end_hour", "16:00")
        new_s = simpledialog.askstring("Start Time", f"Start time for {k} (24h HH:MM):", initialvalue=cur_s, parent=self.win)
        if not new_s:
            return
        new_e = simpledialog.askstring("End Time", f"End time for {k} (24h HH:MM):", initialvalue=cur_e, parent=self.win)
        if not new_e:
            return
        self.licenses[k]["start_hour"] = new_s.strip()
        self.licenses[k]["end_hour"] = new_e.strip()
        self._refresh_tree()
        self.tree.selection_set(k)
        self.status_lbl.config(text=f"'{k}' hours set to {new_s}-{new_e} — click '☁ Save to GitHub' to apply.")

    def _toggle_after_hours(self):
        sel = self.tree.selection()
        if not sel:
            return
        k = sel[0]
        cur = bool(self.licenses[k].get("allow_after_hours", False))
        self.licenses[k]["allow_after_hours"] = not cur
        self._refresh_tree()
        self.tree.selection_set(k)
        self.status_lbl.config(text=f"'{k}' after-hours set to {'ALLOWED' if not cur else 'BLOCKED'} — click '☁ Save to GitHub' to apply.")

    def _add_key(self):
        new_k = simpledialog.askstring("Add Key", "New Key (e.g., ZAIN-2026-012):", parent=self.win)
        if not new_k:
            return
        new_k = new_k.strip().upper()
        op_name = simpledialog.askstring("Operator Name", f"Operator name for {new_k}:", parent=self.win) or new_k
        self.licenses[new_k] = {
            "operator": op_name.strip(),
            "enabled": True,
            "role": "operator",
            "start_hour": "08:00",
            "end_hour": "16:00",
            "allow_after_hours": False,
        }
        self._refresh_tree()
        self.status_lbl.config(text=f"Added '{new_k}' — click '☁ Save to GitHub' to publish.")

    def _delete_key(self):
        sel = self.tree.selection()
        if not sel:
            return
        k = sel[0]
        if self.licenses.get(k, {}).get("role") == "super":
            messagebox.showwarning("Protected", "Cannot delete a Super Admin key.", parent=self.win)
            return
        if messagebox.askyesno("Confirm Delete", f"Delete key '{k}'?", parent=self.win):
            self.licenses.pop(k, None)
            self._refresh_tree()
            self.status_lbl.config(text=f"Deleted '{k}' — click '☁ Save to GitHub' to apply.")

    def _get_or_prompt_token(self) -> str:
        if os.path.isfile(LOCAL_ADMIN_TOKEN_FILE):
            with open(LOCAL_ADMIN_TOKEN_FILE, "r", encoding="utf-8") as f:
                tok = f.read().strip()
            if tok:
                return tok
        tok = simpledialog.askstring(
            "GitHub Token Required",
            "Paste your GitHub Personal Access Token (ghp_...)\n(Saved locally on this admin PC only):",
            show="*",
            parent=self.win,
        )
        if not tok:
            return ""
        os.makedirs(os.path.dirname(LOCAL_ADMIN_TOKEN_FILE), exist_ok=True)
        with open(LOCAL_ADMIN_TOKEN_FILE, "w", encoding="utf-8") as f:
            f.write(tok.strip())
        return tok.strip()

    def _save_to_github(self):
        token = self._get_or_prompt_token()
        if not token:
            return
        api_url = f"https://api.github.com/repos/{GITHUB_REPO}/contents/{LICENSE_FILE_PATH}"
        headers = {
            "Authorization": f"token {token}",
            "Accept": "application/vnd.github+json",
            "Content-Type": "application/json",
        }
        try:
            get_req = urllib.request.Request(f"{api_url}?ref={GITHUB_BRANCH}", headers=headers)
            with _open_url_safe(get_req, timeout=10) as resp:
                sha = json.loads(resp.read().decode("utf-8"))["sha"]

            content_b64 = base64.b64encode(json.dumps(self.licenses, indent=2).encode("utf-8")).decode("ascii")
            payload = json.dumps({
                "message": f"Update licenses.json via Admin GUI ({datetime.now().strftime('%Y-%m-%d %H:%M')})",
                "content": content_b64,
                "sha": sha,
                "branch": GITHUB_BRANCH,
            }).encode("utf-8")

            put_req = urllib.request.Request(api_url, data=payload, headers=headers, method="PUT")
            with _open_url_safe(put_req, timeout=10):
                pass

            self.status_lbl.config(text="✔ Saved live to GitHub! Changes take effect immediately.")
            messagebox.showinfo("Saved", "licenses.json updated on GitHub successfully!", parent=self.win)
        except Exception as e:
            messagebox.showerror("GitHub Save Error", f"Failed to push update to GitHub:\n{e}", parent=self.win)


# ==============================================================================
# MAIN GUI APPLICATION (v1.0.8 — OFFICE HOURS + AUTO-LOAD + SSL FALLBACK)
# ==============================================================================

class LiveMasarHmsVerifierApp:
    def __init__(self, root: tk.Tk, user_role: str = "operator"):
        self.root = root
        self.user_role = user_role
        self.root.title(f"Live Masar API Fetcher v{APP_VERSION} — Developed By Imtiaz Khan IT Cell")
        try:
            self.root.state("zoomed")
        except Exception:
            self.root.geometry("1600x920")
        self.root.configure(bg="#0f172a")

        self.masar_source_label = tk.StringVar(value="Not fetched yet — click '🌐 Fetch Live Masar (API)' or Local File")
        self.masar_local_path = ""
        self.cnic_csv_path = tk.StringVar(value="")
        self.auto_resume = tk.BooleanVar(value=True)
        self.bg_prefetch_enabled = tk.BooleanVar(value=True)

        self.edit_surname_var = tk.StringVar(value="")
        self.edit_given_var = tk.StringVar(value="")
        self.edit_passport_var = tk.StringVar(value="")

        self.by_passport: dict[str, dict] = {}
        self.records: list[dict] = []
        self.current_index = 0
        self.active_filter = "ALL"
        self.comment_options = load_saved_comments()

        self.browser_lock = threading.Lock()
        self.stop_event = threading.Event()
        self.chrome_connected = threading.Event()
        self.live_fetch_requested = threading.Event()
        self.priority_inspect_idx: int | None = None
        self.hms_edit_payload: dict | None = None
        self.pending_hms_sync: dict | None = None
        self._silent_hms_page = None
        self._scan_expanded = False
        self._notified_update_ver = ""

        # Admin Live HMS Audit state
        self.admin_audit_active = False
        self.admin_audit_queue: list[int] = []

        self.pil_original: Image.Image | None = None
        self.tk_image = None
        self.zoom_factor = 1.0
        self.rotation_deg = 0
        self.pan_x = 0
        self.pan_y = 0
        self._drag_start = None

        self.counts = {"total": 0, "matched": 0, "mismatch": 0, "not_found": 0, "done": 0}
        self._build_ui()

        self.root.after(400, self._autoload_last_files)
        self.root.after(2000, lambda: self._check_for_updates(manual=False))
        self._schedule_periodic_update_check()

    def _autoload_last_files(self):
        saved = load_last_paths()
        masar_p = saved.get("masar_path", "")
        cnic_p = saved.get("cnic_path", "")

        if cnic_p and os.path.isfile(cnic_p):
            try:
                self.records = load_cnic_records(cnic_p)
                self.cnic_csv_path.set(cnic_p)
                if self.auto_resume.get():
                    merge_saved_verification(self.records)
                self._recalc_counts()
                self._rebuild_tree()
                if self.records:
                    self.current_index = 0
                    self._show_record_details(self.records[0])
                self._set_status(f"Auto-loaded previous CNIC file: {os.path.basename(cnic_p)}")
            except Exception:
                pass

        if masar_p and os.path.isfile(masar_p):
            self._set_status(f"Auto-loading previous Masar file: {os.path.basename(masar_p)}...")
            threading.Thread(target=lambda: self._safe_load_local(masar_p), daemon=True).start()

    def _build_ui(self):
        top = tk.Frame(self.root, bg="#1e293b", padx=10, pady=6)
        top.pack(fill="x", padx=8, pady=(6, 3))

        tk.Label(top, text="1. Live Masar Data:", bg="#1e293b", fg="#34d399", font=("Segoe UI", 9, "bold")).grid(row=0, column=0, sticky="w")
        tk.Entry(top, textvariable=self.masar_source_label, width=38, bg="#0f172a", fg="#f8fafc", state="readonly", readonlybackground="#0f172a").grid(row=0, column=1, padx=6, pady=2)

        f1_btns = tk.Frame(top, bg="#1e293b")
        f1_btns.grid(row=0, column=2, sticky="w", padx=2)

        self.fetch_live_btn = tk.Button(
            f1_btns, text="🌐 Fetch Live Masar (API)", command=self._request_live_masar_fetch,
            bg="#059669", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=9, pady=2, state="disabled"
        )
        self.fetch_live_btn.pack(side="left", padx=(0, 4))

        tk.Button(
            f1_btns, text="Local File", command=self._pick_local_masar_file,
            bg="#334155", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=2
        ).pack(side="left")

        tk.Label(top, text="2. Pilgrims CNIC CSV:", bg="#1e293b", fg="#e2e8f0", font=("Segoe UI", 9, "bold")).grid(row=1, column=0, sticky="w")
        tk.Entry(top, textvariable=self.cnic_csv_path, width=38, bg="#0f172a", fg="#f8fafc", insertbackground="white").grid(row=1, column=1, padx=6, pady=2)
        tk.Button(
            top, text="Browse CNIC CSV / Excel", command=self._pick_cnic_csv,
            bg="#334155", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=10, pady=2
        ).grid(row=1, column=2, sticky="w", padx=2)

        ctrl = tk.Frame(top, bg="#1e293b")
        ctrl.grid(row=0, column=3, rowspan=2, padx=(10, 0), sticky="e")

        ctrl_row1 = tk.Frame(ctrl, bg="#1e293b")
        ctrl_row1.pack(anchor="e", pady=(0, 3))

        ctrl_row2 = tk.Frame(ctrl, bg="#1e293b")
        ctrl_row2.pack(anchor="e")

        tk.Checkbutton(
            ctrl_row1, text="Auto-Resume", variable=self.auto_resume,
            bg="#1e293b", fg="#34d399", selectcolor="#0f172a", activebackground="#1e293b", font=("Segoe UI", 8, "bold")
        ).pack(side="left", padx=(0, 4))

        tk.Checkbutton(
            ctrl_row1, text="BG Pre-Fetch", variable=self.bg_prefetch_enabled,
            bg="#1e293b", fg="#38bdf8", selectcolor="#0f172a", activebackground="#1e293b", font=("Segoe UI", 8, "bold")
        ).pack(side="left", padx=(0, 6))

        self.open_btn = tk.Button(
            ctrl_row1, text="▶ Connect Chrome", command=self._start_browser,
            bg="#2563eb", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=10, pady=3
        )
        self.open_btn.pack(side="left", padx=2)

        tk.Button(
            ctrl_row1, text="💾 Export Excel", command=self._export_report,
            bg="#0d9488", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=9, pady=3
        ).pack(side="left", padx=2)

        self.update_btn = tk.Button(
            ctrl_row2, text=f"🔄 Check Update (v{APP_VERSION})", command=lambda: self._check_for_updates(manual=True),
            bg="#475569", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=3
        )
        self.update_btn.pack(side="left", padx=2)

        if self.user_role == "super":
            tk.Button(
                ctrl_row2, text="🔑 Keys", command=lambda: AdminLicenseManagerWindow(self.root),
                bg="#b45309", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=9, pady=3
            ).pack(side="left", padx=2)

            self.audit_btn = tk.Button(
                ctrl_row2, text="🔍 Live HMS Audit", command=self._start_admin_live_audit,
                bg="#7c3aed", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=9, pady=3
            )
            self.audit_btn.pack(side="left", padx=2)

        strip = tk.Frame(self.root, bg="#0f172a")
        strip.pack(fill="x", padx=8, pady=2)

        self.kpi_labels = {}

        for key, title, bg_col in [
            ("total", "Total", "#334155"),
            ("matched", "Matched", "#065f46"),
            ("mismatch", "Errors (Red)", "#991b1b"),
            ("not_found", "Not Found", "#92400e"),
        ]:
            pill = tk.Frame(strip, bg=bg_col, padx=9, pady=3)
            pill.pack(side="left", padx=2)
            tk.Label(pill, text=f"{title}: ", bg=bg_col, fg="#e2e8f0", font=("Segoe UI", 9, "bold")).pack(side="left")
            lbl = tk.Label(pill, text="0", bg=bg_col, fg="#ffffff", font=("Segoe UI", 11, "bold"))
            lbl.pack(side="left")
            self.kpi_labels[key] = lbl

        tk.Label(strip, text="  Filter:", bg="#0f172a", fg="#94a3b8", font=("Segoe UI", 9, "bold")).pack(side="left", padx=(6, 3))
        for f_tag, label in [
            ("ALL", "ALL"),
            ("MISMATCH", "🔴 ERRORS ONLY"),
            ("MATCH", "🟢 MATCHES"),
            ("FIXED_ON_HMS", "🔵 FIXED BY OP"),
            ("NOT_FOUND", "🟠 NOT FOUND"),
        ]:
            tk.Button(
                strip, text=label, command=lambda t=f_tag: self._set_filter(t),
                bg="#1e293b", fg="#f8fafc", relief="flat", padx=8, pady=3, font=("Segoe UI", 8, "bold")
            ).pack(side="left", padx=2)

        self.lbl_prefetch_badge = tk.Label(
            strip, text="BG Cached: 0", bg="#0f172a", fg="#38bdf8", font=("Segoe UI", 8, "bold")
        )
        self.lbl_prefetch_badge.pack(side="left", padx=(10, 4))

        prog_box = tk.Frame(strip, bg="#0f172a")
        prog_box.pack(side="right", fill="x", expand=True, padx=(8, 2))

        self.lbl_prog_pct = tk.Label(
            prog_box, text="0 / 0 (0%)", bg="#0f172a", fg="#38bdf8", font=("Segoe UI", 9, "bold"), width=18, anchor="e"
        )
        self.lbl_prog_pct.pack(side="right", padx=(6, 0))

        self.progress = ttk.Progressbar(prog_box, mode="determinate", length=200)
        self.progress.pack(side="right", fill="x", expand=True)

        self.paned = tk.PanedWindow(self.root, orient="horizontal", bg="#475569", sashwidth=7, sashrelief="raised")
        self.paned.pack(fill="both", expand=True, padx=8, pady=4)

        self.left_pane = tk.Frame(self.paned, bg="#1e293b")
        self.paned.add(self.left_pane, width=740, stretch="always")

        style = ttk.Style()
        style.theme_use("clam")
        style.configure("Treeview", background="#1e293b", foreground="#f1f5f9",
                        fieldbackground="#1e293b", rowheight=32, font=("Segoe UI", 10))
        style.configure("Treeview.Heading", background="#334155", foreground="#ffffff", font=("Segoe UI", 9, "bold"))

        cols = ("#", "CNIC", "Masar Live Name", "HMS / CSV Name", "Masar PP", "HMS / CSV PP", "Visa Status", "Status", "Comment")
        self.tree = ttk.Treeview(self.left_pane, columns=cols, show="headings")
        widths = {
            "#": 42, "CNIC": 135, "Masar Live Name": 185, "HMS / CSV Name": 185,
            "Masar PP": 92, "HMS / CSV PP": 95, "Visa Status": 92, "Status": 215, "Comment": 140
        }
        for c in cols:
            self.tree.heading(c, text=c)
            self.tree.column(c, width=widths[c], anchor="w" if c in ("Masar Live Name", "HMS / CSV Name", "Status", "Comment") else "center")

        vsb = ttk.Scrollbar(self.left_pane, orient="vertical", command=self.tree.yview)
        hsb = ttk.Scrollbar(self.left_pane, orient="horizontal", command=self.tree.xview)
        self.tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        vsb.pack(side="right", fill="y")
        hsb.pack(side="bottom", fill="x")
        self.tree.pack(side="left", fill="both", expand=True)
        self.tree.bind("<<TreeviewSelect>>", self._on_row_select)

        self.tree.tag_configure("MATCH", background="#064e3b", foreground="#ecfdf5")
        self.tree.tag_configure("MISMATCH", background="#991b1b", foreground="#ffffff")
        self.tree.tag_configure("NOT_FOUND", background="#78350f", foreground="#fffbeb")
        self.tree.tag_configure("PENDING", background="#1e293b", foreground="#e2e8f0")
        self.tree.tag_configure("FIXED_ON_HMS", background="#0369a1", foreground="#e0f2fe")
        self.tree.tag_configure("STILL_MISMATCH", background="#b45309", foreground="#fef3c7")

        self.right_pane = tk.Frame(self.paned, bg="#1e293b")
        self.paned.add(self.right_pane, width=820, stretch="always")

        self.detail_card = tk.Frame(self.right_pane, bg="#0f172a", padx=12, pady=8, highlightbackground="#334155", highlightthickness=2)
        self.detail_card.pack(fill="x", padx=8, pady=(6, 4))

        self.lbl_card_title = tk.Label(
            self.detail_card, text="LIVE MASAR & CSV / HMS RECORD COMPARISON",
            bg="#0f172a", fg="#38bdf8", font=("Segoe UI", 10, "bold"), anchor="w"
        )
        self.lbl_card_title.pack(fill="x")

        self.txt_fields = tk.Text(
            self.detail_card,
            height=7,
            bg="#0f172a",
            fg="#f8fafc",
            font=("Consolas", 10),
            relief="flat",
            highlightthickness=0,
            wrap="none",
            cursor="xterm",
            selectbackground="#2563eb",
            selectforeground="#ffffff",
        )
        self.txt_fields.pack(fill="x", pady=(4, 0))
        self.txt_fields.insert(
            "1.0",
            "CNIC:             -\n"
            "CSV / HMS Name:   Surname = -   |   Given = -\n"
            "Combined Name:    -\n"
            "Masar Live Name:  -\n"
            "Passport No:      CSV/HMS = -   |   Masar = -   |   Visa Status: -"
        )
        self.txt_fields.config(state="disabled")

        self.fields_menu = tk.Menu(self.root, tearoff=0, bg="#1e293b", fg="#f8fafc", font=("Segoe UI", 9))
        self.fields_menu.add_command(label="Copy Selected", command=lambda: self.txt_fields.event_generate("<<Copy>>"))
        self.txt_fields.bind("<Button-3>", lambda e: self.fields_menu.tk_popup(e.x_root, e.y_root))

        edit_bar = tk.Frame(self.right_pane, bg="#0f172a", padx=6, pady=5, highlightbackground="#475569", highlightthickness=1)
        edit_bar.pack(fill="x", padx=8, pady=(0, 4))

        tk.Label(edit_bar, text="Surname:", bg="#0f172a", fg="#fbbf24", font=("Segoe UI", 8, "bold")).pack(side="left", padx=(2, 2))
        self.entry_surname = tk.Entry(
            edit_bar, textvariable=self.edit_surname_var, width=11,
            bg="#1e293b", fg="#ffffff", insertbackground="white", font=("Segoe UI", 9, "bold"), relief="solid", bd=1
        )
        self.entry_surname.pack(side="left", padx=(0, 4))

        tk.Label(edit_bar, text="Given:", bg="#0f172a", fg="#38bdf8", font=("Segoe UI", 8, "bold")).pack(side="left", padx=(0, 2))
        self.entry_given = tk.Entry(
            edit_bar, textvariable=self.edit_given_var, width=13,
            bg="#1e293b", fg="#ffffff", insertbackground="white", font=("Segoe UI", 9, "bold"), relief="solid", bd=1
        )
        self.entry_given.pack(side="left", padx=(0, 4))

        tk.Label(edit_bar, text="PP:", bg="#0f172a", fg="#34d399", font=("Segoe UI", 8, "bold")).pack(side="left", padx=(0, 2))
        self.entry_passport = tk.Entry(
            edit_bar, textvariable=self.edit_passport_var, width=10,
            bg="#1e293b", fg="#6ee7b7", insertbackground="white", font=("Segoe UI", 9, "bold"), relief="solid", bd=1
        )
        self.entry_passport.pack(side="left", padx=(0, 4))

        tk.Button(
            edit_bar, text="🛂 MRZ", command=self._trigger_mrz_extract,
            bg="#0f766e", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=5, pady=3
        ).pack(side="left", padx=(0, 3))

        tk.Button(
            edit_bar, text="Use Masar", command=self._fill_boxes_from_masar_name,
            bg="#334155", fg="#e2e8f0", font=("Segoe UI", 8, "bold"), relief="flat", padx=5, pady=3
        ).pack(side="left", padx=(0, 3))

        self.btn_paste_hms = tk.Button(
            edit_bar, text="📋 Paste & Save HMS", command=self._trigger_paste_to_hms,
            bg="#ea580c", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=7, pady=3
        )
        self.btn_paste_hms.pack(side="left", padx=(0, 3))

        self.btn_sync_hms = tk.Button(
            edit_bar, text="🔄 Sync", command=self._trigger_manual_hms_sync,
            bg="#0284c7", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=6, pady=3
        )
        self.btn_sync_hms.pack(side="left", padx=2)

        tools = tk.Frame(self.right_pane, bg="#1e293b", padx=8, pady=4)
        tools.pack(fill="x")
        bcfg = {"bg": "#334155", "fg": "white", "relief": "flat", "padx": 6, "pady": 4, "font": ("Segoe UI", 8, "bold")}
        tk.Button(tools, text="🔍+", command=lambda: self._zoom(1.25), **bcfg).pack(side="left", padx=2)
        tk.Button(tools, text="🔍-", command=lambda: self._zoom(0.8), **bcfg).pack(side="left", padx=2)
        tk.Button(tools, text="Fit", command=self._reset_view, **bcfg).pack(side="left", padx=2)
        tk.Button(tools, text="↺ 90°", command=lambda: self._rotate(-90), **bcfg).pack(side="left", padx=(3, 2))
        tk.Button(tools, text="↻ 90°", command=lambda: self._rotate(90), **bcfg).pack(side="left", padx=2)

        self.btn_expand_scan = tk.Button(
            tools, text="⛶ Enlarge", command=self._toggle_expand_scan,
            bg="#0284c7", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=7, pady=4
        )
        self.btn_expand_scan.pack(side="left", padx=(4, 2))

        self.btn_edit_masar = tk.Button(
            tools, text="✎ Edit on Masar", command=self._trigger_edit_on_masar,
            bg="#7c3aed", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=4
        )
        self.btn_edit_masar.pack(side="left", padx=(4, 2))

        self.btn_update_masar_csv = tk.Button(
            tools, text="💾 Update Masar CSV", command=self._trigger_update_masar_csv,
            bg="#059669", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=4
        )
        self.btn_update_masar_csv.pack(side="left", padx=(4, 2))

        self.lbl_zoom = tk.Label(tools, text="100% | 0°", bg="#1e293b", fg="#cbd5e1", font=("Segoe UI", 8))
        self.lbl_zoom.pack(side="right")

        self.canvas = tk.Canvas(self.right_pane, bg="#020617", highlightthickness=0, cursor="fleur")
        self.canvas.pack(fill="both", expand=True, padx=8, pady=4)
        self.canvas.bind("<MouseWheel>", lambda e: self._zoom(1.15 if e.delta > 0 else 0.87))
        self.canvas.bind("<ButtonPress-1>", self._on_drag_start)
        self.canvas.bind("<B1-Motion>", self._on_drag_move)
        self.canvas.bind("<Double-Button-1>", lambda e: self._toggle_expand_scan())
        self.canvas.bind("<Configure>", lambda e: self._render_image())

        bottom = tk.Frame(self.right_pane, bg="#0f172a", padx=8, pady=6)
        bottom.pack(fill="x", padx=8, pady=(2, 6))

        tk.Button(bottom, text="◀", command=self._prev_record, bg="#334155", fg="white", relief="flat", padx=7, pady=4).pack(side="left", padx=2)
        tk.Button(bottom, text="▶", command=self._next_record, bg="#334155", fg="white", relief="flat", padx=7, pady=4).pack(side="left", padx=2)
        tk.Button(bottom, text="Next Error ⏭", command=self._jump_next_error, bg="#7f1d1d", fg="#fecaca", relief="flat", padx=8, pady=4, font=("Segoe UI", 8, "bold")).pack(side="left", padx=3)

        tk.Label(bottom, text="Comment:", bg="#0f172a", fg="#e2e8f0", font=("Segoe UI", 8, "bold")).pack(side="left", padx=(6, 4))
        self.comment_var = tk.StringVar(value=self.comment_options[0] if self.comment_options else "")
        self.comment_combo = ttk.Combobox(bottom, textvariable=self.comment_var, values=self.comment_options, width=18, font=("Segoe UI", 9))
        self.comment_combo.pack(side="left", padx=(0, 6))

        tk.Button(
            bottom, text="✔ Mark Match", command=lambda: self._manual_override("MATCH"),
            bg="#059669", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=4
        ).pack(side="left", padx=2)

        tk.Button(
            bottom, text="✖ Mark Error", command=lambda: self._manual_override("MISMATCH"),
            bg="#dc2626", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=4
        ).pack(side="left", padx=2)

        tk.Button(
            bottom, text="💾 Save Note", command=lambda: self._manual_override("NOTE"),
            bg="#2563eb", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=8, pady=4
        ).pack(side="left", padx=2)

        footer = tk.Frame(self.root, bg="#0f172a")
        footer.pack(fill="x", padx=10, pady=(0, 4))

        self.status_lbl = tk.Label(
            footer,
            text=f"v{APP_VERSION} Ready — double-click CNIC, Passport, or Name in the top box to select & copy.",
            bg="#0f172a", fg="#93c5fd", anchor="w", font=("Segoe UI", 9)
        )
        self.status_lbl.pack(side="left", fill="x", expand=True)

        tk.Label(
            footer,
            text="Developed By Imtiaz Khan IT Cell",
            bg="#0f172a", fg="#fbbf24", anchor="e", font=("Segoe UI", 9, "bold")
        ).pack(side="right", padx=(10, 0))

    def _show_toast_banner(self, message: str, bg_color: str = "#065f46"):
        def _popup():
            toast = tk.Toplevel(self.root)
            toast.overrideredirect(True)
            toast.attributes("-topmost", True)
            lbl = tk.Label(
                toast,
                text=message,
                bg=bg_color,
                fg="#ffffff",
                font=("Segoe UI", 11, "bold"),
                padx=20,
                pady=10,
                relief="solid",
                bd=1,
            )
            lbl.pack()
            self.root.update_idletasks()
            rx = self.root.winfo_rootx() + (self.root.winfo_width() // 2) - 220
            ry = self.root.winfo_rooty() + 85
            toast.geometry(f"+{max(20, rx)}+{max(20, ry)}")
            toast.after(2200, toast.destroy)

        self.root.after(0, _popup)

    def _toggle_expand_scan(self):
        if not self._scan_expanded:
            self.paned.forget(self.left_pane)
            self._scan_expanded = True
            self.btn_expand_scan.config(text="🗗 Split View", bg="#0369a1")
        else:
            self.paned.add(self.left_pane, before=self.right_pane, width=740, stretch="always")
            self._scan_expanded = False
            self.btn_expand_scan.config(text="⛶ Enlarge", bg="#0284c7")
        self.root.after(60, self._reset_view)

    def _set_status(self, msg: str):
        self.root.after(0, lambda m=msg: self.status_lbl.config(text=m))

    def _recalc_counts(self):
        total = len(self.records)
        matched = sum(1 for r in self.records if r["tag"] in ("MATCH", "FIXED_ON_HMS"))
        mismatch = sum(1 for r in self.records if r["tag"] in ("MISMATCH", "STILL_MISMATCH"))
        not_found = sum(1 for r in self.records if r["tag"] == "NOT_FOUND")
        cached_scans = sum(1 for r in self.records if r.get("hms_fetched"))
        done = matched + mismatch + not_found
        pct = int((done / total) * 100) if total > 0 else 0

        self.counts = {"total": total, "matched": matched, "mismatch": mismatch, "not_found": not_found, "done": done}

        def _upd():
            for k in ("total", "matched", "mismatch", "not_found"):
                self.kpi_labels[k].config(text=str(self.counts[k]))
            self.lbl_prefetch_badge.config(text=f"BG Cached: {cached_scans}")
            self.progress.config(maximum=max(1, total), value=done)
            self.lbl_prog_pct.config(text=f"{done} / {total} ({pct}%)")

        self.root.after(0, _upd)

    def _evaluate_record_against_masar(self, rec: dict):
        if not self.by_passport:
            return

        hms_pp = clean_passport(rec["hms_pp"]) if rec["hms_pp"] not in ("", "-") else ""
        csv_pp = clean_passport(rec["csv_pp"]) if rec["csv_pp"] not in ("", "-") else ""
        active_pp = hms_pp if rec.get("hms_fetched") and hms_pp else csv_pp

        masar_entry = self.by_passport.get(active_pp) if active_pp else None

        if rec.get("hms_fetched"):
            if masar_entry and active_pp and active_pp == masar_entry["passport"]:
                clean_m_name, _ = strip_trailing_group_ref(masar_entry["name"])
                rec["masar_name"] = clean_m_name or "-"
                rec["masar_pp"] = masar_entry["passport"]
                rec["masar_mofa"] = masar_entry["mofa"] or "-"
                rec["masar_visa_status"] = masar_entry.get("visa_status") or "-"

                name_ok = names_match(clean_m_name, rec["hms_given"], rec["hms_surname"])
                if name_ok:
                    rec["tag"] = "MATCH"
                    rec["status"] = "VERIFIED MATCH (HMS)"
                else:
                    rec["tag"] = "MISMATCH"
                    rec["status"] = "ERROR: NAME MISMATCH (PP MATCHED)"
            else:
                rec["masar_name"] = "NOT IN MASAR LIVE"
                rec["masar_pp"] = "NOT IN MASAR LIVE"
                rec["masar_mofa"] = "-"
                rec["masar_visa_status"] = "-"
                rec["tag"] = "MISMATCH"
                rec["status"] = f"ERROR: PP {active_pp or 'MISSING'} NOT IN MASAR"
            return

        if masar_entry and csv_pp and csv_pp == masar_entry["passport"]:
            clean_m_name, _ = strip_trailing_group_ref(masar_entry["name"])
            rec["masar_name"] = clean_m_name or "-"
            rec["masar_pp"] = masar_entry["passport"]
            rec["masar_mofa"] = masar_entry["mofa"] or "-"
            rec["masar_visa_status"] = masar_entry.get("visa_status") or "-"

            has_csv_name = bool(rec.get("csv_given") or rec.get("csv_surname") or rec.get("csv_full_name"))
            name_ok = names_match(clean_m_name, rec.get("csv_given", ""), rec.get("csv_surname", "")) if has_csv_name else True

            if name_ok:
                rec["tag"] = "MATCH"
                rec["status"] = "VERIFIED MATCH (CSV)"
            else:
                rec["tag"] = "MISMATCH"
                rec["status"] = "QUEUED FOR HMS: NAME MISMATCH (PP MATCHED)"
        else:
            rec["masar_name"] = "NOT IN MASAR LIVE"
            rec["masar_pp"] = "NOT IN MASAR LIVE"
            rec["masar_mofa"] = "-"
            rec["masar_visa_status"] = "-"
            rec["tag"] = "MISMATCH"
            rec["status"] = f"QUEUED FOR HMS: PP {csv_pp or 'MISSING'} NOT IN MASAR"

    def _run_fast_csv_precheck(self, source_desc: str):
        if not self.records or not self.by_passport:
            return
        t0 = time.perf_counter()
        for rec in self.records:
            self._evaluate_record_against_masar(rec)
        elapsed_ms = int((time.perf_counter() - t0) * 1000)

        self._recalc_counts()
        self._rebuild_tree()
        self._show_record_details(self.records[self.current_index])

        need_hms = sum(1 for r in self.records if r["tag"] != "MATCH")
        self._set_status(
            f"CSV Pre-Check done in {elapsed_ms}ms ({source_desc}): "
            f"{self.counts['matched']:,} Matched | {need_hms:,} Mismatches ready for background HMS pre-fetch."
        )

    def _apply_indexed_masar_data(self, parsed: dict[str, dict], source_desc: str, file_path: str = ""):
        self.by_passport = parsed
        if file_path:
            self.masar_local_path = file_path
            save_last_paths(masar_path=file_path)
        self.masar_source_label.set(f"{source_desc} ({len(parsed):,} records)")

        if self.records:
            self._run_fast_csv_precheck(source_desc)
        else:
            self._set_status(f"Indexed {len(parsed):,} Masar records from {source_desc}. Now load your CNIC CSV!")

    def _pick_local_masar_file(self):
        path = filedialog.askopenfilename(filetypes=[("Excel, CSV, or PDF", "*.xlsx *.xls *.csv *.pdf"), ("All Files", "*.*")])
        if not path:
            return
        threading.Thread(target=lambda: self._safe_load_local(path), daemon=True).start()

    def _safe_load_local(self, path: str):
        try:
            parsed = parse_masar_file_by_passport(path, status_cb=self._set_status)
            if not parsed:
                raise RuntimeError(f"No passport records found in '{os.path.basename(path)}'.")
            self.root.after(0, lambda: self._apply_indexed_masar_data(parsed, f"Local: {os.path.basename(path)}", file_path=path))
        except Exception as e:
            err_msg = str(e)
            self._set_status(f"File Error: {err_msg}")
            self.root.after(0, lambda m=err_msg: messagebox.showerror("Masar File Error", m))

    def _request_live_masar_fetch(self):
        self.fetch_live_btn.config(state="disabled")
        self._set_status("Fetching live Masar Pilgrims via internal API (10 restricted columns)...")
        self.live_fetch_requested.set()

    def _pick_cnic_csv(self):
        path = filedialog.askopenfilename(filetypes=[("CSV or Excel", "*.csv *.xlsx *.xls"), ("All Files", "*.*")])
        if not path:
            return
        try:
            self.records = load_cnic_records(path)
            self.cnic_csv_path.set(path)
            save_last_paths(cnic_path=path)

            if self.auto_resume.get():
                merge_saved_verification(self.records)

            if self.by_passport:
                self._run_fast_csv_precheck(os.path.basename(path))
            else:
                self._recalc_counts()
                self._rebuild_tree()
                self._set_status(f"Loaded {len(self.records):,} CSV rows. Now fetch/load Masar data to run instant CSV matching!")

            if self.records:
                self.current_index = 0
                self._show_record_details(self.records[0])
        except Exception as e:
            messagebox.showerror("CNIC CSV Error", str(e))

    def _set_filter(self, filter_tag: str):
        self.active_filter = filter_tag
        self._rebuild_tree()

    def _display_name_for_row(self, rec: dict) -> str:
        if rec["hms_combined"] not in ("", "-"):
            return rec["hms_combined"]
        if rec.get("csv_full_name"):
            return f"{rec['csv_full_name']} (CSV)"
        return "-"

    def _display_pp_for_row(self, rec: dict) -> str:
        if rec["hms_pp"] not in ("", "-"):
            return rec["hms_pp"]
        if rec.get("csv_pp"):
            return f"{rec['csv_pp']} (CSV)"
        return "-"

    def _rebuild_tree(self):
        def _ref():
            prev_sel = self.tree.selection()
            self.tree.delete(*self.tree.get_children())
            for idx, rec in enumerate(self.records):
                if self.active_filter == "ALL" or rec["tag"] == self.active_filter:
                    self.tree.insert(
                        "", "end", iid=str(idx),
                        values=(
                            rec["idx"], rec["cnic"], rec["masar_name"], self._display_name_for_row(rec),
                            rec["masar_pp"], self._display_pp_for_row(rec), rec.get("masar_visa_status", "-"),
                            rec["status"], rec["comment"]
                        ),
                        tags=(rec["tag"],)
                    )
            if prev_sel and self.tree.exists(prev_sel[0]):
                self.tree.selection_set(prev_sel[0])
                self.tree.see(prev_sel[0])
        self.root.after(0, _ref)

    def _update_single_tree_row(self, idx: int):
        def _upd():
            if idx < 0 or idx >= len(self.records):
                return
            rec = self.records[idx]
            iid = str(idx)
            matches_filter = (self.active_filter == "ALL" or rec["tag"] == self.active_filter)

            if self.tree.exists(iid):
                if matches_filter:
                    self.tree.item(
                        iid,
                        values=(
                            rec["idx"], rec["cnic"], rec["masar_name"], self._display_name_for_row(rec),
                            rec["masar_pp"], self._display_pp_for_row(rec), rec.get("masar_visa_status", "-"),
                            rec["status"], rec["comment"]
                        ),
                        tags=(rec["tag"],)
                    )
                else:
                    self.tree.delete(iid)
            elif matches_filter:
                insert_pos = "end"
                for child in self.tree.get_children():
                    if int(child) > idx:
                        insert_pos = self.tree.index(child)
                        break
                self.tree.insert(
                    "", insert_pos, iid=iid,
                    values=(
                        rec["idx"], rec["cnic"], rec["masar_name"], self._display_name_for_row(rec),
                        rec["masar_pp"], self._display_pp_for_row(rec), rec.get("masar_visa_status", "-"),
                        rec["status"], rec["comment"]
                    ),
                    tags=(rec["tag"],)
                )

            if idx == self.current_index:
                self._show_record_details(rec)

        self.root.after(0, _upd)

    def _fill_boxes_from_masar_name(self):
        if not self.records:
            return
        rec = self.records[self.current_index]
        m_name = rec.get("masar_name", "")
        if m_name and m_name not in ("-", "NOT IN MASAR LIVE"):
            cleaned = collapse_repeated_name_parts(m_name)
            parts = cleaned.split()
            if len(parts) > 1:
                self.edit_given_var.set(" ".join(parts[:-1]))
                self.edit_surname_var.set(parts[-1])
            else:
                self.edit_given_var.set(parts[0])
                self.edit_surname_var.set("")

        m_pp = rec.get("masar_pp", "")
        if m_pp and m_pp not in ("-", "NOT IN MASAR LIVE"):
            self.edit_passport_var.set(clean_passport(m_pp))

    def _run_mrz_for_index(self, idx: int, notify_if_current: bool = False):
        if idx < 0 or idx >= len(self.records):
            return
        rec = self.records[idx]
        scan_bytes = rec.get("scan_bytes")
        if not scan_bytes:
            if notify_if_current and self.current_index == idx:
                self._set_status("No scanned passport image loaded yet for this row.")
            return

        def _run_mrz():
            given, surname, mrz_pp = extract_mrz_from_scan_bytes(scan_bytes)
            if given or surname or mrz_pp:
                rec["mrz_given"] = given
                rec["mrz_surname"] = surname
                rec["mrz_pp"] = mrz_pp
                rec["mrz_parsed"] = True

                def _apply():
                    if self.current_index == idx:
                        if surname or given:
                            self.edit_surname_var.set(surname)
                            self.edit_given_var.set(given)
                        if mrz_pp:
                            self.edit_passport_var.set(mrz_pp)
                        if notify_if_current:
                            self._set_status(
                                f"Passport MRZ Read -> Surname: '{surname}' | Given: '{given}' | PP: '{mrz_pp or self.edit_passport_var.get()}'"
                            )

                self.root.after(0, _apply)
            elif notify_if_current and self.current_index == idx:
                self._set_status("Could not read MRZ lines clearly from this scan — type Surname, Given & PP manually.")

        threading.Thread(target=_run_mrz, daemon=True).start()

    def _trigger_mrz_extract(self, force_notify: bool = True):
        self._run_mrz_for_index(self.current_index, notify_if_current=force_notify)

    def _show_record_details(self, rec: dict):
        is_err = rec["tag"] in ("MISMATCH", "NOT_FOUND", "STILL_MISMATCH")
        if rec["tag"] == "FIXED_ON_HMS":
            border_col = "#38bdf8"
            bg_col = "#0c4a6e"
            fg_col = "#e0f2fe"
        elif rec["tag"] == "STILL_MISMATCH":
            border_col = "#f59e0b"
            bg_col = "#451a03"
            fg_col = "#fef3c7"
        else:
            border_col = "#ef4444" if is_err else ("#10b981" if rec["tag"] == "MATCH" else "#334155")
            bg_col = "#450a0a" if rec["tag"] == "MISMATCH" else "#0f172a"
            fg_col = "#fecaca" if is_err else "#f8fafc"

        shown_given = rec["hms_given"] if rec["hms_given"] != "-" else (rec.get("csv_given") or "-")
        shown_surname = rec["hms_surname"] if rec["hms_surname"] != "-" else (rec.get("csv_surname") or "-")
        shown_combined = rec["hms_combined"] if rec["hms_combined"] != "-" else (rec.get("csv_full_name") or "-")
        shown_pp = rec["hms_pp"] if rec["hms_pp"] != "-" else (rec.get("csv_pp") or "-")
        src_tag = "HMS" if rec.get("hms_fetched") else "CSV"

        self.detail_card.config(highlightbackground=border_col, bg=bg_col)
        self.lbl_card_title.config(
            text=f"RECORD #{rec['idx']} — {rec['status'].upper()}",
            fg="#38bdf8" if rec["tag"] == "FIXED_ON_HMS" else ("#fca5a5" if is_err else "#38bdf8"),
            bg=bg_col
        )
        info_txt = (
            f"CNIC:             {rec['cnic']}\n"
            f"{src_tag} Name Split:   Surname = {shown_surname}   |   Given = {shown_given}\n"
            f"{src_tag} Combined:     {shown_combined}\n"
            f"Masar Live Name:  {rec['masar_name']}\n"
            f"Passport No:      {src_tag} = {shown_pp}   |   Masar = {rec['masar_pp']}   |   Visa Status: {rec.get('masar_visa_status', '-')}"
        )
        if rec.get("audit_checked"):
            info_txt += (
                f"\n[PREVIOUS (OLD)]  Name = {rec.get('prev_hms_name', '-')}   |   PP = {rec.get('prev_hms_pp', '-')}\n"
                f"[LIVE HMS NOW]    Name = {rec['hms_combined']}   |   PP = {rec['hms_pp']}"
            )

        self.txt_fields.config(state="normal", bg=bg_col, fg=fg_col)
        self.txt_fields.delete("1.0", "end")
        self.txt_fields.insert("1.0", info_txt)
        self.txt_fields.config(state="disabled")

        if rec.get("mrz_parsed") and (rec.get("mrz_given") or rec.get("mrz_surname")):
            self.edit_surname_var.set(rec.get("mrz_surname", ""))
            self.edit_given_var.set(rec.get("mrz_given", ""))
        else:
            self.edit_surname_var.set("" if shown_surname == "-" else shown_surname)
            self.edit_given_var.set("" if shown_given == "-" else shown_given)

        if rec.get("mrz_parsed") and rec.get("mrz_pp"):
            self.edit_passport_var.set(rec["mrz_pp"])
        else:
            self.edit_passport_var.set("" if shown_pp == "-" else shown_pp)

        self.btn_paste_hms.config(text="📋 Paste & Save HMS")
        self.btn_edit_masar.config(text=f"✎ Edit on Masar ({rec['masar_pp']})" if rec["masar_pp"] not in ("-", "NOT IN MASAR LIVE") else "✎ Edit on Masar")
        if rec["comment"]:
            self.comment_var.set(rec["comment"])

        if rec.get("scan_bytes"):
            self.pil_original = Image.open(io.BytesIO(rec["scan_bytes"])).convert("RGB")
            self.rotation_deg = 0
            self._reset_view()
            if not rec.get("mrz_parsed") and rec["tag"] != "MATCH":
                self._trigger_mrz_extract(force_notify=False)
        else:
            self.pil_original = None
            self._render_image()

    def _queue_hms_check_if_mismatch(self, idx: int):
        if idx < 0 or idx >= len(self.records):
            return
        rec = self.records[idx]
        if rec["tag"] in ("MATCH", "FIXED_ON_HMS"):
            return
        if not self.chrome_connected.is_set():
            self._set_status(
                f"Record #{rec['idx']} ({rec['cnic']}) is a mismatch — click '▶ Connect Chrome' first to check it silently on HMS."
            )
            return
        if not rec.get("hms_fetched") or not rec.get("scan_bytes"):
            self.priority_inspect_idx = idx
            self._set_status(f"Fetching Record #{rec['idx']} ({rec['cnic']}) now (next mismatches will pre-fetch in background)...")

    def _find_next_unfetched_mismatch_idx(self) -> int | None:
        if not self.records:
            return None
        total = len(self.records)
        start = self.current_index
        for offset in range(1, total + 1):
            cand = (start + offset) % total
            rec = self.records[cand]
            if rec["tag"] in ("MISMATCH", "NOT_FOUND") and not rec.get("hms_fetched"):
                return cand
        return None

    def _select_and_inspect_index(self, idx: int):
        if idx < 0 or idx >= len(self.records):
            return
        self.current_index = idx
        rec = self.records[idx]
        self._show_record_details(rec)
        if self.tree.exists(str(idx)):
            self.tree.selection_set(str(idx))
            self.tree.see(str(idx))
        self._queue_hms_check_if_mismatch(idx)

    def _on_row_select(self, event):
        sel = self.tree.selection()
        if not sel:
            return
        idx = int(sel[0])
        self.current_index = idx
        rec = self.records[idx]
        self._show_record_details(rec)
        self._queue_hms_check_if_mismatch(idx)

    def _prev_record(self):
        if self.records and self.current_index > 0:
            self._select_and_inspect_index(self.current_index - 1)

    def _next_record(self):
        if self.records and self.current_index < len(self.records) - 1:
            self._select_and_inspect_index(self.current_index + 1)

    def _jump_next_error(self):
        if not self.records:
            return
        total = len(self.records)
        for offset in range(1, total + 1):
            cand = (self.current_index + offset) % total
            if self.records[cand]["tag"] in ("MISMATCH", "NOT_FOUND", "STILL_MISMATCH"):
                self._select_and_inspect_index(cand)
                return
        messagebox.showinfo("No Errors", "No red mismatch records found so far!")

    def _trigger_update_masar_csv(self):
        if not self.records:
            return
        idx = self.current_index
        rec = self.records[idx]

        box_given = normalize_name(self.edit_given_var.get())
        box_surname = normalize_name(self.edit_surname_var.get())
        box_combined = normalize_name(f"{box_given} {box_surname}")
        box_pp = clean_passport(self.edit_passport_var.get())

        authoritative_name = (
            rec["hms_combined"]
            if rec["hms_combined"] not in ("", "-")
            else (box_combined or rec.get("csv_full_name", ""))
        )
        authoritative_pp = (
            clean_passport(rec["hms_pp"])
            if rec["hms_pp"] not in ("", "-")
            else (box_pp or clean_passport(rec.get("csv_pp", "")))
        )
        old_masar_pp = clean_passport(rec["masar_pp"]) if rec["masar_pp"] not in ("", "-", "NOT IN MASAR LIVE") else authoritative_pp

        if not authoritative_name or not authoritative_pp:
            messagebox.showwarning("Missing Data", "Both Pilgrim Name and Passport Number are required to update the Masar CSV.")
            return

        if old_masar_pp and old_masar_pp != authoritative_pp and old_masar_pp in self.by_passport:
            existing_entry = self.by_passport.pop(old_masar_pp)
            existing_entry["passport"] = authoritative_pp
            existing_entry["name"] = authoritative_name
            self.by_passport[authoritative_pp] = existing_entry
        elif authoritative_pp in self.by_passport:
            self.by_passport[authoritative_pp]["name"] = authoritative_name
        else:
            self.by_passport[authoritative_pp] = {
                "name": authoritative_name,
                "passport": authoritative_pp,
                "mofa": rec["hms_mofa"] if rec["hms_mofa"] != "-" else "",
                "group": "",
                "visa_status": rec.get("masar_visa_status") if rec.get("masar_visa_status") != "-" else "New",
            }

        masar_file_msg = ""
        if self.masar_local_path and os.path.isfile(self.masar_local_path):
            try:
                saved = update_masar_file_row(
                    self.masar_local_path,
                    target_passport=authoritative_pp,
                    new_pilgrim_name=authoritative_name,
                    old_passport=old_masar_pp,
                )
                if saved:
                    masar_file_msg = f" & updated '{os.path.basename(self.masar_local_path)}'"
                else:
                    masar_file_msg = f" (Passport {authoritative_pp} not found in '{os.path.basename(self.masar_local_path)}')"
            except PermissionError:
                messagebox.showwarning(
                    "Masar File Open",
                    f"Close '{os.path.basename(self.masar_local_path)}' in Excel first so the script can write the update!"
                )
                return
            except Exception as err:
                masar_file_msg = f" (CSV write warning: {err})"

        rec["masar_name"] = authoritative_name
        rec["masar_pp"] = authoritative_pp
        rec["tag"] = "MATCH"
        rec["status"] = "VERIFIED MATCH (Masar Updated)"
        if not rec["comment"]:
            rec["comment"] = "MASAR UPDATED"

        self._recalc_counts()
        self._update_single_tree_row(idx)
        self._show_record_details(rec)
        self._export_report(silent=True)

        msg = f"✔ Record #{rec['idx']} Marked Matched ({authoritative_name} • {authoritative_pp}){masar_file_msg}"
        self._set_status(msg)
        self._show_toast_banner(f"✔ Masar Updated!\n{authoritative_name} ({authoritative_pp})", bg_color="#065f46")
        self.root.after(200, lambda s_idx=idx: self._advance_to_next_mismatch_after_save(s_idx))

    def _manual_override(self, action: str):
        if not self.records:
            return
        rec = self.records[self.current_index]
        comment_txt = self.comment_var.get().strip().upper()
        if comment_txt:
            self.comment_options = save_comment_to_history(comment_txt, self.comment_options)
            self.comment_combo["values"] = self.comment_options

        rec["comment"] = comment_txt
        if action == "MATCH":
            if comment_txt == "MASAR UPDATED":
                self._trigger_update_masar_csv()
                return
            rec["tag"] = "MATCH"
            rec["status"] = "VERIFIED MATCH (Manual)"
        elif action == "MISMATCH":
            rec["tag"] = "MISMATCH"
            rec["status"] = f"ERROR: {comment_txt or 'MANUAL ERROR'}"

        self._recalc_counts()
        self._update_single_tree_row(self.current_index)
        self._show_record_details(rec)
        self._export_report(silent=True)

    def _trigger_paste_to_hms(self):
        if not self.records:
            return
        idx = self.current_index
        rec = self.records[idx]
        cnic = format_cnic_hyphen(rec.get("cnic", ""))
        if not cnic:
            messagebox.showwarning("Missing CNIC", "No valid CNIC found on this record.")
            return

        surname_val = self.edit_surname_var.get().strip()
        given_val = self.edit_given_var.get().strip()
        passport_val = clean_passport(self.edit_passport_var.get())

        if not given_val and not surname_val and not passport_val:
            messagebox.showwarning("Empty Fields", "Please enter Given Name, Surname, or Passport No. first.")
            return

        old_pp = clean_passport(rec["hms_pp"]) if rec["hms_pp"] not in ("", "-") else clean_passport(rec.get("csv_pp", ""))
        pp_changed = bool(passport_val and old_pp and passport_val != old_pp)
        reason_str = DEFAULT_AUDIT_REASON_WITH_PP if pp_changed else DEFAULT_AUDIT_REASON

        if self.chrome_connected.is_set():
            self.hms_edit_payload = {
                "idx": idx,
                "cnic": cnic,
                "given": given_val,
                "surname": surname_val,
                "passport": passport_val,
                "reason": reason_str,
            }
            self._set_status(
                f"Silently updating HMS for {cnic}: Surname='{surname_val}', Given='{given_val}', PP='{passport_val}'..."
            )
        else:
            messagebox.showinfo(
                "Connect Chrome First",
                "Click '▶ Connect Chrome' first so the script can paste, save on HMS, auto-sync, and advance to the next record."
            )

    def _trigger_manual_hms_sync(self):
        if not self.records:
            return
        idx = self.current_index
        rec = self.records[idx]
        cnic = format_cnic_hyphen(rec.get("cnic", ""))
        if not cnic:
            return
        if self.chrome_connected.is_set():
            self.pending_hms_sync = {"idx": idx, "cnic": cnic, "immediate": True, "advance_after": False}
            self._set_status(f"Silently syncing live HMS name & passport for Record #{rec['idx']} ({cnic})...")
        else:
            messagebox.showinfo("Connect Chrome First", "Click '▶ Connect Chrome' first to fetch live data from HMS.")

    def _trigger_edit_on_masar(self):
        if not self.records:
            return
        rec = self.records[self.current_index]
        target_pp = (
            rec["masar_pp"]
            if rec["masar_pp"] not in ("-", "NOT IN MASAR LIVE")
            else (clean_passport(self.edit_passport_var.get()) or (rec["hms_pp"] if rec["hms_pp"] != "-" else rec.get("csv_pp", "")))
        )
        if not target_pp or target_pp == "-":
            return
        self.root.clipboard_clear()
        self.root.clipboard_append(target_pp)
        self.root.update()
        self._set_status(f"Copied '{target_pp}' to clipboard! Edit on Masar, then click '💾 Update Masar CSV' to save it.")

    def _reset_view(self):
        if not self.pil_original:
            return
        cw = max(300, self.canvas.winfo_width())
        ch = max(300, self.canvas.winfo_height())
        iw, ih = self.pil_original.size
        if self.rotation_deg % 180 != 0:
            iw, ih = ih, iw
        self.zoom_factor = min(cw / iw, ch / ih, 2.5)
        self.pan_x = 0
        self.pan_y = 0
        self._render_image()

    def _zoom(self, factor: float):
        if not self.pil_original:
            return
        self.zoom_factor = max(0.15, min(6.0, self.zoom_factor * factor))
        self._render_image()

    def _rotate(self, delta_deg: int):
        if not self.pil_original:
            return
        self.rotation_deg = (self.rotation_deg + delta_deg) % 360
        self._render_image()

    def _on_drag_start(self, event):
        self._drag_start = (event.x, event.y)

    def _on_drag_move(self, event):
        if not self._drag_start or not self.pil_original:
            return
        dx = event.x - self._drag_start[0]
        dy = event.y - self._drag_start[1]
        self._drag_start = (event.x, event.y)
        self.pan_x += dx
        self.pan_y += dy
        self._render_image()

    def _render_image(self):
        self.canvas.delete("all")
        if not self.pil_original:
            self.canvas.create_text(
                self.canvas.winfo_width() // 2,
                self.canvas.winfo_height() // 2,
                text="Scanned Passport Bio Page Preview\n(Pre-fetching upcoming mismatch records silently in background...)",
                fill="#64748b", font=("Segoe UI", 11), justify="center"
            )
            return

        img = self.pil_original
        if self.rotation_deg != 0:
            img = img.rotate(-self.rotation_deg, expand=True)

        new_w = max(10, int(img.width * self.zoom_factor))
        new_h = max(10, int(img.height * self.zoom_factor))
        resized = img.resize((new_w, new_h), Image.Resampling.LANCZOS)
        self.tk_image = ImageTk.PhotoImage(resized)

        cx = (self.canvas.winfo_width() // 2) + self.pan_x
        cy = (self.canvas.winfo_height() // 2) + self.pan_y
        self.canvas.create_image(cx, cy, image=self.tk_image, anchor="center")
        self.lbl_zoom.config(text=f"{int(self.zoom_factor * 100)}% | {self.rotation_deg}°")

    def _start_browser(self):
        if not self.records:
            messagebox.showwarning("Missing CNIC File", "Please load your Pilgrims CNIC CSV file first.")
            return

        self.open_btn.config(state="disabled")
        threading.Thread(target=self._worker, daemon=True).start()

    def _get_silent_hms_worker_page(self, context, current_bg_page):
        if current_bg_page and not current_bg_page.is_closed():
            return current_bg_page

        prev_active = None
        for pg in context.pages:
            try:
                if not pg.is_closed() and pg.evaluate("() => document.hasFocus()"):
                    prev_active = pg
                    break
            except Exception:
                continue

        bg_pg = context.new_page()
        bg_pg.set_default_timeout(30000)
        bg_pg.goto(HMS_PORTAL_URL, wait_until="domcontentloaded", timeout=30000)

        if prev_active and not prev_active.is_closed():
            try:
                prev_active.bring_to_front()
            except Exception:
                pass

        return bg_pg

    def _extract_row_card_data(self, target_row) -> dict:
        return target_row.evaluate(
            """(tr) => {
                const tds = [...tr.querySelectorAll('td')];
                const appCell = tds[0];
                let fullName = '';
                let passportNo = '';
                let currentMasar = '';

                if (appCell) {
                    const clone = appCell.cloneNode(true);
                    clone.querySelectorAll('.badge, span.badge, [class*="badge"]').forEach(b => b.remove());
                    const lines = (clone.innerText || '')
                        .split(/\\r?\\n/)
                        .map(s => s.trim())
                        .filter(Boolean);

                    if (lines.length > 0) {
                        fullName = lines[0]
                            .replace(/\\b(LEADER|MEMBER)\\b/gi, '')
                            .replace(/#\\d+\\s*\\([^)]*\\)/g, '')
                            .trim();
                    }

                    const fullCellTxt = appCell.innerText || '';
                    const ppMatch = fullCellTxt.match(/\\b([A-Z]{2}\\d{7}|[A-Z]\\d{7,8})\\b/i);
                    if (ppMatch) passportNo = ppMatch[1].toUpperCase();
                }

                const rowTxt = tr.innerText || '';
                const masarMatch = rowTxt.match(/Masar:\\s*(\\d{6,10})/i) || rowTxt.match(/#\\s*(\\d{7,10})/);
                if (masarMatch) currentMasar = masarMatch[1];

                return { fullName, passportNo, currentMasar };
            }"""
        )

    def _handle_open_and_paste_hms_if_requested(self, context, hms_page):
        payload = self.hms_edit_payload
        if not payload:
            return
        self.hms_edit_payload = None

        idx = payload["idx"]
        cnic = payload["cnic"]
        given_val = payload["given"]
        surname_val = payload["surname"]
        passport_val = payload.get("passport", "")
        reason_val = payload.get("reason") or DEFAULT_AUDIT_REASON
        edit_url = HMS_EDIT_DETAILS_URL.format(cnic=quote(cnic))

        save_clicked = False

        with self.browser_lock:
            try:
                prev_active = None
                for pg in context.pages:
                    try:
                        if not pg.is_closed() and "/admin/applicants/edit-details" not in pg.url and pg.evaluate("() => document.hasFocus()"):
                            prev_active = pg
                            break
                    except Exception:
                        continue

                edit_tab = next(
                    (pg for pg in context.pages if not pg.is_closed() and "/admin/applicants/edit-details" in pg.url),
                    None,
                )
                if edit_tab is None:
                    edit_tab = context.new_page()
                    if prev_active and not prev_active.is_closed():
                        try:
                            prev_active.bring_to_front()
                        except Exception:
                            pass

                edit_tab.goto(edit_url, wait_until="domcontentloaded", timeout=30000)

                given_loc = edit_tab.locator(
                    "input[name*='given' i]:visible, input[id*='given' i]:visible, "
                    "input[name*='first' i]:visible, input[id*='first' i]:visible"
                ).first

                if given_loc.count() == 0:
                    edit_tab.wait_for_timeout(1200)

                edit_tab.evaluate(
                    """({ givenVal, surnameVal, passportVal, reasonVal }) => {
                        const setNativeVal = (el, val) => {
                            if (!el || !val) return false;
                            el.focus();
                            const proto = el.tagName === 'TEXTAREA'
                                ? Object.getOwnPropertyDescriptor(window.HTMLTextAreaElement.prototype, 'value')
                                : Object.getOwnPropertyDescriptor(window.HTMLInputElement.prototype, 'value');
                            if (proto && proto.set) proto.set.call(el, val);
                            else el.value = val;
                            el.dispatchEvent(new Event('input', { bubbles: true }));
                            el.dispatchEvent(new Event('change', { bubbles: true }));
                            el.dispatchEvent(new Event('blur', { bubbles: true }));
                            return true;
                        };

                        const findFieldByLabel = (keywords, tagSelector) => {
                            const labels = [...document.querySelectorAll('label, span, div, p')];
                            for (const lbl of labels) {
                                const txt = (lbl.innerText || '').trim().toUpperCase();
                                if (!txt || txt.length > 65) continue;
                                if (keywords.some(k => txt.includes(k))) {
                                    if (lbl.htmlFor) {
                                        const byFor = document.getElementById(lbl.htmlFor);
                                        if (byFor) return byFor;
                                    }
                                    const parent = lbl.closest('div');
                                    if (parent) {
                                        const field = parent.querySelector(tagSelector);
                                        if (field) return field;
                                    }
                                }
                            }
                            return null;
                        };

                        const inpSel = 'input[type="text"], input:not([type="hidden"]):not([type="file"]):not([type="checkbox"])';
                        let givenInput = document.querySelector('input[name*="given" i], input[id*="given" i], input[name*="first" i], input[id*="first" i]')
                            || findFieldByLabel(['GIVEN NAME'], inpSel);
                        let surnameInput = document.querySelector('input[name*="sur" i], input[id*="sur" i], input[name*="last" i], input[id*="last" i]')
                            || findFieldByLabel(['SURNAME', 'LAST NAME'], inpSel);
                        let passportInput = document.querySelector('input[name*="passport_no" i], input[name*="passport_number" i], input[id*="passport_no" i], input[id*="passport_number" i], input[name*="passport" i]')
                            || findFieldByLabel(['PASSPORT NUMBER', 'PASSPORT NO'], inpSel);
                        let reasonBox = document.querySelector('textarea[name*="reason" i], textarea[id*="reason" i], textarea[name*="audit" i], textarea[id*="audit" i]')
                            || findFieldByLabel(['AUDIT REASON', 'REASON FOR MODIFICATION'], 'textarea, input[type="text"]')
                            || [...document.querySelectorAll('textarea')].pop()
                            || null;

                        setNativeVal(givenInput, givenVal);
                        setNativeVal(surnameInput, surnameVal);
                        if (passportVal) setNativeVal(passportInput, passportVal);
                        setNativeVal(reasonBox, reasonVal);
                        if (reasonBox) reasonBox.scrollIntoView({ behavior: 'instant', block: 'center' });
                    }""",
                    {
                        "givenVal": given_val,
                        "surnameVal": surname_val,
                        "passportVal": passport_val,
                        "reasonVal": reason_val,
                    },
                )

                save_btn = edit_tab.locator(
                    "button:has-text('Save Changes'):visible, input[type='submit'][value*='Save' i]:visible, "
                    "button[type='submit']:has-text('Save'):visible"
                ).first

                if save_btn.count() > 0:
                    save_btn.scroll_into_view_if_needed()
                    edit_tab.wait_for_timeout(200)
                    save_btn.click(timeout=15000)
                    save_clicked = True

                    edit_tab.wait_for_timeout(900)
                    confirm_popup_btn = edit_tab.locator(".swal2-confirm:visible").first
                    if confirm_popup_btn.count() > 0:
                        confirm_popup_btn.click(timeout=8000)
                        edit_tab.wait_for_timeout(900)

                    try:
                        edit_tab.wait_for_load_state("networkidle", timeout=8000)
                    except Exception:
                        edit_tab.wait_for_timeout(1200)
                else:
                    self._set_status(
                        f"Pasted fields for {cnic}, but 'Save Changes' button was not visible — click Save manually, then '🔄 Sync'."
                    )
            except Exception as err:
                self._set_status(f"HMS Edit Tab Notice: {str(err).splitlines()[0][:70]}")

        if save_clicked:
            self._sync_record_and_update_source_csv(context, self._silent_hms_page, idx, cnic, advance_after=True)

    def _advance_to_next_mismatch_after_save(self, saved_idx: int):
        if not self.records:
            return
        total = len(self.records)
        for offset in range(1, total + 1):
            cand = (saved_idx + offset) % total
            if self.records[cand]["tag"] in ("MISMATCH", "NOT_FOUND", "STILL_MISMATCH"):
                self._select_and_inspect_index(cand)
                return
        if saved_idx + 1 < total:
            self._select_and_inspect_index(saved_idx + 1)

    def _sync_record_and_update_source_csv(self, context, hms_page, idx: int, cnic: str, advance_after: bool = False):
        rec = self.records[idx]
        self._set_status(f"Saved on HMS! Silently auto-syncing live HMS record for #{rec['idx']} ({cnic})...")

        try:
            need_scan = not bool(rec.get("scan_bytes"))
            self._process_single_index(context, self._silent_hms_page, idx, fetch_scan=need_scan)
            if not rec.get("comment"):
                rec["comment"] = "UPDATED ON HMS"

            csv_updated_note = ""
            if rec["tag"] == "MATCH":
                src_file = self.cnic_csv_path.get().strip()
                if src_file and os.path.isfile(src_file):
                    try:
                        ok = update_source_cnic_file_row(
                            src_file,
                            target_cnic=cnic,
                            new_given=rec["hms_given"] if rec["hms_given"] != "-" else "",
                            new_surname=rec["hms_surname"] if rec["hms_surname"] != "-" else "",
                            new_combined=rec["hms_combined"] if rec["hms_combined"] != "-" else "",
                            new_passport=rec["hms_pp"] if rec["hms_pp"] != "-" else "",
                        )
                        if ok:
                            rec["csv_given"] = rec["hms_given"]
                            rec["csv_surname"] = rec["hms_surname"]
                            rec["csv_full_name"] = rec["hms_combined"]
                            if rec["hms_pp"] not in ("", "-"):
                                rec["csv_pp"] = rec["hms_pp"]
                            csv_updated_note = f" & updated '{os.path.basename(src_file)}'"
                    except PermissionError:
                        csv_updated_note = " (Close open CSV/Excel file so it can be updated!)"
                    except Exception:
                        pass

            self._recalc_counts()
            self._update_single_tree_row(idx)
            self._export_report(silent=True)

            msg = f"✔ Record #{rec['idx']} Updated ({rec['hms_combined']} • {rec['hms_pp']}) — {rec['status']}{csv_updated_note}"
            self._set_status(msg)
            self._show_toast_banner(
                f"✔ Record #{rec['idx']} Updated!\n{rec['hms_combined']} ({rec['hms_pp']})",
                bg_color="#065f46" if rec["tag"] == "MATCH" else "#b45309",
            )

            if advance_after:
                self.root.after(200, lambda s_idx=idx: self._advance_to_next_mismatch_after_save(s_idx))
        except Exception as sync_err:
            self._set_status(f"HMS Auto-Sync Error: {str(sync_err).splitlines()[0][:75]}")

    def _check_and_sync_saved_hms_edit(self, context, hms_page):
        sync_info = self.pending_hms_sync
        if not sync_info:
            return

        idx = sync_info["idx"]
        cnic = sync_info["cnic"]
        is_immediate = sync_info.get("immediate", False)
        advance_after = sync_info.get("advance_after", False)

        if not is_immediate:
            if time.time() - sync_info.get("armed_at", 0) > 600:
                self.pending_hms_sync = None
                return

            edit_tab = next(
                (pg for pg in context.pages if not pg.is_closed() and "/admin/applicants/edit-details" in pg.url),
                None,
            )
            if edit_tab is None:
                return

            try:
                save_detected = edit_tab.evaluate(
                    """() => {
                        const bodyTxt = (document.body.innerText || '').toLowerCase();
                        return bodyTxt.includes('updated successfully') ||
                            bodyTxt.includes('saved successfully') ||
                            bodyTxt.includes('applicant updated') ||
                            !!document.querySelector('.swal2-success, .alert-success, .toast-success');
                    }"""
                )
            except Exception:
                save_detected = False

            if not save_detected:
                return

        self.pending_hms_sync = None
        self._sync_record_and_update_source_csv(context, self._silent_hms_page, idx, cnic, advance_after=advance_after)

    def _fetch_hms_record_and_scan(self, context, hms_page, cnic: str, fetch_scan: bool = True):
        with self.browser_lock:
            bg_page = self._get_silent_hms_worker_page(context, hms_page)
            self._silent_hms_page = bg_page

            if "/login" in bg_page.url.lower() or bg_page.locator("input[type='password']").count() > 0:
                raise RuntimeError("HMS is on Login screen — log in to hajj.mora.gov.pk in Chrome first!")

            if "/admin/masar/applicants" not in bg_page.url:
                bg_page.goto(HMS_PORTAL_URL, wait_until="domcontentloaded", timeout=30000)
                bg_page.wait_for_timeout(500)

            all_pill = bg_page.locator("a:has-text('All Applicants'), button:has-text('All Applicants')").first
            if all_pill.count() > 0:
                cls = (all_pill.get_attribute("class") or "").lower()
                if "active" not in cls and "bg-dark" not in cls and "btn-dark" not in cls:
                    try:
                        all_pill.click(timeout=4000)
                        bg_page.wait_for_timeout(350)
                    except Exception:
                        pass

            search_box = bg_page.locator(
                "input[type='search']:visible, input[placeholder*='Search' i]:visible, "
                "input[placeholder*='CNIC' i]:visible, .dataTables_filter input:visible"
            ).first

            if search_box.count() == 0:
                search_box = bg_page.locator(
                    "main input[type='text']:visible, .content input[type='text']:visible, form input[type='text']:visible"
                ).first

            search_box.wait_for(state="visible", timeout=10000)
            search_box.fill("")
            search_box.fill(cnic)

            filter_btn = bg_page.locator(
                "button:has-text('Filter'):visible, button:has-text('Search'):visible, button[type='submit']:visible"
            ).first
            if filter_btn.count() > 0:
                filter_btn.click()
            else:
                search_box.press("Enter")

            norm_target = normalize_cnic(cnic)
            target_row = None
            deadline = time.time() + 8.0
            while time.time() < deadline:
                rows = bg_page.locator("table tbody tr")
                cnt = rows.count()
                for i in range(cnt):
                    txt = rows.nth(i).inner_text()
                    if "no matching" in txt.lower() or "no data" in txt.lower():
                        return None
                    if cnic in txt or (norm_target and norm_target in normalize_cnic(txt)):
                        target_row = rows.nth(i)
                        break
                if target_row is not None:
                    break
                bg_page.wait_for_timeout(200)

            if target_row is None:
                return None

            row_data = self._extract_row_card_data(target_row)
            full_name = normalize_name(row_data.get("fullName", ""))
            parts = full_name.split()
            given_name = " ".join(parts[:-1]) if len(parts) > 1 else (parts[0] if parts else "")
            surname = parts[-1] if len(parts) > 1 else ""

            extracted = {
                "passportNo": row_data.get("passportNo", ""),
                "givenName": given_name,
                "surname": surname,
                "fullName": full_name,
                "currentMasar": row_data.get("currentMasar", ""),
                "scan_bytes": None,
            }

            if not fetch_scan and extracted["fullName"] and extracted["passportNo"]:
                return extracted

            view_btn = target_row.locator(
                "a:has-text('View'), a[title*='View' i], a[href*='applicant']"
            ).first

            if view_btn.count() > 0:
                href = view_btn.get_attribute("href")
                if href:
                    detail_url = bg_page.evaluate("(h) => new URL(h, location.href).href", href)
                    try:
                        html_resp = context.request.get(detail_url, timeout=20000)
                        if html_resp.ok:
                            html_txt = html_resp.text()
                            parsed = bg_page.evaluate(
                                """({ html, baseUrl }) => {
                                    const doc = new DOMParser().parseFromString(html, 'text/html');
                                    const bodyText = doc.body ? (doc.body.textContent || '') : '';
                                    const getField = (label) => {
                                        const re = new RegExp(label + '\\\\s*[:\\\\n\\\\t]+\\\\s*([^\\\\n\\\\r]+)', 'i');
                                        const m = bodyText.match(re);
                                        return m ? m[1].trim() : '';
                                    };
                                    const passportNo = getField('Passport No\\\\.?') || getField('Passport Number');
                                    const givenName = getField('Given Name') || getField('First Name');
                                    const surname = getField('Surname') || getField('Last Name');
                                    const currentMasar = getField('Current Masar') || getField('MOFA');

                                    const matchingDivs = [...doc.querySelectorAll('div')].filter(d => {
                                        const txt = (d.textContent || '').toUpperCase();
                                        return (txt.includes('SCANNED PASSPORT PIC') || txt.includes('SCANNED BIO PAGE')) &&
                                               !txt.includes('PASSPORT-SIZE PHOTO') &&
                                               d.querySelectorAll('img').length === 1;
                                    });
                                    matchingDivs.sort((a, b) => (a.textContent || '').length - (b.textContent || '').length);
                                    const bioCard = matchingDivs[0] || null;

                                    let bioImgSrc = bioCard ? (bioCard.querySelector('img')?.getAttribute('src') || '') : '';
                                    if (bioImgSrc && !bioImgSrc.startsWith('data:')) {
                                        bioImgSrc = new URL(bioImgSrc, baseUrl).href;
                                    }

                                    let dlUrl = '';
                                    const dlEl = [...doc.querySelectorAll('a, button')].find(el =>
                                        /Download Scanned Bio Page/i.test(el.textContent || '')
                                    );
                                    if (dlEl && dlEl.getAttribute('href')) {
                                        dlUrl = new URL(dlEl.getAttribute('href'), baseUrl).href;
                                    }

                                    if (!bioImgSrc && !dlUrl) {
                                        const docImgs = [...doc.querySelectorAll('img')]
                                            .map(im => im.getAttribute('src') || '')
                                            .filter(s => s && !/logo|avatar|icon|spinner/i.test(s));
                                        if (docImgs.length >= 2) {
                                            bioImgSrc = new URL(docImgs[1], baseUrl).href;
                                        }
                                    }

                                    return { passportNo, givenName, surname, currentMasar, bioImgSrc, dlUrl };
                                }""",
                                {"html": html_txt, "baseUrl": detail_url},
                            )

                            if not extracted["passportNo"] and parsed.get("passportNo"):
                                extracted["passportNo"] = parsed["passportNo"]
                            if not extracted["currentMasar"] and parsed.get("currentMasar"):
                                extracted["currentMasar"] = parsed["currentMasar"]
                            if not extracted["fullName"] and (parsed.get("givenName") or parsed.get("surname")):
                                extracted["givenName"] = parsed.get("givenName", "")
                                extracted["surname"] = parsed.get("surname", "")

                            for cand_url in [parsed.get("dlUrl", ""), parsed.get("bioImgSrc", "")]:
                                if not cand_url:
                                    continue
                                if cand_url.startswith("data:image"):
                                    extracted["scan_bytes"] = base64.b64decode(cand_url.split(",", 1)[1])
                                    break
                                img_resp = context.request.get(cand_url, timeout=20000)
                                if img_resp.ok and len(img_resp.body()) > 1000:
                                    extracted["scan_bytes"] = img_resp.body()
                                    break
                    except Exception:
                        pass

            return extracted

    def _process_single_index(self, context, hms_page, idx: int, fetch_scan: bool = True):
        rec = self.records[idx]
        cnic = rec["cnic"]
        data = self._fetch_hms_record_and_scan(context, hms_page, cnic, fetch_scan=fetch_scan)
        if not data:
            rec["hms_fetched"] = True
            rec["tag"] = "NOT_FOUND"
            rec["status"] = "ERROR: CNIC NOT FOUND ON HMS"
            return

        hms_pp = clean_passport(data["passportNo"])
        hms_given = data["givenName"].strip().upper()
        hms_surname = data["surname"].strip().upper()
        hms_combined = normalize_name(data.get("fullName") or f"{hms_given} {hms_surname}")
        mofa_no = re.sub(r"\D", "", data["currentMasar"])

        rec["hms_pp"] = hms_pp
        rec["hms_given"] = hms_given
        rec["hms_surname"] = hms_surname
        rec["hms_combined"] = hms_combined
        rec["hms_mofa"] = mofa_no
        if data.get("scan_bytes"):
            rec["scan_bytes"] = data["scan_bytes"]
            if not rec.get("mrz_parsed"):
                self._run_mrz_for_index(idx, notify_if_current=False)
        rec["hms_fetched"] = True

        self._evaluate_record_against_masar(rec)

    def _handle_live_masar_api_fetch_if_requested(self, masar_page):
        if not self.live_fetch_requested.is_set():
            return
        self.live_fetch_requested.clear()
        try:
            with self.browser_lock:
                parsed, saved_csv = fetch_masar_live_via_console_api(masar_page, status_cb=self._set_status)
            self.root.after(0, lambda: self._apply_indexed_masar_data(parsed, f"Live API ({os.path.basename(saved_csv)})", file_path=saved_csv))
            need_hms = sum(1 for r in self.records if r["tag"] != "MATCH")
            self.root.after(
                0,
                lambda f=saved_csv, cnt=len(parsed), m_cnt=self.counts["matched"], h_cnt=need_hms: messagebox.showinfo(
                    "Live Masar Fetch & CSV Pre-Check Complete",
                    f"Fetched & indexed {cnt:,} Masar records!\n\n"
                    f"CSV Pre-Check Results:\n"
                    f"• Instant CSV Matches (skipping HMS): {m_cnt:,}\n"
                    f"• Mismatches / Missing (pre-fetching in background): {h_cnt:,}\n\n"
                    f"Saved to:\n{f}"
                )
            )
        except Exception as err:
            err_msg = str(err)
            self._set_status(f"Live Masar API Error: {err_msg}")
            self.root.after(0, lambda m=err_msg: messagebox.showerror("Live Masar API Error", m))
        finally:
            self.root.after(0, lambda: self.fetch_live_btn.config(state="normal"))

    def _start_admin_live_audit(self):
        if not self.records:
            messagebox.showwarning("No Data", "Load the operator's CSV/Excel report first.")
            return
        if not self.chrome_connected.is_set():
            messagebox.showwarning("Connect Chrome", "Click '▶ Connect Chrome' first (logged into HMS & Masar).")
            return

        for rec in self.records:
            if not rec.get("audit_checked"):
                rec["prev_hms_name"] = rec["hms_combined"] if rec["hms_combined"] not in ("", "-") else (rec.get("csv_full_name") or "-")
                rec["prev_hms_pp"] = rec["hms_pp"] if rec["hms_pp"] not in ("", "-") else (rec.get("csv_pp") or "-")
                rec["prev_tag"] = rec["tag"]

        self.admin_audit_queue = list(range(len(self.records)))
        self.admin_audit_active = True
        self.audit_btn.config(text="⏹ Stop Audit", bg="#dc2626", command=self._stop_admin_live_audit)
        self._set_status(f"Admin Live HMS Audit started for {len(self.admin_audit_queue):,} records...")

    def _stop_admin_live_audit(self):
        self.admin_audit_active = False
        self.admin_audit_queue.clear()
        if hasattr(self, "audit_btn"):
            self.audit_btn.config(text="🔍 Live HMS Audit", bg="#7c3aed", command=self._start_admin_live_audit)
        self._set_status("Admin Live HMS Audit stopped.")

    def _export_audit_report(self):
        if not self.records:
            return
        stamp = datetime.now().strftime("%Y%m%d_%H%M%S")
        out_path = os.path.join(os.getcwd(), f"Audit_Report_{stamp}.xlsx")

        wb = Workbook(write_only=True)
        ws = wb.create_sheet(title="Admin Live HMS Audit")
        headers = [
            "#", "CNIC", "Previous Name (Old)", "Live HMS Name",
            "Previous PP (Old)", "Live HMS PP", "Masar Live Name",
            "Masar PP", "Audit Result / Status", "Comment"
        ]
        ws.append(headers)
        for r in self.records:
            ws.append([
                r["idx"], r["cnic"], r.get("prev_hms_name", "-"), r["hms_combined"],
                r.get("prev_hms_pp", "-"), r["hms_pp"], r["masar_name"],
                r["masar_pp"], r["status"], r["comment"]
            ])
        wb.save(out_path)
        self._set_status(f"✔ Audit Report saved: {out_path}")
        self.root.after(0, lambda p=out_path: messagebox.showinfo("Audit Report Saved", f"Admin Live HMS Audit complete!\n\nSaved to:\n{p}"))

    def _process_admin_audit_step(self, context) -> bool:
        if not self.admin_audit_active or not self.admin_audit_queue:
            if self.admin_audit_active:
                self._stop_admin_live_audit()
                self._export_audit_report()
            return False

        idx = self.admin_audit_queue.pop(0)
        rec = self.records[idx]
        self._set_status(f"Auditing #{rec['idx']} ({rec['cnic']}) — {len(self.admin_audit_queue):,} remaining...")

        try:
            self._process_single_index(context, self._silent_hms_page, idx, fetch_scan=False)
            rec["audit_checked"] = True

            prev_name = normalize_name(rec.get("prev_hms_name", ""))
            prev_pp = clean_passport(rec.get("prev_hms_pp", ""))
            live_name = normalize_name(rec.get("hms_combined", ""))
            live_pp = clean_passport(rec.get("hms_pp", ""))

            changed_on_hms = (live_name != prev_name) or (live_pp != prev_pp)

            if rec["tag"] == "MATCH" and changed_on_hms:
                rec["tag"] = "FIXED_ON_HMS"
                rec["status"] = "UPDATED ON HMS (✔ OPERATOR FIXED)"
            elif rec["tag"] == "MISMATCH" and changed_on_hms:
                rec["tag"] = "STILL_MISMATCH"
                rec["status"] = "CHANGED ON HMS (✖ STILL MISMATCH)"
            elif rec["tag"] == "MISMATCH" and not changed_on_hms:
                rec["status"] = "ERROR: NOT UPDATED ON HMS"
        except Exception as e:
            rec["status"] = f"AUDIT ERR: {str(e).splitlines()[0][:55]}"

        self._recalc_counts()
        self._update_single_tree_row(idx)
        return True

    def _worker(self):
        try:
            with sync_playwright() as p:
                try:
                    browser = p.chromium.connect_over_cdp("http://127.0.0.1:9222", timeout=4000)
                    context = browser.contexts[0]
                except Exception:
                    self._set_status("Chrome CDP (port 9222) not detected! Launch Chrome with --remote-debugging-port=9222 first.")
                    self.root.after(0, lambda: (
                        self.open_btn.config(state="normal"),
                        messagebox.showerror(
                            "Chrome CDP Not Connected",
                            "Could not attach to Chrome on port 9222.\n\n"
                            "1. Close all Chrome windows.\n"
                            "2. Start Chrome with:\n"
                            '"C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe" --remote-debugging-port=9222 --user-data-dir="C:\\ChromeCDPProfile"\n'
                            "3. Open masar.nusuk.sa & hajj.mora.gov.pk in Chrome and log in FIRST, then click Connect Chrome."
                        )
                    ))
                    return

                masar_page = next((pg for pg in context.pages if not pg.is_closed() and "masar.nusuk.sa" in pg.url), None)
                if masar_page is not None:
                    masar_page.set_default_timeout(60000)

                self.chrome_connected.set()
                self._set_status("Connected to Chrome! Pre-fetching upcoming mismatch records silently in the background...")
                self.root.after(0, lambda: self.fetch_live_btn.config(state="normal"))

                while not self.stop_event.is_set():
                    found_m = next((pg for pg in context.pages if not pg.is_closed() and "masar.nusuk.sa" in pg.url), None)
                    if found_m and found_m is not masar_page:
                        masar_page = found_m
                        masar_page.set_default_timeout(60000)

                    if masar_page is not None:
                        self._handle_live_masar_api_fetch_if_requested(masar_page)
                    elif self.live_fetch_requested.is_set():
                        self.live_fetch_requested.clear()
                        self._set_status("Open https://masar.nusuk.sa in Chrome and log in first, then click '🌐 Fetch Live Masar (API)'.")
                        self.root.after(0, lambda: self.fetch_live_btn.config(state="normal"))

                    self._handle_open_and_paste_hms_if_requested(context, self._silent_hms_page)
                    self._check_and_sync_saved_hms_edit(context, self._silent_hms_page)

                    if self.admin_audit_active and self._process_admin_audit_step(context):
                        time.sleep(0.15)
                        continue

                    if self.priority_inspect_idx is not None:
                        p_idx = self.priority_inspect_idx
                        self.priority_inspect_idx = None
                        p_rec = self.records[p_idx]
                        self._set_status(f"Loading clicked Record #{p_rec['idx']} ({p_rec['cnic']}) from HMS...")
                        try:
                            self._process_single_index(context, self._silent_hms_page, p_idx, fetch_scan=True)
                            self._set_status(f"Ready: Record #{p_rec['idx']} ({p_rec['cnic']}) — pre-fetching next mismatch in background...")
                        except Exception as e:
                            p_rec["tag"] = "MISMATCH"
                            p_rec["status"] = f"ERROR: {str(e).splitlines()[0][:65]}"
                            self._set_status(f"HMS Error on #{p_rec['idx']}: {str(e).splitlines()[0][:65]}")
                        self._recalc_counts()
                        self._update_single_tree_row(p_idx)
                        continue

                    if self.bg_prefetch_enabled.get() and self.records:
                        next_bg_idx = self._find_next_unfetched_mismatch_idx()
                        if next_bg_idx is not None:
                            bg_rec = self.records[next_bg_idx]
                            self._set_status(
                                f"BG Pre-Fetching upcoming Record #{bg_rec['idx']} ({bg_rec['cnic']}) while you work..."
                            )
                            try:
                                self._process_single_index(context, self._silent_hms_page, next_bg_idx, fetch_scan=True)
                                self._set_status(
                                    f"✔ Pre-cached Record #{bg_rec['idx']} ({bg_rec['cnic']}) in background."
                                )
                            except Exception as e:
                                err_txt = str(e).splitlines()[0][:65]
                                if "Login screen" in err_txt:
                                    self._set_status("HMS is on Login screen — log in to hajj.mora.gov.pk in Chrome to resume BG pre-fetch.")
                                    time.sleep(2.0)
                                    continue
                                bg_rec["hms_fetched"] = True
                                bg_rec["tag"] = "MISMATCH"
                                bg_rec["status"] = f"ERROR: {err_txt}"
                            self._recalc_counts()
                            self._update_single_tree_row(next_bg_idx)
                            time.sleep(0.25)
                            continue

                    time.sleep(0.15)

        except Exception as err:
            err_msg = str(err)
            self._set_status(f"Notice: {err_msg}")

    def _schedule_periodic_update_check(self, interval_ms: int = 300000):
        # Checks GitHub silently every 5 minutes for updates, license status, and office hours
        self.root.after(interval_ms, self._run_periodic_update_tick)

    def _run_periodic_update_tick(self):
        if not self.stop_event.is_set():
            self._check_for_updates(manual=False)
            self._check_license_still_enabled()
            self._schedule_periodic_update_check()

    def _check_license_still_enabled(self):
        def _chk():
            try:
                if not os.path.isfile(LOCAL_LICENSE_FILE):
                    return
                with open(LOCAL_LICENSE_FILE, "r", encoding="utf-8") as f:
                    saved_key = f.read().strip().upper()
                licenses = fetch_online_licenses()
                entry = licenses.get(saved_key)
                if not entry or entry.get("enabled") is not True:
                    self.root.after(0, lambda: (
                        messagebox.showerror(
                            "Access Revoked",
                            f"Your key ({saved_key}) has been disabled by the administrator.\n\nContact Imtiaz Khan IT Cell."
                        ),
                        self.root.destroy(),
                    ))
                    return
                time_ok, time_msg = is_within_allowed_hours(entry)
                if not time_ok:
                    self.root.after(0, lambda m=time_msg: (
                        messagebox.showwarning("Not Office Timing", m),
                        self.root.destroy(),
                    ))
            except Exception:
                pass
        threading.Thread(target=_chk, daemon=True).start()

    def _parse_version_tuple(self, ver_str: str) -> tuple:
        nums = re.findall(r"\d+", ver_str or "")
        return tuple(int(n) for n in nums) if nums else (0,)

    def _check_for_updates(self, manual: bool = False):
        def _worker():
            try:
                with _open_url_safe(f"{GITHUB_RAW_URL}?t={int(time.time())}", timeout=8) as resp:
                    remote_code = resp.read().decode("utf-8")

                m = re.search(r'^APP_VERSION\s*=\s*["\']([^"\']+)["\']', remote_code, re.MULTILINE)
                remote_ver = m.group(1) if m else ""

                if remote_ver and self._parse_version_tuple(remote_ver) > self._parse_version_tuple(APP_VERSION):
                    if manual or remote_ver != self._notified_update_ver:
                        self._notified_update_ver = remote_ver
                        self.root.after(0, lambda: self._prompt_install_update(remote_ver, remote_code))
                elif manual:
                    self.root.after(
                        0,
                        lambda: messagebox.showinfo(
                            "Up to Date",
                            f"You are already running the latest version (v{APP_VERSION})."
                        )
                    )
            except Exception as err:
                if manual:
                    self.root.after(
                        0,
                        lambda e=err: messagebox.showwarning("Update Check Failed", f"Could not reach GitHub:\n{e}")
                    )

        threading.Thread(target=_worker, daemon=True).start()

    def _prompt_install_update(self, new_ver: str, remote_code: str):
        self.update_btn.config(text=f"⬆ Update to v{new_ver}", bg="#ea580c")
        yes = messagebox.askyesno(
            "New Update Available",
            f"A new version of Masar HMS Verifier is available!\n\n"
            f"• Current version: v{APP_VERSION}\n"
            f"• Latest version:  v{new_ver}\n\n"
            f"Do you want to download and apply this update now?"
        )
        if not yes:
            return

        try:
            os.makedirs(os.path.dirname(LOCAL_SCRIPT_PATH), exist_ok=True)
            with open(LOCAL_SCRIPT_PATH, "w", encoding="utf-8") as f:
                f.write(remote_code)

            messagebox.showinfo(
                "Update Installed",
                f"Updated to v{new_ver} successfully!\n\nPlease close and reopen the app to use the new version."
            )
            self.root.destroy()
        except Exception as err:
            messagebox.showerror("Update Error", f"Failed to save update:\n{err}")

    def _export_report(self, silent=False):
        if not self.records:
            return
        xlsx_out = os.path.join(os.getcwd(), OUT_XLSX)
        csv_out = os.path.join(os.getcwd(), OUT_CSV)

        wb = Workbook(write_only=True)
        ws = wb.create_sheet(title="Live Masar vs HMS")
        headers = [
            "#", "CNIC", "Masar Live Name", "HMS Given Name", "HMS Surname",
            "HMS Combined Name", "Masar Passport", "HMS Passport", "HMS MOFA",
            "Visa Status", "Status", "Comment"
        ]
        ws.append(headers)
        for r in self.records:
            ws.append([
                r["idx"], r["cnic"], r["masar_name"], r["hms_given"], r["hms_surname"],
                r["hms_combined"], r["masar_pp"], r["hms_pp"], r["hms_mofa"],
                r.get("masar_visa_status", "-"), r["status"], r["comment"]
            ])
        wb.save(xlsx_out)

        with open(csv_out, mode="w", encoding="utf-8-sig", newline="") as f:
            writer = csv.writer(f)
            writer.writerow(headers)
            for r in self.records:
                writer.writerow([
                    r["idx"], r["cnic"], r["masar_name"], r["hms_given"], r["hms_surname"],
                    r["hms_combined"], r["masar_pp"], r["hms_pp"], r["hms_mofa"],
                    r.get("masar_visa_status", "-"), r["status"], r["comment"]
                ])

        if not silent:
            messagebox.showinfo("Exported", f"Verification report saved to:\n{xlsx_out}\n{csv_out}")


# === LIVE MASAR PASSPORT FILTER (v1.0.10) ===
API = "list-normal-labour-applicants"


def masar_lookup(page, passport):
    """Type the passport into the Masar table filter and return matching rows."""
    if "/login" in page.url:
        raise RuntimeError("Masar is on the login page - log in and open Pilgrims List")

    header = page.locator("th", has_text=re.compile("passport number", re.I)).first
    header.wait_for(state="visible", timeout=10000)
    header.locator("[class*='filter']:visible, button:visible").last.click()

    box = page.locator(
        ".p-column-filter-overlay input:visible, .p-overlaypanel input:visible, "
        ".p-popover input:visible"
    ).first
    box.fill(passport)

    def is_our_request(resp):
        req = resp.request
        return API in resp.url and req.method == "POST" and passport in (req.post_data or "")

    with page.expect_response(is_our_request, timeout=30000) as info:
        page.get_by_role("button", name="Apply").click()

    resp = info.value
    if not resp.ok:
        raise RuntimeError(f"Masar returned HTTP {resp.status}")
    body = resp.json()
    body = body.get("response") or body
    if body.get("traceError"):
        raise RuntimeError(f"Masar refused the request ({body['traceError']})")
    data = body.get("data")
    rows = data.get("content") if isinstance(data, dict) else data
    if not isinstance(rows, list):
        raise RuntimeError("Unexpected Masar response")

    found = index_flat_records_by_passport([_normalize_masar_dto_row(r) for r in rows])
    return {passport: found[passport]} if passport in found else {}


_original_process = LiveMasarHmsVerifierApp._process_single_index


def process_with_masar(self, context, hms_page, idx, fetch_scan=True):
    _original_process(self, context, hms_page, idx, fetch_scan=fetch_scan)  # live HMS
    rec = self.records[idx]
    if rec["tag"] == "NOT_FOUND":
        return

    passport = clean_passport(rec["hms_pp"]) or clean_passport(rec["csv_pp"])
    try:
        if not passport:
            raise RuntimeError("No passport number on HMS or CSV")
        page = next((p for p in context.pages
                     if not p.is_closed() and "masar.nusuk.sa" in p.url), None)
        if page is None:
            raise RuntimeError("Masar tab is not open")
        with self.browser_lock:
            found = masar_lookup(page, passport)
            page.wait_for_timeout(1500)  # pace requests
    except Exception as err:
        # A failed lookup is not a mismatch
        # keep the red/green result from the bulk Masar data, only add a note
        reason = f"LIVE CHECK FAILED: {str(err).splitlines()[0][:60]}"
        rec["status"] = reason if rec["tag"] == "PENDING" else f"{rec['status']} ({reason})"
        return

    self.by_passport.pop(passport, None)
    self.by_passport.update(found)
    self.by_passport.setdefault("_live", {})  # lets "not found" be evaluated
    self._evaluate_record_against_masar(rec)


def next_unchecked(self):
    total = len(self.records)
    for offset in range(1, total + 1):
        i = (self.current_index + offset) % total
        rec = self.records[i]
        if rec["tag"] in ("PENDING", "MISMATCH", "NOT_FOUND") and not rec.get("hms_fetched"):
            return i
    return None


_original_match = names_match


def strict_names_match(masar_name, given, surname):
    """A single part (only given or only surname) is no longer a full match."""
    m, g, s = (normalize_name(x) for x in (masar_name, given, surname))
    # reject only if the other part adds a word Masar does not have (repeats are fine)
    for part, other in ((g, s), (s, g)):
        if m == part and not set(other.split()) <= set(m.split()):
            return False
    return _original_match(masar_name, given, surname)


LiveMasarHmsVerifierApp._process_single_index = process_with_masar
LiveMasarHmsVerifierApp._find_next_unfetched_mismatch_idx = next_unchecked
names_match = strict_names_match


# === PICTURE VERIFICATION MODULE (manual visual check, photos kept in memory only) ===
PIC_RESULTS_CSV = os.path.join(APP_DATA_DIR, "picture_verification.csv")

PIC_HMS_JS = r"""(html) => {
  const doc = new DOMParser().parseFromString(html, 'text/html');
  const all = [...doc.querySelectorAll('body *')];
  const clean = e => (e.textContent || '').replace(/\s+/g, ' ').trim();
  const fields = {};
  for (const label of ['Passport No.', 'Surname', 'Given Name', 'Date of Birth (DOB)',
                       'Gender', 'Date of Expiry', 'Current Masar:']) {
    const el = all.find(e => clean(e) === label);
    if (!el) continue;
    fields[label] = el.nextElementSibling ? clean(el.nextElementSibling)
                  : clean(el.parentElement).replace(label, '').trim();
  }
  const link = [...doc.querySelectorAll('a')].find(a => /Download Passport Photo/i.test(a.textContent));
  const cards = [...doc.querySelectorAll('div')]
    .filter(d => /PASSPORT-SIZE PHOTO/i.test(d.textContent) && d.querySelectorAll('img').length === 1)
    .sort((a, b) => a.textContent.length - b.textContent.length);
  return { fields, photo: [link && link.getAttribute('href'),
                           cards[0] && cards[0].querySelector('img').getAttribute('src')] };
}"""

PIC_IMG_JS = """async (el) => {
  try {
    const blob = await (await fetch(el.currentSrc || el.src)).blob();
    return await new Promise(done => { const r = new FileReader(); r.onload = () => done(r.result); r.readAsDataURL(blob); });
  } catch (e) { return null; }
}"""


def pic_fetch_hms(self, context, cnic):
    data = self._fetch_hms_record_and_scan(context, self._silent_hms_page, cnic, fetch_scan=True)
    if not data:
        raise RuntimeError("CNIC not found on HMS")
    out = {"passport": clean_passport(data.get("passportNo", "")), "scan": data.get("scan_bytes"),
           "photo": None, "fields": {"Name": data.get("fullName", ""), "Passport No.": data.get("passportNo", "")}}
    page = self._silent_hms_page
    link = page.locator("table tbody tr", has_text=cnic).first.locator("a[href*='applicant']").first
    if link.count():
        url = page.evaluate("(h) => new URL(h, location.href).href", link.get_attribute("href"))
        parsed = page.evaluate(PIC_HMS_JS, context.request.get(url, timeout=20000).text())
        out["fields"].update(parsed["fields"])
        out["fields"]["Name"] = (out["fields"]["Name"] or
                                 f'{out["fields"].get("Given Name", "")} {out["fields"].get("Surname", "")}'.strip().upper())
        for src in filter(None, parsed["photo"]):
            if src.startswith("data:image"):
                out["photo"] = base64.b64decode(src.split(",", 1)[1])
                break
            full = page.evaluate("([s, b]) => new URL(s, b).href", [src, url])
            resp = context.request.get(full, timeout=20000)
            if resp.ok and resp.headers.get("content-type", "").startswith("image"):
                out["photo"] = resp.body()
                break
    return out


def pic_image_bytes(img):
    src = img.get_attribute("src") or ""
    if src.startswith("data:image"):
        return base64.b64decode(src.split(",", 1)[1])
    uri = img.evaluate(PIC_IMG_JS)
    if uri and uri.startswith("data:image"):
        return base64.b64decode(uri.split(",", 1)[1])
    return img.screenshot()


def pic_wait_photo(img, timeout=20):
    """Masar shows a placeholder icon first; wait for the real JPEG."""
    deadline = time.time() + timeout
    while time.time() < deadline:
        if (img.get_attribute("src") or "").startswith(("data:image/jpeg", "data:image/jpg")):
            return pic_image_bytes(img)
        time.sleep(0.3)
    raise RuntimeError("only the placeholder icon loaded - no applicant photo")


MASAR_LIST_PATH = ""  # remembered when a record is opened for editing


def masar_away(page):
    path = page.url.split("?")[0]
    return "/details" in path or bool(MASAR_LIST_PATH) and path != MASAR_LIST_PATH


def pic_back_to_list(page):
    for _ in range(3):
        if not masar_away(page):
            return
        page.go_back(wait_until="domcontentloaded")
        page.wait_for_timeout(800)
    page.locator("th").first.wait_for(timeout=20000)


def pic_fetch_masar(context, passport):
    page = next((p for p in context.pages if not p.is_closed() and "masar.nusuk.sa" in p.url), None)
    if page is None:
        raise RuntimeError("Masar tab is not open")
    step, detail = "going back to Pilgrims List", page
    before = list(context.pages)
    try:
        pic_back_to_list(page)
        step = "filtering by passport number"
        found = masar_lookup(page, passport)
        if passport not in found:
            raise RuntimeError(f"Passport {passport} not found on Masar")
        info = found[passport]
        text = [f"Name: {info['name']}", f"Passport No.: {passport}", f"MOFA No.: {info['mofa']}",
                f"Visa Status: {info['visa_status']}", ""]
        out = {"photo": None, "scan": None}
        try:
            step = "clicking View"
            row = page.locator("table tbody tr", has_text=passport).first
            row.wait_for(timeout=10000)
            eye = row.locator("i.pi-eye")
            if not eye.count():  # actions column can sit outside the row
                eye = page.locator("i.pi-eye:visible")
            eye.first.wait_for(state="visible", timeout=10000)

            detail = None
            for attempt in range(2):
                step = "clicking the View eye icon"
                eye.first.click(timeout=8000)
                step = "waiting for the details page to open"
                deadline = time.time() + 15
                while detail is None and time.time() < deadline:
                    detail = next((p for p in context.pages
                                   if not p.is_closed() and "/details" in p.url), None)
                    if detail is None:
                        page.wait_for_timeout(300)
                if detail is not None:
                    break
            if detail is None:
                detail = page
                raise RuntimeError(f"still on {page.url.split('?')[0]}")

            step = "reading the details page"
            try:
                detail.locator(":text('Personal Information'):visible").first.wait_for(timeout=20000)
                body = detail.locator("body").inner_text()
                body = body[max(0, body.find("Personal Information")):]
                body = body.split("Contact information")[0]
                text += [x.strip() for x in body.splitlines() if x.strip()][:40]
            except Exception:
                text.append("(Personal Information section not read)")

            step = "waiting for the applicant photo"
            avatar = detail.locator("img[alt='Applicant photo']").first
            avatar.wait_for(state="visible", timeout=20000)
            out["photo"] = pic_wait_photo(avatar)

            step = "opening the large picture"
            avatar.click(force=True)  # force: the eye overlay may cover the image
            title = detail.get_by_text("Pilgrim Image", exact=True)
            title.wait_for(timeout=8000)
            large = title.locator("xpath=ancestor::*[.//img][1]").locator("img").first
            out["photo"] = pic_wait_photo(large, timeout=8)
        except Exception as err:
            text.insert(0, f"PROBLEM while {step}: {str(err).splitlines()[0][:150]}")
        out["text"] = "\n".join(text)
        return out
    except Exception as err:
        raise RuntimeError(f"while {step}: {str(err).splitlines()[0][:150]}")
    finally:
        if detail is not page:
            detail.close()
        else:
            try:
                pic_back_to_list(page)
            except Exception:
                pass


class PictureVerificationWindow:
    PANELS = [("hms_photo", "HMS Photo"), ("masar_photo", "Masar Photo"),
              ("hms_scan", "HMS Passport"), ("masar_scan", "Masar Passport")]

    def __init__(self, owner):
        self.owner, self.records, self.cache, self.idx, self.images = owner, [], {}, 0, {}
        self.win = tk.Toplevel(owner.root)
        self.win.title("Picture Verification")
        owner.pictures_open = getattr(owner, "pictures_open", 0) + 1
        self.win.bind("<Destroy>", self.closed)
        owner._set_status("Background jobs paused while Picture Verification is open.")
        self.win.geometry("1200x760")
        top = tk.Frame(self.win)
        top.pack(fill="x", padx=8, pady=6)
        for text, cmd in [("📂 Load Batch File", self.load), ("◀ Previous", lambda: self.show(self.idx - 1)),
                          ("Next ▶", lambda: self.show(self.idx + 1)), ("⟳ Retry", self.retry)]:
            tk.Button(top, text=text, command=cmd).pack(side="left", padx=3)
        self.status = tk.Label(top, text="Load a batch file to start")
        self.status.pack(side="left", padx=12)

        bottom = tk.Frame(self.win)
        bottom.pack(side="bottom", fill="x", padx=8, pady=8)
        for text, color in [("SAME PERSON", "#059669"), ("DIFFERENT", "#dc2626"), ("UNCLEAR", "#b45309")]:
            tk.Button(bottom, text=text, bg=color, fg="white", padx=20, pady=6,
                      command=lambda t=text: self.decide(t)).pack(side="left", padx=4)

        body = tk.Frame(self.win)
        body.pack(fill="both", expand=True, padx=8)
        self.labels, self.texts = {}, {}
        for col, (key, title) in enumerate(self.PANELS):
            body.columnconfigure(col, weight=1, uniform="p")
            box = tk.LabelFrame(body, text=title, width=280, height=340)
            box.grid(row=0, column=col, sticky="nsew", padx=3)
            box.pack_propagate(False)
            self.labels[key] = tk.Label(box, text="-")
            self.labels[key].pack(expand=True)
            self.labels[key].bind("<Button-1>", lambda e, k=key: self.enlarge(k))
        for col, (key, title) in enumerate([("hms", "HMS Data"), ("masar", "Masar Data")]):
            box = tk.LabelFrame(body, text=title)
            box.grid(row=1, column=col * 2, columnspan=2, sticky="nsew", padx=3, pady=6)
            self.texts[key] = tk.Text(box, height=12, width=40, wrap="word")
            self.texts[key].pack(fill="both", expand=True)
        body.rowconfigure(1, weight=1)

    def closed(self, event):
        if event.widget is self.win:
            self.owner.pictures_open -= 1
            if not self.owner.pictures_open:
                self.owner._set_status("Background jobs resumed.")

    def load(self):
        path = filedialog.askopenfilename(parent=self.win, filetypes=[("CSV or Excel", "*.csv *.xlsx")])
        if not path:
            return
        records = load_cnic_records(path)
        if not records:
            messagebox.showerror("Batch File", "No CNIC records found in this file.", parent=self.win)
            return
        self.records, self.cache = records, {}
        if not self.owner.chrome_connected.is_set() and str(self.owner.open_btn["state"]) != "disabled":
            self.owner.open_btn.config(state="disabled")
            threading.Thread(target=self.owner._worker, daemon=True).start()
        self.show(0)

    def show(self, idx):
        if not 0 <= idx < len(self.records):
            return
        self.idx = idx
        rec = self.records[idx]
        self.status.config(text=f"Record {idx + 1} of {len(self.records)} | {rec['cnic']}")
        data = self.cache.get(idx)
        for key, _ in self.PANELS:
            side, kind = key.split("_")
            self.images[key] = (data or {}).get(side, {}).get(kind)
            self.draw(key, "Loading..." if data is None else "Not available")
        for side, widget in self.texts.items():
            part = (data or {}).get(side, {})
            text = part.get("error") or part.get("text") or "\n".join(
                f"{k}: {v}" for k, v in part.get("fields", {}).items())
            widget.delete("1.0", "end")
            widget.insert("1.0", text or "Loading...")
        if data is None:
            self.owner.picture_request = (self, idx, rec)

    def draw(self, key, empty):
        label, raw = self.labels[key], self.images[key]
        try:
            img = Image.open(io.BytesIO(raw)).convert("RGB")
            img.thumbnail((270, 320))
            label.photo = ImageTk.PhotoImage(img)
            label.config(image=label.photo, text="")
        except Exception:
            label.photo = None
            label.config(image="", text=empty)

    def enlarge(self, key):
        if not self.images.get(key):
            return
        top = tk.Toplevel(self.win)
        img = Image.open(io.BytesIO(self.images[key])).convert("RGB")
        scale = min(1100 / img.width, 800 / img.height)
        img = img.resize((int(img.width * scale), int(img.height * scale)))
        label = tk.Label(top)
        label.photo = ImageTk.PhotoImage(img)
        label.config(image=label.photo)
        label.pack()

    def retry(self):
        self.cache.pop(self.idx, None)
        self.show(self.idx)

    def decide(self, decision):
        data = self.cache.get(self.idx)
        if data is None:
            return
        if decision == "SAME PERSON" and not (data["hms"].get("photo") and data["masar"].get("photo")):
            messagebox.showwarning("Missing Photo", "Both photos are needed to confirm a match.", parent=self.win)
            return
        is_new = not os.path.isfile(PIC_RESULTS_CSV)
        try:
            with open(PIC_RESULTS_CSV, "a", newline="", encoding="utf-8-sig") as f:
                writer = csv.writer(f)
                if is_new:
                    writer.writerow(["Time", "CNIC", "Passport", "Decision"])
                writer.writerow([datetime.now().isoformat(timespec="seconds"), self.records[self.idx]["cnic"],
                                 data["passport"], decision])
        except PermissionError:
            messagebox.showwarning("File Open", "Close picture_verification.csv and try again.", parent=self.win)
            return
        self.show(self.idx + 1)

    def receive(self, idx, rec, data):
        if not self.win.winfo_exists() or idx >= len(self.records) or self.records[idx] is not rec:
            return
        self.cache[idx] = data
        if idx == self.idx:
            self.show(idx)


def pic_process_request(self, context):
    request = getattr(self, "picture_request", None)
    if not request:
        return
    self.picture_request = None
    window, idx, rec = request
    data = {"hms": {}, "masar": {}, "passport": rec.get("csv_pp", "")}
    try:
        data["hms"] = pic_fetch_hms(self, context, rec["cnic"])
        data["passport"] = data["hms"]["passport"] or data["passport"]
    except Exception as err:
        data["hms"] = {"error": f"HMS error: {str(err).splitlines()[0][:150]}"}
    try:
        data["masar"] = pic_fetch_masar(context, data["passport"])
    except Exception as err:
        data["masar"] = {"error": f"Masar error: {str(err).splitlines()[0][:150]}"}
    self.root.after(0, lambda: window.receive(idx, rec, data))


_pic_original_sync = LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit
_pic_original_build = LiveMasarHmsVerifierApp._build_ui


def pic_sync_and_serve(self, context, hms_page):
    _pic_original_sync(self, context, hms_page)
    pic_process_request(self, context)


def pic_build_ui(self):
    _pic_original_build(self)
    tk.Button(self.open_btn.master, text="🖼 Picture Verification", command=lambda: PictureVerificationWindow(self),
              bg="#be185d", fg="white", font=("Segoe UI", 8, "bold"), relief="flat", padx=9, pady=3
              ).pack(side="left", padx=2)


LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit = pic_sync_and_serve
LiveMasarHmsVerifierApp._build_ui = pic_build_ui


# === PAUSE BACKGROUND JOBS + OPEN RECORD ON MASAR ===
def masar_open_record(context, passport):
    page = next((p for p in context.pages if not p.is_closed() and "masar.nusuk.sa" in p.url), None)
    if page is None:
        raise RuntimeError("Masar tab is not open")
    page.bring_to_front()
    pic_back_to_list(page)
    if passport not in masar_lookup(page, passport):
        raise RuntimeError(f"Passport {passport} not found on Masar")
    global MASAR_LIST_PATH
    MASAR_LIST_PATH = page.url.split("?")[0]
    row = page.locator("table tbody tr", has_text=passport).first
    row.wait_for(timeout=10000)
    dots = row.locator("i.pi-ellipsis-h, i.pi-ellipsis-v")
    if not dots.count():  # the button right after the View eye
        eye = row.locator("i.pi-eye")
        if not eye.count():
            eye = page.locator("i.pi-eye:visible")
        dots = eye.first.locator("xpath=following::button[1]")
    dots.first.click(timeout=10000)
    page.locator(":text-is('Edit'):visible").last.click(timeout=10000)
    page.wait_for_timeout(1500)


_job_original_edit = LiveMasarHmsVerifierApp._trigger_edit_on_masar
_job_original_next = LiveMasarHmsVerifierApp._find_next_unfetched_mismatch_idx
_job_original_audit = LiveMasarHmsVerifierApp._process_admin_audit_step
_job_original_serve = LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit


def job_edit_on_masar(self):
    _job_original_edit(self)  # keeps copying the passport to the clipboard
    if not self.records or not self.chrome_connected.is_set():
        return
    rec = self.records[self.current_index]
    passport = next((clean_passport(v) for v in (rec["masar_pp"], self.edit_passport_var.get(),
                                                 rec["hms_pp"], rec.get("csv_pp", ""))
                     if v not in ("", "-", "NOT IN MASAR LIVE", None)), "")
    if passport:
        self.masar_open_request = passport
        self._set_status(f"Opening {passport} on Masar...")


def job_serve(self, context, hms_page):
    passport = getattr(self, "masar_open_request", None)
    if passport:
        self.masar_open_request = None
        try:
            masar_open_record(context, passport)
            self._set_status(f"Opened {passport} on Masar. Background jobs wait until you leave that record.")
        except Exception as err:
            self._set_status(f"Could not open on Masar: {str(err).splitlines()[0][:90]}")
    # a record left open on Masar must not be navigated away by background jobs
    self.masar_busy = any(masar_away(p) for p in context.pages
                          if not p.is_closed() and "masar.nusuk.sa" in p.url)
    _job_original_serve(self, context, hms_page)


def job_paused(self):
    return getattr(self, "pictures_open", 0) > 0 or getattr(self, "masar_busy", False)


def job_next(self):
    return None if job_paused(self) else _job_original_next(self)


def job_audit(self, context):
    return False if job_paused(self) else _job_original_audit(self, context)


LiveMasarHmsVerifierApp._trigger_edit_on_masar = job_edit_on_masar
LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit = job_serve
LiveMasarHmsVerifierApp._find_next_unfetched_mismatch_idx = job_next
LiveMasarHmsVerifierApp._process_admin_audit_step = job_audit


# === KEEP THE BOTTOM STATUS LINE VISIBLE ON SMALL SCREENS ===
_footer_original_build = LiveMasarHmsVerifierApp._build_ui


def footer_build_ui(self):
    _footer_original_build(self)
    # pack the footer before the main panes so it gets its space first
    self.status_lbl.master.pack_configure(side="bottom", before=self.paned)


LiveMasarHmsVerifierApp._build_ui = footer_build_ui


# === FALLBACK: HMS passport wrong, but scan / CSV passport exists on Masar ===
_pp_original_eval = LiveMasarHmsVerifierApp._evaluate_record_against_masar
_pp_original_mrz = LiveMasarHmsVerifierApp._run_mrz_for_index


def pp_evaluate(self, rec):
    _pp_original_eval(self, rec)
    if not rec.get("hms_fetched") or "NOT IN MASAR" not in rec["status"]:
        return
    for source, value in (("SCAN", rec.get("mrz_pp")), ("CSV", rec.get("csv_pp"))):
        passport = clean_passport(value or "")
        entry = self.by_passport.get(passport) if passport else None
        if not entry:
            continue
        rec["masar_name"] = strip_trailing_group_ref(entry["name"])[0] or "-"
        rec["masar_pp"] = passport
        rec["masar_mofa"] = entry["mofa"] or "-"
        rec["masar_visa_status"] = entry.get("visa_status") or "-"
        rec["tag"] = "MISMATCH"
        rec["status"] = f"ERROR: HMS PP {rec['hms_pp'] or 'MISSING'} WRONG - MASAR HAS {passport} ({source})"
        return


def pp_mrz(self, idx, notify_if_current=False):
    _pp_original_mrz(self, idx, notify_if_current=notify_if_current)
    if not 0 <= idx < len(self.records):
        return
    rec = self.records[idx]

    def recheck(tries=30):  # the scan is read in the background
        if not rec.get("mrz_parsed"):
            if tries:
                self.root.after(1000, lambda: recheck(tries - 1))
            return
        if "NOT IN MASAR" in rec["status"] and idx < len(self.records) and self.records[idx] is rec:
            pp_evaluate(self, rec)
            self._recalc_counts()
            self._update_single_tree_row(idx)

    self.root.after(1000, recheck)


LiveMasarHmsVerifierApp._evaluate_record_against_masar = pp_evaluate
LiveMasarHmsVerifierApp._run_mrz_for_index = pp_mrz


# === RETRY MASAR SEARCH AND RECHECK "NOT IN MASAR" RECORDS ===
_lookup_once = masar_lookup


def masar_lookup(page, passport):
    """Search; on a stuck page or empty result, reload the Pilgrims List and search once more."""
    try:
        found = _lookup_once(page, passport)
        if found:
            return found
    except Exception as err:
        if "login" in str(err).lower() or "refused" in str(err).lower():
            raise  # retrying will not help
    page.reload(wait_until="domcontentloaded")  # closes stuck pop-ups and old filters
    page.locator("th", has_text=re.compile("passport number", re.I)).first.wait_for(timeout=30000)
    page.wait_for_timeout(1000)
    return _lookup_once(page, passport)


def rc_needed(rec):
    return "NOT IN MASAR" in rec["status"] or "LIVE CHECK FAILED" in rec["status"]


def rc_check(self, context, idx):
    rec = self.records[idx]
    rec["live_checked"] = True
    page = next((p for p in context.pages if not p.is_closed() and "masar.nusuk.sa" in p.url), None)
    candidates = dict.fromkeys(clean_passport(v) for v in (rec["hms_pp"], rec.get("mrz_pp"), rec.get("csv_pp"))
                               if v and v != "-")
    if page is None or not candidates:
        return
    self._set_status(f"Rechecking #{rec['idx']} on Masar...")
    try:
        pic_back_to_list(page)
        for passport in candidates:
            found = masar_lookup(page, passport)
            if found:
                self.by_passport.update(found)
                break
        self._evaluate_record_against_masar(rec)  # found + same name = error removed
        self._set_status(f"Rechecked #{rec['idx']}: {rec['status']}")
    except Exception as err:
        self._set_status(f"Recheck #{rec['idx']} failed: {str(err).splitlines()[0][:90]}")
    self._recalc_counts()
    self._update_single_tree_row(idx)


_rc_original_serve = LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit
_rc_original_queue = LiveMasarHmsVerifierApp._queue_hms_check_if_mismatch


def rc_serve(self, context, hms_page):
    _rc_original_serve(self, context, hms_page)
    if job_paused(self) or not self.records or not self.by_passport:
        return
    idx = getattr(self, "masar_recheck_idx", None)
    if idx is not None:  # the record the user just clicked
        self.masar_recheck_idx = None
    elif (self.bg_prefetch_enabled.get() and not self.admin_audit_active
          and self.priority_inspect_idx is None and time.time() - getattr(self, "rc_last", 0) > 4):
        idx = next((i for i, r in enumerate(self.records)
                    if r.get("hms_fetched") and not r.get("live_checked") and rc_needed(r)), None)
    if idx is not None and idx < len(self.records):
        rc_check(self, context, idx)
        self.rc_last = time.time()


def rc_queue(self, idx):
    _rc_original_queue(self, idx)
    if 0 <= idx < len(self.records) and self.records[idx].get("hms_fetched") and rc_needed(self.records[idx]):
        self.masar_recheck_idx = idx


LiveMasarHmsVerifierApp._check_and_sync_saved_hms_edit = rc_serve
LiveMasarHmsVerifierApp._queue_hms_check_if_mismatch = rc_queue


if __name__ == "__main__":
    multiprocessing.freeze_support()
    root = tk.Tk()
    root.withdraw()
    allowed, role = verify_or_prompt_license(root)
    if not allowed:
        root.destroy()
        raise SystemExit(0)
    root.deiconify()
    app = LiveMasarHmsVerifierApp(root, user_role=role)
    root.mainloop()
