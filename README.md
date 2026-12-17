# HMS & Masar Live Verification Suite

**Developed By Imtiaz Khan IT Cell**

A desktop verification and batch-distribution toolkit for cross-checking Pilgrim CNIC, Passport, and Name records between **Masar (Nusuk)** and **HMS (MORA)** portals, complete with live API fetching, silent background pre-fetching, Passport MRZ OCR, and automatic GitHub updates.

---

## Included Tools

| File | Description |
| :--- | :--- |
| `data_with_pdf_comparison.py` | Main verification GUI (`LiveMasarHmsVerifierApp`, v1.0.2). Compares CNIC CSVs against live Masar API/export data, fetches HMS records & scanned passport bio pages silently in the background, reads MRZ lines, and auto-updates via GitHub. |
| `launcher.py` | Lightweight one-time launcher compiled into `Masar_HMS_Verifier.exe`. Automatically downloads and runs the latest `data_with_pdf_comparison.py` from this repository. |
| `batch_processing.py` | Operator Batch Splitter & Progress Merger (`Batch_Manager.exe`). Splits master CNIC CSVs into equal operator batches (with optional mismatch-only pre-filtering) and merges returned reports into a master Excel progress report. |

---

## Key Features (`data_with_pdf_comparison.py` v1.0.2)

- **Live Masar API Fetcher:** Connects passively to an authenticated Chrome session (`--remote-debugging-port=9222`) and exports the 10 standard Masar columns to CSV.
- **Instant CSV Pre-Check:** Matches records by passport number and normalized name (handling swapped orders, repeated tokens, and trailing group codes) before opening HMS.
- **Silent Background Pre-Fetching:** While you review one mismatch record, a dedicated background tab fetches the next upcoming mismatch record, bio-page scan, and MRZ fields.
- **Passport MRZ OCR:** Reads ICAO TD3 MRZ lines (`Surname`, `Given Name`, and `Passport No`) and automatically strips the 10th ICAO check digit on 9-character Pakistani passports.
- **Selectable Comparison Box:** Double-click, drag-highlight, `Ctrl+C`, or right-click **Copy Selected** on CNIC, Passport No, or Names directly inside the detail card.
- **One-Click HMS & Masar Updates:** Paste and save corrected details directly to HMS (`Paste & Save HMS`), auto-sync the verified record back into the source CNIC CSV, or update the local Masar CSV in place.
- **Built-in Live Auto-Updater:** Checks this repository on startup and silently every 5 minutes while open. When a higher `APP_VERSION` is committed, operators receive an update prompt and can install the latest version without rebuilding the `.exe`.

---

## Quick Start for Operators

1. **Start Chrome with Remote Debugging** (close all other Chrome windows first):
   ```powershell
   "C:\Program Files\Google\Chrome\Application\chrome.exe" --remote-debugging-port=9222 --user-data-dir="C:\ChromeCDPProfile"
