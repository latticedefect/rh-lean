#!/usr/bin/env python3
"""Playwright/Chromium fallback fetcher for browser-gated / pre-arXiv PDFs.

The arXiv fetcher (fetch_ref_pdfs.py) only handles arXiv ids. Some load-bearing
references are pre-arXiv (Ogg 1975, Conway-Norton 1979) and live on Numdam / journal
sites that 403 a bare curl. We drive a real Chromium context (browser TLS + UA +
cookies) and save the PDF bytes via the browser's network stack.

Run with the interpreter that has playwright:
    /opt/homebrew/Caskroom/miniconda/base/bin/python thesis_final/scripts/fetch_browser_pdfs.py
"""
import pathlib, sys
from playwright.sync_api import sync_playwright

# Save straight into the canonical reference structure: Refs/papers/<key>.pdf
# (author-year keyed, alongside its converted .md), not the fetched/ staging area.
OUT = pathlib.Path(__file__).resolve().parents[1] / "Refs" / "papers"
OUT.mkdir(exist_ok=True)

# (output basename, [candidate URLs in priority order])
TARGETS = [
    ("ogg1975",
     ["https://www.numdam.org/item/SDPP_1974-1975__16_1_A4_0.pdf",
      "http://archive.numdam.org/article/SDPP_1974-1975__16_1_A4_0.pdf"]),
    ("conwaynorton1979",
     ["https://citeseerx.ist.psu.edu/viewdoc/download?doi=10.1.1.103.3704&rep=rep1&type=pdf",
      "https://citeseerx.ist.psu.edu/document?repid=rep1&type=pdf&doi=10.1.1.103.3704",
      "https://londmathsoc.onlinelibrary.wiley.com/doi/pdf/10.1112/blms/11.3.308",
      "https://academic.oup.com/blms/article-pdf/11/3/308/339059/11-3-308.pdf"]),
]


def looks_like_pdf(body: bytes) -> bool:
    return body[:5] == b"%PDF-"


def main():
    results = {}
    with sync_playwright() as p:
        browser = p.chromium.launch(headless=True)
        ctx = browser.new_context(
            user_agent=("Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) "
                        "AppleWebKit/537.36 (KHTML, like Gecko) "
                        "Chrome/124.0 Safari/537.36"),
            accept_downloads=True,
            ignore_https_errors=True,   # CiteSeerX et al. have broken cert chains
        )
        for name, urls in TARGETS:
            dest = OUT / f"{name}.pdf"
            if dest.exists() and looks_like_pdf(dest.read_bytes()):
                print(f"[skip] {name}: already held ({dest})")
                results[name] = "held"
                continue
            got = False
            for url in urls:
                try:
                    # APIRequestContext uses the browser's network stack (UA/cookies/TLS)
                    resp = ctx.request.get(url, timeout=60000)
                    ct = resp.headers.get("content-type", "")
                    body = resp.body()
                    print(f"  try {url}\n      -> {resp.status} {ct} ({len(body)} bytes)")
                    if resp.ok and (looks_like_pdf(body) or "pdf" in ct.lower()):
                        if looks_like_pdf(body):
                            dest.write_bytes(body)
                            print(f"  [ok] {name} <- {url}")
                            results[name] = url
                            got = True
                            break
                        else:
                            print("      (content-type says pdf but body is not %PDF- ; skipping)")
                except Exception as e:
                    print(f"  [err] {url}: {e}")
            if not got:
                results[name] = "FAILED"
                print(f"  [FAIL] {name}: no candidate URL yielded a real PDF")
        browser.close()
    print("\n=== summary ===")
    for k, v in results.items():
        print(f"  {k}: {v}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
