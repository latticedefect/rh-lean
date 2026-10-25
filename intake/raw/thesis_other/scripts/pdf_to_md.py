#!/usr/bin/env python3
"""Convert reference PDFs under thesis_final/Refs/ to sibling .md via pymupdf4llm.

These references are born-digital (arXiv / journal text layer), so we extract the
text layer directly — no OCR, no ML models, ~seconds per PDF. The .md is a *grep
index*; for precise math the actual PDF stays the source of truth (pymupdf carries
the text-layer math, but displayed/image equations can come through rough).

Writes `<name>.md` next to each `<name>.pdf` (top-level + e8/e8_adv/e8_geo subdirs).
Idempotent: skips when the .md is newer than its .pdf. Pass --force to redo all.

Usage:  KMP_DUPLICATE_LIB_OK=TRUE python thesis_final/scripts/pdf_to_md.py [--force]
"""
import sys, time, pathlib
import pymupdf4llm

REFS = pathlib.Path(__file__).resolve().parents[1] / "Refs"
force = "--force" in sys.argv

pdfs = sorted(REFS.rglob("*.pdf"))
print(f"{len(pdfs)} PDFs under {REFS}")
ok = skip = fail = 0
t0 = time.time()
for pdf in pdfs:
    md = pdf.with_suffix(".md")
    if md.exists() and not force and md.stat().st_mtime >= pdf.stat().st_mtime:
        skip += 1
        continue
    try:
        t = time.time()
        text = pymupdf4llm.to_markdown(str(pdf), show_progress=False)
        md.write_text(text)
        ok += 1
        print(f"  ok   {pdf.relative_to(REFS)}  ({len(text)} chars, {time.time()-t:.1f}s)")
    except Exception as e:
        fail += 1
        print(f"  FAIL {pdf.relative_to(REFS)}: {type(e).__name__}: {e}")
print(f"done: {ok} converted, {skip} skipped, {fail} failed, {time.time()-t0:.0f}s total")
