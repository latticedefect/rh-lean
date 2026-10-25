#!/usr/bin/env python3
"""Re-render the fetched arXiv references to clean-math MD from the ar5iv HTML.

A PDF stores equations as positioned glyphs, so pymupdf's text-layer extraction mangles
the math. ar5iv generates HTML *from the original LaTeX source*, so the math is already
LaTeX — fetching that and running pandoc gives MD with real `$...$` equations. We do this
for the arXiv PDFs in Refs/fetched/ (overwriting their pymupdf MD where ar5iv succeeds;
keeping the pymupdf MD where ar5iv has no HTML, e.g. very old papers). PDF stays the
ultimate source-of-truth either way.

Usage:  python thesis_final/scripts/arxiv_html_to_md.py
"""
import subprocess, pathlib, time, tempfile

FETCHED = pathlib.Path(__file__).resolve().parents[1] / "Refs" / "fetched"

pdfs = sorted(FETCHED.glob("*.pdf"))
print(f"{len(pdfs)} fetched arXiv PDFs to re-render from ar5iv")
ok = skip = 0
for pdf in pdfs:
    aid = pdf.stem.replace("_", "/")            # hep-th_9807087 -> hep-th/9807087
    url = f"https://ar5iv.labs.arxiv.org/html/{aid}"
    r = subprocess.run(["curl", "-sL", "-A", "Mozilla/5.0", url],
                       capture_output=True, text=True)
    html = r.stdout
    if len(html) < 50000 or "ar5iv" not in html.lower():
        skip += 1
        print(f"  skip {aid:22s} (no ar5iv HTML — keeping pymupdf MD)")
        time.sleep(2)
        continue
    with tempfile.NamedTemporaryFile("w", suffix=".html", delete=False) as f:
        f.write(html); htmlpath = f.name
    p = subprocess.run(["pandoc", "-f", "html", "-t", "markdown_strict+tex_math_dollars",
                        htmlpath], capture_output=True, text=True)
    md = p.stdout.replace("\\hspace{0pt}", "")   # strip ar5iv's cosmetic spacing noise
    if len(md) < 2000:
        skip += 1
        print(f"  skip {aid:22s} (pandoc output too small)")
        time.sleep(2)
        continue
    (FETCHED / (pdf.stem + ".md")).write_text(md)
    ok += 1
    print(f"  ok   {aid:22s} ({len(md)} chars, ar5iv→pandoc)")
    time.sleep(3)
print(f"done: {ok} re-rendered from ar5iv, {skip} kept as pymupdf MD")
