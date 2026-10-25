#!/usr/bin/env python3
"""Apply the reviewed author-year renames to Refs/fetched/ (PDF + its converted .md).

Reads /tmp/rename_map.tsv (old_pdf_path \t new_stem) from build_rename_map.py, applies two
sign-off fixes (frana2015->franca2015; mummery2025->mummery2025b to avoid colliding with the
bib's other Mummery-2025 paper), de-dupes any stem clash with a/b suffixes, then:
  - PDF (gitignored)  -> plain os.rename
  - .md sibling (tracked) -> git mv
Reversible (git tracks the .md renames; PDFs are local).
"""
import pathlib, subprocess

FIX = {"frana2015": "franca2015", "mummery2025": "mummery2025b"}
rows = [l.rstrip("\n").split("\t") for l in open("/tmp/rename_map.tsv") if "\t" in l]
used, plan = set(), []
for old, stem in rows:
    stem = FIX.get(stem, stem)
    base, n = stem, stem
    suf = ord("b")
    while n in used:                     # de-dupe any stem clash
        n = f"{base}{chr(suf)}"; suf += 1
    used.add(n)
    plan.append((pathlib.Path(old), n))

done = 0
for old_pdf, stem in plan:
    new_pdf = old_pdf.with_name(stem + ".pdf")
    old_md, new_md = old_pdf.with_suffix(".md"), old_pdf.with_name(stem + ".md")
    if old_pdf.exists():
        old_pdf.rename(new_pdf)          # gitignored PDF
    if old_md.exists():
        subprocess.run(["git", "mv", str(old_md), str(new_md)], check=False)
    done += 1
    print(f"  {old_pdf.name:24s} -> {stem}.pdf/.md")
print(f"\nrenamed {done} references (PDF + MD).")
