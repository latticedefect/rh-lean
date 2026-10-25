#!/usr/bin/env python3
"""Propose author-year renames for the held arXiv PDFs in Refs/fetched/. PRINTS ONLY.

Tier 1 — the PDF's arXiv id matches a refs.bib entry that carries that id → use the bib key
         (already author-year, e.g. hartnoll2025).
Tier 2 — otherwise query the arXiv API for first-author surname + year → <surname><year>.

Writes a TSV map to /tmp/rename_map.tsv (old_path \t new_stem) for review; moves nothing.

Usage:  python thesis_final/scripts/build_rename_map.py
"""
import re, pathlib, subprocess, time

ROOT = pathlib.Path(__file__).resolve().parents[1]
BIB = (ROOT / "bibliography" / "refs.bib").read_text()
FETCHED = ROOT / "Refs" / "fetched"

# bib arXiv-id -> key
entries = {}
for m in re.finditer(r"@\w+\{([^,]+),(.*?)\n\}", BIB, re.S):
    aid = re.search(r"(\d{4}\.\d{4,5}|[a-z-]+/\d{7})", m.group(2))
    if aid:
        entries[aid.group(1)] = m.group(1).strip()

def arxiv_meta(aid):
    """first-author surname + 4-digit year, via the arXiv API (HTTPS, retries on throttle)."""
    for _ in range(4):
        xml = subprocess.run(["curl", "-sL",
            f"https://export.arxiv.org/api/query?id_list={aid}&max_results=1"],
            capture_output=True, text=True).stdout
        yr = re.search(r"<published>(\d{4})", xml)
        au = re.search(r"<author>\s*<name>(.*?)</name>", xml, re.S)
        if yr and au:
            surname = re.sub(r"[^A-Za-z]", "", au.group(1).strip().split()[-1]).lower()
            return f"{surname}{yr.group(1)}"
        time.sleep(5)  # throttled / empty — back off and retry
    return None

rows = []
for pdf in sorted(FETCHED.glob("*.pdf")):
    aid = pdf.stem.replace("_", "/")
    key = entries.get(aid)
    if key:
        rows.append((pdf, key, "bib"))
    else:
        meta = arxiv_meta(aid)
        time.sleep(3)
        rows.append((pdf, meta or f"UNKNOWN-{pdf.stem}", "arxiv-api" if meta else "FAILED"))

with open("/tmp/rename_map.tsv", "w") as f:
    print(f"{'CURRENT':26s} {'-> PROPOSED':22s} source")
    print("-" * 60)
    for pdf, stem, src in rows:
        print(f"  {pdf.name:24s} -> {stem+'.pdf':22s} [{src}]")
        f.write(f"{pdf}\t{stem}\n")
print(f"\n{len(rows)} PDFs mapped. Review /tmp/rename_map.tsv. Nothing moved.")
