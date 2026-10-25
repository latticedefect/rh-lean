#!/usr/bin/env python3
"""Reference audit: what the thesis CITES vs what's in refs.bib vs what files we hold.

Read-only. Produces:
  1. CITED — the [@key]s actually used in chapter/appendix prose (what the thesis uses).
  2. refs.bib keys (already author-year, e.g. borsten2015) + which are cited / uncited.
  3. A best-effort proposed RENAME: each fetched arXiv PDF (named by arXiv id) → <key>.pdf,
     matched to a refs.bib key whose entry carries that arXiv id. Unmatched files flagged.

Nothing is moved — this only prints the picture + the proposed mapping for review.

Usage:  python thesis_final/scripts/references_audit.py
"""
import re, pathlib, collections

ROOT = pathlib.Path(__file__).resolve().parents[1]
BIB = (ROOT / "bibliography" / "refs.bib").read_text()
REFS = ROOT / "Refs"

# 1. cited keys across chapters + appendices
cited = set()
for md in list(ROOT.glob("[0-9]*/chapter.md")) + list(ROOT.glob("appendices/*/appendix.md")):
    cited |= set(re.findall(r"\[@([a-zA-Z0-9_]+)\]", md.read_text(errors="ignore")))

# 2. bib entries: key -> (title, arxiv id if any)
entries = {}
for m in re.finditer(r"@\w+\{([^,]+),(.*?)\n\}", BIB, re.S):
    key, body = m.group(1).strip(), m.group(2)
    title = (re.search(r"title\s*=\s*\{(.+?)\}", body, re.S) or [None, "?"])[1]
    title = re.sub(r"\s+", " ", title).strip("{} ")[:60]
    aid = re.search(r"(\d{4}\.\d{4,5}|[a-z-]+/\d{7})", body)
    entries[key] = (title, aid.group(1) if aid else None)

bibkeys = set(entries)
print(f"=== CITED by the thesis: {len(cited)} keys ===")
for k in sorted(cited):
    mark = "" if k in bibkeys else "  <-- NO refs.bib ENTRY (broken cite!)"
    t = entries.get(k, ("?", None))[0]
    print(f"  {k:22s} {t}{mark}")

print(f"\n=== in refs.bib but NOT cited ({len(bibkeys - cited)}) — candidate trims / future use ===")
for k in sorted(bibkeys - cited):
    print(f"  {k:22s} {entries[k][0]}")

# 3. proposed rename of fetched arXiv PDFs -> <key>.pdf (match by arXiv id in bib)
print("\n=== PROPOSED RENAME: fetched arXiv PDFs -> author-year (refs.bib key) ===")
id2key = {aid: k for k, (t, aid) in entries.items() if aid}
fetched = sorted((REFS / "fetched").glob("*.pdf")) if (REFS / "fetched").exists() else []
matched = unmatched = 0
for pdf in fetched:
    aid = pdf.stem.replace("_", "/")
    key = id2key.get(aid)
    if key:
        matched += 1
        print(f"  {pdf.name:24s} -> {key}.pdf")
    else:
        unmatched += 1
        print(f"  {pdf.name:24s} -> (no bib key carries arXiv:{aid} — needs a refs.bib entry or manual map)")
print(f"\nfetched PDFs: {matched} match a bib key, {unmatched} unmatched (no entry yet).")
