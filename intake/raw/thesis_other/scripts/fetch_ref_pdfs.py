#!/usr/bin/env python3
"""Fetch authoritative PDFs for MD-only references in thesis_final/Refs/notes/.

Each paste-note typically begins with the paper's arXiv header (e.g. 'arXiv:1201.6541'
or 'arXiv:hep-th/9807087'). We read only the first ~30 lines (the header) and take the
first arXiv id there as the note's *own* paper — citations live deeper in the body, so a
header id is reliable. We skip ids we already have a PDF for, then fetch the rest from
arxiv.org (direct; no browser needed) into Refs/fetched/<id>.pdf, with a polite 3s gap.

Usage:  python thesis_final/scripts/fetch_ref_pdfs.py [--dry-run] [--limit N]
"""
import sys, re, time, subprocess, pathlib

REFS = pathlib.Path(__file__).resolve().parents[1] / "Refs"
NOTES = REFS / "notes"
OUT = REFS / "fetched"
dry = "--dry-run" in sys.argv
limit = None
if "--limit" in sys.argv:
    limit = int(sys.argv[sys.argv.index("--limit") + 1])

ARXIV = re.compile(r"arXiv:\s*([a-z-]+/\d{7}|\d{4}\.\d{4,5})", re.I)

# concatenated existing PDF basenames, to skip ids we already hold
have = " ".join(p.name for p in REFS.rglob("*.pdf"))

todo = {}  # id -> source note (first occurrence wins)
for md in sorted(NOTES.rglob("*.md")):
    head = "\n".join(md.read_text(errors="ignore").splitlines()[:30])
    m = ARXIV.search(head)
    if not m:
        continue
    aid = m.group(1)
    base = aid.split("/")[-1].split("v")[0]  # bare number, for the skip check
    if base in have or aid in have:
        continue
    todo.setdefault(aid, md.relative_to(NOTES))

ids = list(todo.items())
if limit:
    ids = ids[:limit]
print(f"{len(ids)} arXiv PDFs to fetch (dry-run={dry})")
OUT.mkdir(exist_ok=True)
ok = fail = 0
for aid, src in ids:
    fn = OUT / (aid.replace("/", "_") + ".pdf")
    if fn.exists():
        continue
    print(f"  {aid:22s} <- {src}")
    if dry:
        continue
    subprocess.run(["curl", "-sL", "-A", "Mozilla/5.0", "-o", str(fn),
                    f"https://arxiv.org/pdf/{aid}"], capture_output=True, text=True)
    good = fn.exists() and fn.stat().st_size > 10000 and fn.read_bytes()[:4] == b"%PDF"
    if good:
        ok += 1
    else:
        fail += 1
        print(f"     FAIL ({fn.stat().st_size if fn.exists() else 0} bytes, not a PDF)")
        if fn.exists():
            fn.unlink()
    time.sleep(3)
print("dry-run complete" if dry else f"done: {ok} fetched, {fail} failed")
