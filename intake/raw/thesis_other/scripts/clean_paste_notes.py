#!/usr/bin/env python3
"""Clean the copy-paste reference notes in Refs/notes/ by regenerating from source.

The notes/ files are raw paste-copies of papers — garbled reading order, headers/footers,
mangled math. For each note whose header carries an arXiv id (so it's a paper paste, not
one of Tom's own notes), we fetch the ar5iv HTML (generated from the paper's LaTeX source)
and run pandoc → clean MD with real `$...$` equations, then OVERWRITE the note in place
(keeping its title filename). Notes with no header arXiv id are left untouched (own notes,
or wiki/journal handled separately). Originals are recoverable from git.

Usage:  python thesis_final/scripts/clean_paste_notes.py [--dry-run]
"""
import subprocess, pathlib, time, tempfile, re, sys

NOTES = pathlib.Path(__file__).resolve().parents[1] / "Refs" / "notes"
dry = "--dry-run" in sys.argv
ARXIV = re.compile(r"arXiv:\s*([a-z-]+/\d{7}|\d{4}\.\d{4,5})", re.I)

notes = sorted(NOTES.rglob("*.md"))
print(f"{len(notes)} notes scanned")
cleaned = skip_noid = skip_noar5iv = 0
for md in notes:
    head = "\n".join(md.read_text(errors="ignore").splitlines()[:30])
    m = ARXIV.search(head)
    if not m:
        skip_noid += 1
        continue
    aid = m.group(1)
    if dry:
        print(f"  would clean {aid:22s} <- {md.relative_to(NOTES)}")
        cleaned += 1
        continue
    html = subprocess.run(["curl", "-sL", "-A", "Mozilla/5.0",
                          f"https://ar5iv.labs.arxiv.org/html/{aid}"],
                          capture_output=True, text=True).stdout
    if len(html) < 50000 or "ar5iv" not in html.lower():
        skip_noar5iv += 1
        print(f"  keep  {aid:22s} (no ar5iv — paste left as-is) <- {md.relative_to(NOTES)}")
        time.sleep(2); continue
    with tempfile.NamedTemporaryFile("w", suffix=".html", delete=False) as f:
        f.write(html); hp = f.name
    out = subprocess.run(["pandoc", "-f", "html", "-t",
                         "markdown_strict+tex_math_dollars", hp],
                         capture_output=True, text=True).stdout.replace("\\hspace{0pt}", "")
    if len(out) < 2000:
        skip_noar5iv += 1
        print(f"  keep  {aid:22s} (pandoc too small)")
        time.sleep(2); continue
    md.write_text(f"<!-- cleaned from ar5iv HTML of arXiv:{aid} (was a raw paste) -->\n\n" + out)
    cleaned += 1
    print(f"  clean {aid:22s} ({len(out)} chars) -> {md.relative_to(NOTES)}")
    time.sleep(3)
print(f"done: {cleaned} cleaned, {skip_noar5iv} kept (no ar5iv), {skip_noid} left (own notes / no arXiv id)")
