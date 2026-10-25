#!/usr/bin/env python3
"""Verify Ch N, §N.M, Appendix X references resolve to existing chapter / appendix directories."""
import re
import sys
from pathlib import Path

# Matches: "Ch 5", "Chapter 5", "Ch. 5", "Ch 5 §5.3", "Chapter 13"
CH_RE = re.compile(r"\bCh(?:apter)?\.?\s+(\d{1,2})\b")
# Matches: "Appendix D", "Appendix D §D.2"
APP_RE = re.compile(r"\bAppendix\s+([A-J])\b")


def collect_md_files():
    base = Path(".")
    files = list(base.glob("[0-9][0-9]_*/chapter.md")) + list(base.glob("appendices/*/appendix.md"))
    if Path("STUB.md").exists():
        files.append(Path("STUB.md"))
    return files


def check_cross_refs():
    base = Path(".")

    # Existing chapter numbers (extract from dir names like "05_brandt_hamiltonian")
    chapter_dirs = set()
    for p in base.glob("[0-9][0-9]_*"):
        if p.is_dir():
            try:
                chapter_dirs.add(int(p.name.split("_")[0]))
            except ValueError:
                pass

    # Existing appendix letters
    appendix_letters = set()
    for p in base.glob("appendices/*"):
        if p.is_dir():
            letter = p.name.split("_")[0]
            if len(letter) == 1 and letter.isalpha():
                appendix_letters.add(letter.upper())

    md_files = collect_md_files()
    if not md_files:
        print("  (no chapter.md / appendix.md / STUB.md files yet — OK)")
        return 0

    errors = []
    total_refs = 0

    for f in md_files:
        try:
            text = f.read_text()
        except Exception as e:
            errors.append(f"  ✗ cannot read {f}: {e}")
            continue

        for m in CH_RE.finditer(text):
            ch_num = int(m.group(1))
            total_refs += 1
            if ch_num not in chapter_dirs:
                errors.append(f"  ✗ {f}: '{m.group(0)}' → Ch {ch_num} doesn't exist (existing: {sorted(chapter_dirs)})")

        for m in APP_RE.finditer(text):
            letter = m.group(1).upper()
            total_refs += 1
            if letter not in appendix_letters:
                errors.append(f"  ✗ {f}: '{m.group(0)}' → Appendix {letter} doesn't exist (existing: {sorted(appendix_letters)})")

    if errors:
        print(f"  cross-ref check FAILED ({len(errors)} issue(s)):")
        for e in errors[:20]:
            print(e)
        if len(errors) > 20:
            print(f"  (+ {len(errors) - 20} more)")
        return 1

    print(f"  ✓ {total_refs} chapter / appendix reference(s) all resolve")
    return 0


if __name__ == "__main__":
    sys.exit(check_cross_refs())
