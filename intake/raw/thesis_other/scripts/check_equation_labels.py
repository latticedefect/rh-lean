#!/usr/bin/env python3
"""Verify equation labels: every \\ref{eq:X} has a matching \\label{eq:X}; flag duplicates and orphans."""
import re
import sys
from collections import defaultdict
from pathlib import Path

LABEL_RE = re.compile(r"\\label\{(eq:[\w:.-]+)\}")
REF_RE = re.compile(r"\\(?:eq)?ref\{(eq:[\w:.-]+)\}")


def collect_md_files():
    base = Path(".")
    return list(base.glob("[0-9][0-9]_*/chapter.md")) + list(base.glob("appendices/*/appendix.md"))


def check_equation_labels():
    md_files = collect_md_files()
    if not md_files:
        print("  (no chapter.md or appendix.md files yet — OK)")
        return 0

    labels = defaultdict(list)  # eq_key → [filepaths]
    refs = defaultdict(list)

    for f in md_files:
        text = f.read_text()
        for m in LABEL_RE.finditer(text):
            labels[m.group(1)].append(str(f))
        for m in REF_RE.finditer(text):
            refs[m.group(1)].append(str(f))

    errors = []

    # Orphan refs (referenced but never labeled)
    for key, where in refs.items():
        if key not in labels:
            errors.append(f"  ✗ \\ref{{{key}}} referenced in {where} — no matching \\label found")

    # Duplicate labels (same eq label defined in multiple files)
    for key, where in labels.items():
        if len(where) > 1:
            errors.append(f"  ✗ \\label{{{key}}} defined in multiple files: {where}")

    # Orphan labels (defined but never referenced) — warning only
    orphans = sorted([k for k in labels if k not in refs])
    if orphans:
        sample = orphans[:5]
        more = f" (+ {len(orphans) - 5} more)" if len(orphans) > 5 else ""
        print(f"  ⚠ {len(orphans)} orphan label(s) defined but never \\ref'd: {sample}{more}")

    if errors:
        print(f"  equation label check FAILED ({len(errors)} issue(s)):")
        for e in errors:
            print(e)
        return 1

    print(f"  ✓ {len(labels)} labels, {len(refs)} refs, all resolved")
    return 0


if __name__ == "__main__":
    sys.exit(check_equation_labels())
