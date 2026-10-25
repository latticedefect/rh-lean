#!/usr/bin/env python3
"""Validate bibliography/refs.bib — entry types, required fields, duplicate keys."""
import re
import sys
from pathlib import Path

REQUIRED_FIELDS = {
    "article": ["author", "title", "journal", "year"],
    "book": ["author", "title", "publisher", "year"],
    "inproceedings": ["author", "title", "booktitle", "year"],
    "incollection": ["author", "title", "booktitle", "publisher", "year"],
    "phdthesis": ["author", "title", "school", "year"],
    "mastersthesis": ["author", "title", "school", "year"],
    "techreport": ["author", "title", "institution", "year"],
    "misc": ["title"],
    "unpublished": ["author", "title", "note"],
    "online": ["title"],
    "manual": ["title"],
}


def check_bib(path):
    p = Path(path)
    if not p.exists():
        print(f"  ✗ {path} does not exist")
        return 1

    text = p.read_text()
    if not text.strip():
        print(f"  (empty refs.bib — OK for now, populate during writing)")
        return 0

    entries = re.findall(r"@(\w+)\s*\{\s*([^,]+)\s*,(.*?)\n\}", text, re.DOTALL)
    errors, warnings = [], []
    keys_seen = set()

    for entry_type, key, body in entries:
        entry_type = entry_type.lower()
        key = key.strip()

        if key in keys_seen:
            errors.append(f"  ✗ duplicate key: {key}")
        keys_seen.add(key)

        if entry_type not in REQUIRED_FIELDS:
            warnings.append(f"  ⚠ {key}: unknown entry type @{entry_type}")
            continue

        fields_present = {m.group(1).lower() for m in re.finditer(r"\s(\w+)\s*=", body)}
        missing = [f for f in REQUIRED_FIELDS[entry_type] if f not in fields_present]
        if missing:
            errors.append(f"  ✗ {key} (@{entry_type}): missing required field(s) {missing}")

    if warnings:
        for w in warnings:
            print(w)

    if errors:
        print(f"  bib check FAILED ({len(errors)} issue(s)):")
        for e in errors:
            print(e)
        return 1

    print(f"  ✓ {len(entries)} entries, all valid")
    return 0


if __name__ == "__main__":
    path = sys.argv[1] if len(sys.argv) > 1 else "bibliography/refs.bib"
    sys.exit(check_bib(path))
