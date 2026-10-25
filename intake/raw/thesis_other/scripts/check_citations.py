#!/usr/bin/env python3
"""Verify every [@citation-key] in chapter prose has a matching BibTeX entry in refs.bib.

Catches:
  - prose cites a key that doesn't exist in refs.bib (ERROR)
  - refs.bib has an entry that's never cited (WARNING — useful but not blocking)

Pandoc citeproc syntax recognized:
  [@key]              single citation
  [@key1; @key2]      multiple citations
  [@key, p. 5]        citation with locator
  [-@key]             suppressed-author citation
"""
import re
import sys
from collections import defaultdict
from pathlib import Path

# Match citation keys: [@foo], [-@foo], inside [@foo; @bar], etc.
CITE_RE = re.compile(r"\[-?@([\w:.-]+)(?:[,\s][^@\]]*)?(?:;\s*@([\w:.-]+)(?:[,\s][^@\]]*)?)*\]")
# Simpler fallback: any @key inside brackets
SIMPLE_CITE_RE = re.compile(r"\[(?:[^\]]*?)@([\w:.-]+)")
# Multi-citation expansion within one bracket
ALL_KEYS_IN_BRACKET = re.compile(r"@([\w:.-]+)")
# BibTeX entry keys
BIB_ENTRY_RE = re.compile(r"@\w+\s*\{\s*([^,\s]+)", re.IGNORECASE)


def collect_md_files():
    base = Path(".")
    files = list(base.glob("[0-9][0-9]_*/chapter.md")) + list(base.glob("appendices/*/appendix.md"))
    if Path("STUB.md").exists():
        files.append(Path("STUB.md"))
    return files


def load_bib_keys(bib_path):
    p = Path(bib_path)
    if not p.exists():
        return set()
    text = p.read_text()
    return {m.group(1) for m in BIB_ENTRY_RE.finditer(text)}


def find_citations_in_file(f):
    """Return list of (citation_key, line_number) tuples found in file."""
    citations = []
    try:
        for ln, line in enumerate(f.read_text().splitlines(), 1):
            # Find every [...@...] bracket
            for bracket_match in re.finditer(r"\[([^\]]*@[^\]]+)\]", line):
                bracket_content = bracket_match.group(1)
                for key_match in ALL_KEYS_IN_BRACKET.finditer(bracket_content):
                    citations.append((key_match.group(1), ln))
    except Exception:
        pass
    return citations


def check_citations():
    md_files = collect_md_files()
    if not md_files:
        print("  (no chapter.md / appendix.md / STUB.md files yet — OK)")
        return 0

    bib_keys = load_bib_keys("bibliography/refs.bib")

    # citations: key → [(file, line), ...]
    cited = defaultdict(list)
    for f in md_files:
        for key, ln in find_citations_in_file(f):
            cited[key].append((str(f), ln))

    if not cited:
        print(f"  (no [@citation] keys found in prose — OK)")
        return 0

    errors = []

    # Every cited key must exist in refs.bib
    for key, where in sorted(cited.items()):
        if key not in bib_keys:
            for f, ln in where:
                errors.append(f"  ✗ {f}:{ln}: [@{key}] not found in bibliography/refs.bib")

    # Warn on uncited entries
    uncited = sorted(bib_keys - set(cited.keys()))
    if uncited:
        sample = uncited[:5]
        more = f" (+ {len(uncited) - 5} more)" if len(uncited) > 5 else ""
        print(f"  ⚠ {len(uncited)} bib entries never cited: {sample}{more}")

    if errors:
        print(f"  citation check FAILED ({len(errors)} issue(s)):")
        for e in errors[:20]:
            print(e)
        if len(errors) > 20:
            print(f"  (+ {len(errors) - 20} more)")
        return 1

    print(f"  ✓ {len(cited)} unique key(s) cited, all resolve to refs.bib")
    return 0


if __name__ == "__main__":
    sys.exit(check_citations())
