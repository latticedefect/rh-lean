#!/usr/bin/env python3
"""Verify every backtick-wrapped path reference in chapter prose points to an existing file or directory.

Catches the failure mode: "chapter says `experiments/sage/ch06_alpha/02_resolvent.sage` but the
file was renamed to `02_resolvent_series.sage`" — silent breakage without this check.

Recognized path patterns inside backticks:
  experiments/sage/...
  experiments/data/...
  experiments/python/...
  figures/...
  lean/...
  bibliography/...
  appendices/...
  scripts/...
  scratch/...
  Any NN_*/... (chapter dirs)
"""
import re
import sys
from collections import defaultdict
from pathlib import Path

# Backtick-wrapped paths that look like thesis_final/-internal references
PATH_RE = re.compile(
    r"`("
    r"(?:experiments|figures|lean|bibliography|appendices|scripts|scratch)/[^\s`]+"
    r"|(?:[0-9]{2}_[\w-]+)/[^\s`]+"
    r"|00_front_matter/[^\s`]+"
    r")`"
)


def collect_md_files():
    base = Path(".")
    files = list(base.glob("[0-9][0-9]_*/chapter.md")) + list(base.glob("appendices/*/appendix.md"))
    if Path("STUB.md").exists():
        files.append(Path("STUB.md"))
    return files


def check_script_paths():
    md_files = collect_md_files()
    if not md_files:
        print("  (no chapter.md / appendix.md / STUB.md files yet — OK)")
        return 0

    errors = []
    total_paths = 0
    seen_paths = defaultdict(list)  # path → [(file, line), ...]

    # Skip paths that are documentation templates (wildcards, placeholders, schemas)
    def is_template(path):
        return (
            "*" in path
            or "{" in path or "}" in path
            or "<" in path or ">" in path
            or "NN" in path           # chNN_, NN_ (chapter placeholder)
            or "/X_" in path          # appendices/X_ (appendix placeholder)
            or path.endswith("/X")
        )

    for f in md_files:
        try:
            for ln, line in enumerate(f.read_text().splitlines(), 1):
                for m in PATH_RE.finditer(line):
                    path = m.group(1)
                    # Strip trailing punctuation that might have been captured
                    path = path.rstrip(".,;:)")
                    if is_template(path):
                        continue  # skip documentation templates like chNN_*/01_*.sage
                    seen_paths[path].append((str(f), ln))
                    total_paths += 1
        except Exception as e:
            errors.append(f"  ✗ cannot read {f}: {e}")
            continue

    if not seen_paths:
        print(f"  (no internal path references in prose yet — OK)")
        return 0

    for path, where in sorted(seen_paths.items()):
        p = Path(path)
        if not p.exists():
            for f, ln in where:
                errors.append(f"  ✗ {f}:{ln}: `{path}` does not exist")

    if errors:
        print(f"  script-path check FAILED ({len(errors)} issue(s)):")
        for e in errors[:20]:
            print(e)
        if len(errors) > 20:
            print(f"  (+ {len(errors) - 20} more)")
        return 1

    print(f"  ✓ {total_paths} internal path reference(s) ({len(seen_paths)} unique), all resolve")
    return 0


if __name__ == "__main__":
    sys.exit(check_script_paths())
