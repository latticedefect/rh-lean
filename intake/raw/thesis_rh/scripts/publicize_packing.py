#!/usr/bin/env python3
"""Publicize the vendored SpherePacking package (per Tom, 2026-07-03).

The package uses Lean's module system: bare (non-`public`) declarations
are invisible to importers, which blocked negDE2_pos, DivDiscBound_pos,
the Wronskian scaffolding, etc. This script prefixes `public ` onto
bare declaration lines so the whole vendored theory is importable.

- Touches only declaration KEYWORD lines (theorem/lemma/def/abbrev/
  instance/structure/class/inductive/opaque, incl. noncomputable and
  inline-attribute prefixes). `private`/`public`/`protected` lines and
  imports are left alone.
- Operates on the copy the RH build uses:
  lean_rh_v428/.lake/packages/SpherePacking/SpherePacking/
- Make a tar backup BEFORE running. Revert per-file from it on build
  failures (duplicate root-namespace names are the expected failure).

Usage: python3 scripts/publicize_packing.py [--file PATH]  (no arg = all)
"""
import os
import re
import sys

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(BASE, "lean_rh_v428", ".lake", "packages",
                   "SpherePacking", "SpherePacking")

KW = r"(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|instance|structure|class|inductive|opaque)\b"
# bare decl at line start, optionally preceded by inline attributes
PAT = re.compile(r"^(?P<indent>)(?P<attr>(?:@\[[^\]]*\]\s+)*)(?P<kw>" + KW + ")",
                 re.MULTILINE)


def publicize_text(text):
    out_lines = []
    changed = 0
    for line in text.splitlines(True):
        stripped = line.lstrip()
        indent = line[:len(line) - len(stripped)]
        # only top-level (no indent) declarations; nested ones are
        # section-local anyway
        if indent == "" and not stripped.startswith(("private", "public",
                                                     "protected", "--",
                                                     "/-", "import")):
            m = PAT.match(stripped)
            if m:
                attr = m.group("attr") or ""
                rest = stripped[len(attr):]
                line = attr + "public " + rest
                changed += 1
        out_lines.append(line)
    return "".join(out_lines), changed


def main():
    targets = []
    if len(sys.argv) > 2 and sys.argv[1] == "--file":
        targets = [sys.argv[2]]
    else:
        for root, _dirs, files in os.walk(PKG):
            targets += [os.path.join(root, f) for f in files
                        if f.endswith(".lean")]
    total = 0
    nfiles = 0
    for path in sorted(targets):
        with open(path, encoding="utf-8") as f:
            text = f.read()
        new, changed = publicize_text(text)
        if changed:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            total += changed
            nfiles += 1
    print("publicized %d declarations across %d files" % (total, nfiles))


if __name__ == "__main__":
    main()
