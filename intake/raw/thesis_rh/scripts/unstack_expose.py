#!/usr/bin/env python3
"""Pass 3 of the package publicize (2026-07-03): fix the stacked-attribute
parse errors produced by expose_packing.py where a standalone attribute block
(`@[...]` on its own line) already sat above the declaration. Strips the
prepended `@[expose] ` from the declaration line and folds `expose` into the
standalone block if missing. Run from the package root.
"""
import os
import re

PKG = "SpherePacking"
ATTRLINE = re.compile(r"^@\[[^\]]*\]\s*$")


def main():
    fixed = 0
    nfiles = 0
    for root, _d, files in os.walk(PKG):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            lines = open(p, encoding="utf-8").readlines()
            changed = 0
            for i, line in enumerate(lines):
                if line.startswith("@[expose] ") and i > 0 and ATTRLINE.match(lines[i - 1]):
                    lines[i] = line[len("@[expose] "):]
                    if "expose" not in lines[i - 1]:
                        lines[i - 1] = lines[i - 1].replace("@[", "@[expose, ", 1)
                    changed += 1
            if changed:
                open(p, "w", encoding="utf-8").write("".join(lines))
                fixed += changed
                nfiles += 1
    print("unstacked %d attribute collisions across %d files" % (fixed, nfiles))


if __name__ == "__main__":
    main()
