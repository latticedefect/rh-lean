#!/usr/bin/env python3
"""Pass 2 of the package publicize (2026-07-03): add @[expose] to public
definition-like declarations (NOT theorems/lemmas — proof bodies are opaque
anyway) so importers keep definitional transparency. Run AFTER
publicize_packing.py, from the package root (the dir containing SpherePacking/).

Pass 3 (unstack_expose.py) must run after this one: this pass naively
prepends `@[expose] ` and produces illegal stacked attribute lines where a
standalone attribute block already sat above the declaration.
"""
import os
import re

PKG = "SpherePacking"
DEFKW = re.compile(
    r"^(?P<attr>(?:@\[[^\]]*\]\s+)*)public "
    r"(?P<kw>(?:noncomputable\s+)?(?:def|abbrev|instance|structure|class|inductive|opaque)\b)")


def main():
    total = 0
    nfiles = 0
    for root, _d, files in os.walk(PKG):
        for fn in files:
            if not fn.endswith(".lean"):
                continue
            p = os.path.join(root, fn)
            out = []
            changed = 0
            for line in open(p, encoding="utf-8"):
                if line[:1] not in (" ", "\t"):
                    m = DEFKW.match(line)
                    if m and "expose" not in (m.group("attr") or ""):
                        line = "@[expose] " + line
                        changed += 1
                out.append(line)
            if changed:
                open(p, "w", encoding="utf-8").write("".join(out))
                total += changed
                nfiles += 1
    print("exposed %d public definitions across %d files" % (total, nfiles))


if __name__ == "__main__":
    main()
