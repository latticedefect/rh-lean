# Prints the repository-local import closure of the given Lean files, dependencies first (one path per line).
# Usage (repository root): /usr/bin/python3 -I intake/raw/plans_2026-12-12/von_koch/closure.py <file.lean> ...
import os
import re
import sys

seen = set()
order = []


def visit(path):
    if path in seen:
        return
    seen.add(path)
    with open(path) as fh:
        for line in fh:
            m = re.match(r"import (\S+)", line)
            if m:
                dep = m.group(1).replace(".", "/") + ".lean"
                if os.path.exists(dep):
                    visit(dep)
    order.append(path)


for arg in sys.argv[1:]:
    visit(arg)
print("\n".join(order))
