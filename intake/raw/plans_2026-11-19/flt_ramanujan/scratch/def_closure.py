"""Counts the Definitions.* import closure of the statements in scratch/p2m/*.json (statement preambles only, not the
proofs), by GET on prove2.me. Prints the module count and total size; writes the list to OUT. Read-only.
Usage: python3 -I def_closure.py P2MDIR OUT"""
import json, sys, glob, re, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fetch_names import get  # noqa: E402

p2m, out = sys.argv[1], sys.argv[2]
queue = []
for f in glob.glob(os.path.join(p2m, "*.json")):
    for t in json.load(open(f)).get("exact", []):
        queue += re.findall(r"^import\s+(Definitions\.\S+)", t.get("preamble") or "", re.M)
seen, sizes, missing = set(), {}, []
while queue and len(seen) < 600:
    m = queue.pop()
    if m in seen:
        continue
    seen.add(m)
    name = m[len("Definitions.Def_"):]
    r = get("definitions", {"definition_name": name})
    defs = (r or {}).get("definitions", [])
    if not defs:
        missing.append(m)
        continue
    d = get("definitions/" + defs[0]["definition_id"]) or {}
    code = d.get("definition") or ""
    sizes[m] = len(code)
    queue += re.findall(r"^import\s+(Definitions\.\S+)", code, re.M)
json.dump({"modules": sizes, "missing": missing}, open(out, "w"), indent=1)
print("definition modules:", len(sizes), "bytes:", sum(sizes.values()), "missing:", len(missing),
      "capped:", len(seen) >= 600)
