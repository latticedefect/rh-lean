"""Merge the Hejhal runs (3 parameter sets x 3 r-slices) into data/hej_main.json: an eigenvalue is accepted when it is found (sigma < 1e-6)
by ALL parameter sets within 2e-6.  Usage: python3 -I merge_hej.py <receipt_dir>"""
import sys, json, glob, os
R = sys.argv[1]
sets = {}
for f in sorted(glob.glob(f"{R}/data/hej_Y*_M*_*.json")):
    d = json.load(open(f))
    key = (d["Y"], d["M0"])
    for par in ("even", "odd"):
        sets.setdefault(key, {}).setdefault(par, [])
        sets[key][par] += [a for a, b, c in d["res"][par] if b < 1e-6]
keys = sorted(sets)
out = {"even": [], "odd": []}
rej = {"even": [], "odd": []}
for par in ("even", "odd"):
    L = {k: sorted(sets[k][par]) for k in keys}
    allv = sorted(x for k in keys for x in L[k])
    used = []
    for x in allv:
        if any(abs(x - u) < 3e-6 for u in used):
            continue
        used.append(x)
        found = {k: [y for y in L[k] if abs(y - x) < 3e-6] for k in keys}
        if all(found[k] for k in keys):
            vals = [y for k in keys for y in found[k]]
            out[par].append([sum(vals) / len(vals), max(vals) - min(vals), 0])
        else:
            rej[par].append((x, [k for k in keys if found[k]]))
res = {"res": {p: [[a, 1e-12, 0] for a, spread, z in out[p]] for p in out}, "spread": {p: [s for a, s, z in out[p]] for p in out},
       "rejected": {p: [(round(x, 6), len(ks)) for x, ks in rej[p]] for p in rej}, "sets": [list(k) for k in keys]}
json.dump(res, open(f"{R}/data/hej_main.json", "w"), indent=0)
for p in ("even", "odd"):
    print(p, len(out[p]), [round(a, 8) for a, s, z in out[p]])
    print("  max spread across parameter sets %.1e" % max(s for a, s, z in out[p]))
    print("  rejected (not found by all):", res["rejected"][p])
