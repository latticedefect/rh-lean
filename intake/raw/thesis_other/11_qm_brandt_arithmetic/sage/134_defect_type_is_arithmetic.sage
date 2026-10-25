# 134_defect_type_is_arithmetic.sage  (2026-09-05)
# Tom's reading: the golden primes are fenceposts, the generations are energy levels, and what differs is which corners a level has.
# Force-ring cells present at level p (theorem-grade): omega (j=0, D=-3) iff p ≡ 2 (mod 3); i (j=1728, D=-4) iff p ≡ 3 (mod 4);
# sqrt-7 (D=-7) iff (p/7) = -1 (p inert in Q(sqrt-7)).  Claim to test: in the curved phase every present force-ring cell is shed
# (leaf law), so the defect type of a level = its corner class (p mod 12, (p/7)).  Table of types for the levels and the golden
# fenceposts {23, 67, 107, 167, 191, 199, 251, 383}.  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
inv = {int(k): v for k, v in json.load(open(os.path.join(OUT, "133_mass_free_selection_chase.json"))).items()}
comp = {r["p"]: r for r in json.load(open(os.path.join(OUT, "132_shed_composition_colour_trace.json")))}
def I(x): return None if x in (None, "None") else int(x)
def Bo(x): return x if isinstance(x, bool) else (str(x) == "True")
def present(p):
    return {D for D, c in ((-3, p % 3 == 2), (-4, p % 4 == 3), (-7, kronecker(p, 7) == -1)) if c}
def ctype(p):
    return ("both" if (p % 3 == 2 and p % 4 == 3) else "ω only" if p % 3 == 2 else "i only" if p % 4 == 3 else "neither", "inert" if kronecker(p, 7) == -1 else "split")
LEVELS = {167: "vacuum", 197: "electron", 263: "muon", 349: "tau"}; FENCE = [23, 67, 107, 167, 191, 199, 251, 383]
n_curved = 0; n_ok = 0; bad = []
for p, v in sorted(inv.items()):
    if I(v["b1"]) < 4: continue
    n_curved += 1; pres = present(p); shed = set(int(x) for x in v["rings"]) & {-3, -4, -7}
    if pres == shed: n_ok += 1
    else: bad.append((p, sorted(pres), sorted(shed)))
print("curved primes: %d ; present force-ring cells == shed force rings at %d ; exceptions: %s" % (n_curved, n_ok, bad))
print("\n%5s %-9s %4s %-8s %-6s %7s %-16s %s" % ("p", "role", "H", "corners", "√-7", "p mod12", "type", "golden"))
for p in sorted(set(LEVELS) | set(FENCE)):
    t = ctype(p); v = inv.get(p, {})
    print("%5d %-9s %4s %-8s %-6s %7d %-16s %s" % (p, LEVELS.get(p, "fencepost"), v.get("H", "?"), t[0], t[1], p % 12, "(%s, %s)" % t, Bo(v.get("golden_full", False)) if v else "?"))
print("\ntype classes of the four levels:", {LEVELS[p]: ctype(p) for p in LEVELS})
print("vacuum-type fenceposts (both, inert):", [p for p in FENCE if ctype(p) == ("both", "inert")], "; muon-type (both, split):", [p for p in FENCE if ctype(p) == ("both", "split")])
# how many curved primes of each type, and the levels' rank within their type
from collections import defaultdict
bytype = defaultdict(list)
for p, v in sorted(inv.items()):
    if I(v["b1"]) >= 4: bytype[ctype(p)].append(p)
for t, ps in sorted(bytype.items()): print("  type %-16s curved primes %s" % ("(%s, %s)" % t, ps))
json.dump(dict(n_curved=n_curved, n_ok=n_ok, exceptions=bad, types={str(k): v for k, v in bytype.items()}, levels={str(p): ctype(p) for p in LEVELS}), open(os.path.join(OUT, "134_defect_type_is_arithmetic.json"), "w"), indent=1, default=str)
