# 118_surgery_yield_vs_kerr_cft_all_primes.sage  (2026-09-05)
# Test of the reading "Kerr/CFT charge per spin c_i/J_i = 12/(n_c S) = 4/5 is the Ricci-flow surgery yield core/H(p)":
# reads receipt 94's saved surgery at every prime 5 <= p < 400 (dim = H(p), core size, shed vertices) and tabulates
#   yield = core/dim ;  (4/5)*dim (the Kerr/CFT c at J = dim) and whether it is an integer ;  core == 4*dim/5 ? ;  core == 12 ?
# Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
d = json.load(open(os.path.join(OUT, "94_ricci_shed_all_primes.json")))
rows = []
print("%5s %4s %5s %5s %-9s %-9s %-7s %-7s %s" % ("p", "H", "core", "shed", "yield", "4H/5", "yield=4/5", "core=12", "shed vertices"))
for ps in sorted(d, key=lambda x: int(x)):
    p = int(ps); H = int(d[ps]["dim"]); core = int(d[ps]["core"]); shed = d[ps]["shed"]; n_shed = len(shed)
    y = QQ(core)/H; c = QQ(4)*H/5
    rows.append({"p": p, "H": H, "core": core, "n_shed": n_shed, "yield": str(y), "yield_num": float(y), "four_fifths_H": str(c),
                 "c_integer": bool(c in ZZ), "yield_is_4_5": bool(y == QQ(4)/5), "core_is_12": bool(core == 12), "shed": shed})
    print("%5d %4d %5d %5d %-9s %-9s %-7s %-7s %s" % (p, H, core, n_shed, y, c, y == QQ(4)/5, core == 12, shed))
hits = [r["p"] for r in rows if r["yield_is_4_5"]]
core12 = [r["p"] for r in rows if r["core_is_12"]]
cint = [r["p"] for r in rows if r["c_integer"]]
print("\nprimes with yield core/H = 4/5 exactly:", hits)
print("primes with core = 12:", core12)
print("primes where (4/5)H is an integer (H = 0 mod 5):", cint)
for lv, name in [(167, "vacuum"), (197, "electron"), (263, "muon"), (349, "tau")]:
    r = [x for x in rows if x["p"] == lv][0]
    print("  level %3d (%s): H = %d, core = %d, shed = %d, yield = %s, (4/5)H = %s" % (lv, name, r["H"], r["core"], r["n_shed"], r["yield"], r["four_fifths_H"]))
# yields as fractions: multiset
from collections import Counter
cnt = Counter(r["yield"] for r in rows)
print("yield multiset over 76 primes:", sorted(cnt.items(), key=lambda kv: -kv[1])[:12])
print("shed-count multiset:", sorted(Counter(r["n_shed"] for r in rows).items()))
json.dump({"rows": rows, "yield_4_5_primes": hits, "core_12_primes": core12, "c_integer_primes": cint}, open(os.path.join(OUT, "118_surgery_yield_vs_kerr_cft_all_primes.json"), "w"), indent=1, default=str)
