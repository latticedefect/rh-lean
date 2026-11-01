# compute/sage/ricci_sign_cm.py — addendum to the ricci_sign receipt (post-run, exact): at each of the 28 strict golden
# levels, is the golden pair V = ker(B2^2 + B2 - I) exactly zero on the CM vertices (monodromy weight 2 or 3: j = 1728, 0)?
# Reason to look: the trapped golden mass of ricci_sign sits only on shed CM vertices. If B(p) acts on the classes as the
# Frobenius permutation, a vector with B(p) v = -v (epsilon = -1) vanishes at every Frobenius-fixed class, and the CM
# classes j = 0, 1728 are F_p-rational, hence fixed. Exact over QQ.
# Usage (repository root): sage -python compute/sage/ricci_sign_cm.py
import json, os
from sage.all import BrandtModule, Matrix, QQ
OUT = "compute/receipts/2026-10-31_ricci_sign"
seq = dict((int(p), int(s)) for p, s in json.load(open("intake/raw/thesis_rh/sage/_out/154_golden_sign_sequence.json"))["data"]["sequence"])
rows = {}
for p in sorted(seq):
    BM = BrandtModule(p)
    B = Matrix(QQ, BM.hecke_matrix(2))
    V = (B * B + B - 1).right_kernel()
    mw = [int(w) for w in BM.monodromy_weights()]
    cm = [v for v in range(B.nrows()) if mw[v] > 1]
    zero = {str(v): all(b[v] == 0 for b in V.basis()) for v in cm}
    rows[p] = dict(eps=seq[p], cm={str(v): mw[v] for v in cm}, golden_zero_on_cm=zero)
    print(p, seq[p], rows[p]["cm"], zero)
with open(os.path.join(OUT, "data", "cm_zero.json"), "w") as f:
    json.dump(rows, f, indent=1)
eps_m = [all(r["golden_zero_on_cm"].values()) for r in rows.values() if r["eps"] == -1 and r["cm"]]
eps_p = [all(r["golden_zero_on_cm"].values()) for r in rows.values() if r["eps"] == +1 and r["cm"]]
print(f"eps=-1 levels with CM vertices: golden zero on all CM vertices at {sum(eps_m)} of {len(eps_m)}")
print(f"eps=+1 levels with CM vertices: golden zero on all CM vertices at {sum(eps_p)} of {len(eps_p)}")
