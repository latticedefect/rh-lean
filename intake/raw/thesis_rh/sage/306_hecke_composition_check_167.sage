"""
306_hecke_composition_check_167.sage  (2026-09-04)

Tr(T_p T_q) = Tr(T_pq) on the Brandt module at level 167 and the couplings J_pq = Tr(T_p T_q)/((p+1)(q+1)) used by
290 (ledger 2026-09-03rr/ss), recomputed from BrandtModule(167); Ward row sums.  Numbers only.
Receipt: _out/306_hecke_composition_check_167.{json,stdout.txt}
"""
import json, os
from sage.all import BrandtModule
B = BrandtModule(167); T = {}
def Tm(n):
    if n not in T: T[n] = B.hecke_matrix(n)
    return T[n]
rows = []
for (p, q) in [(2,7),(3,5),(2,5),(3,7),(2,13),(5,7),(2,3)]:
    Tpq = Tm(p)*Tm(q); eq = bool(Tpq == Tm(p*q)); tr = int(Tpq.trace())
    rows.append({"p": int(p), "q": int(q), "trace_TpTq": tr, "trace_Tpq": int(Tm(p*q).trace()), "equal_matrices": eq, "J_pq": float(tr)/float((p+1)*(q+1))})
    print("Tr(T%dT%d) = %d  Tr(T%d) = %d  equal: %s  J = %d/%d = %.4f" % (p, q, tr, p*q, int(Tm(p*q).trace()), eq, tr, (p+1)*(q+1), float(tr)/float((p+1)*(q+1))))
rs = {int(n): sorted(set(int(sum(r)) for r in Tm(n).rows())) for n in (2, 3, 5, 7)}
print("row sums:", rs)
o = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
json.dump({"script": "306_hecke_composition_check_167", "date": "2026-09-04", "dim": int(B.dimension()), "rows": rows, "row_sums": {str(k): v for k, v in rs.items()}}, open(os.path.join(o, "306_hecke_composition_check_167.json"), "w"), indent=1)
