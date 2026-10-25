# 129b_cycle_rank_vs_curvature.sage  (2026-09-05)
# Candidate exact criterion for the flat/curved phase of the exact fixed point (receipts 123/128b): the cycle rank
# b1 = E - V + 1 of the simple 2-isogeny graph (and of its 2-core).  Table over all primes 5 <= p < 400 with H >= 3:
# p, H, E, b1, b1(2-core), kappa*, phase.  Then: is phase == (b1 >= 4)?  == (b1_core >= 4)?  Data only.
import json, os
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
fx = {}
for src in ("123_exact_surgery_all_primes.jsonl", "123b_exact_surgery_unconverged_long.jsonl"):
    for l in open(os.path.join(OUT, src)):
        r = json.loads(l)["row"]; fx[int(r["p"])] = r
def two_core(G):
    H = G.copy(); changed = True
    while changed:
        changed = False
        for v in list(H.vertices()):
            if H.degree(v) <= 1: H.delete_vertex(v); changed = True
    return H
rows = []
print("%5s %3s %4s %4s %6s %9s %7s" % ("p", "H", "E", "b1", "b1core", "kappa*", "phase"))
for p in prime_range(5, 400):
    if p not in fx or fx[p]["kappa_min"] is None or fx[p]["dim"] < 3: continue
    B = BrandtModule(p).hecke_matrix(2); nn = B.nrows(); G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0: G.add_edge(i, j)
    if not G.is_connected(): continue
    E = G.size(); b1 = E - nn + 1; C = two_core(G); b1c = C.size() - C.order() + (1 if C.order() > 0 else 0)
    k = 0.5*(fx[p]["kappa_min"] + fx[p]["kappa_max"]); phase = "curved" if k < -1e-2 else ("flat" if abs(k) <= 1e-2 else "positive")
    rows.append(dict(p=int(p), H=int(nn), E=int(E), b1=int(b1), b1core=int(b1c), kappa=float(k), phase=phase))
    print("%5d %3d %4d %4d %6d %9.4f %7s" % (p, nn, E, b1, b1c, k, phase))
for thr in (3, 4, 5):
    ok = sum(1 for r in rows if (r["phase"] == "curved") == (r["b1"] >= thr)); okc = sum(1 for r in rows if (r["phase"] == "curved") == (r["b1core"] >= thr))
    print("criterion 'curved iff b1 >= %d': %d / %d agree ; with b1(2-core): %d / %d" % (thr, ok, len(rows), okc, len(rows)))
print("flat primes and their b1:", [(r["p"], r["b1"]) for r in rows if r["phase"] != "curved"])
print("curved primes with b1 <= 3:", [(r["p"], r["b1"]) for r in rows if r["phase"] == "curved" and r["b1"] <= 3])
print("max b1 among flat:", max(r["b1"] for r in rows if r["phase"] != "curved"), "; min b1 among curved:", min(r["b1"] for r in rows if r["phase"] == "curved"))
json.dump(rows, open(os.path.join(OUT, "129b_cycle_rank_vs_curvature.json"), "w"), indent=1)
