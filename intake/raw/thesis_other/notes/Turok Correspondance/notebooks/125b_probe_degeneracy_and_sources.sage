# 125b_probe_degeneracy_and_sources.sage  (2026-09-05)
# Follow-up to 125.  (a) Identity: script 33's T(v) = sum_{k != eis} (3 - lambda_k) psi_k(v)^2 equals 3 - S_vv exactly (completeness;
# the Eisenstein term has weight 0) -> the probe's "matter density" is 3 minus the self-loop count.  (b) At the fixed point: kappa per
# edge with the AMBIENT distance (full B_2(167) graph, as the flow uses) vs the INTRINSIC distance of the 12-vertex core; ratio to kappa*.
# (c) The only non-degenerate source at the fixed point: the shed CM cells.  Correlate the intrinsic R(v) with the ambient distance from v
# to the shed set {0,11,12} and with the number of edges v lost in the surgery.  Data only.
import json, os
import numpy as np
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
M = BrandtModule(167); B = M.hecke_matrix(2); N = B.nrows(); wts = [float(w) for w in M.monodromy_weights()]
Bm = np.array([[float(B[i, j]) for j in range(N)] for i in range(N)])
S = np.diag([w**-0.5 for w in wts]) @ Bm @ np.diag([w**0.5 for w in wts]); S = 0.5*(S + S.T)
evals, evecs = np.linalg.eigh(S); eis = int(np.argmin(np.abs(evals - 3.0)))
T33 = sum((3.0 - evals[k]) * evecs[:, k]**2 for k in range(N) if k != eis)
print("(a) max |T33(v) - (3 - S_vv)| = %.2e ; diag(S) = %s ; T33 = %s" % (np.max(np.abs(T33 - (3 - np.diag(S)))), np.round(np.diag(S), 4).tolist(), np.round(T33, 4).tolist()))
fx = json.load(open(os.path.join(OUT, "124_exact_kappa_star_algebraic.json"))); ks = float(fx["kappa_star"])
core = sorted(set(int(x) for e in fx["weights"] for x in e.split("-"))); idx = {v: k for k, v in enumerate(core)}; n = len(core)
Wc = np.zeros((n, n))
for e, w in fx["weights"].items():
    a, b = (int(x) for x in e.split("-")); Wc[idx[a], idx[b]] = float(w); Wc[idx[b], idx[a]] = float(w)
edges = [(i, j) for i in range(n) for j in range(i+1, n) if Wc[i, j] > 0]
Gfull = Graph(N)
for i in range(N):
    for j in range(i+1, N):
        if B[i,j] > 0 or B[j,i] > 0: Gfull.add_edge(i, j)
d_amb = {(i, j): int(Gfull.distance(core[i], core[j])) for i in range(n) for j in range(n)}
Gcore = Graph([list(range(n)), edges]); d_int = {(i, j): int(Gcore.distance(i, j)) for i in range(n) for j in range(n)}
def kap(A, dmap, u, v):
    Aeq = np.zeros((2*n, n*n))
    for i in range(n):
        for j in range(n): Aeq[i, i*n+j] = 1.0; Aeq[n+j, i*n+j] = 1.0
    cost = np.array([float(dmap[(i, j)]) for i in range(n) for j in range(n)])
    r = linprog(cost, A_eq=Aeq, b_eq=np.concatenate([A[u]/A[u].sum(), A[v]/A[v].sum()]), bounds=[(0, None)]*(n*n), method='highs')
    return 1.0 - r.fun/dmap[(u, v)]
print("(b) edge        kappa(ambient d)  kappa(intrinsic d)  intrinsic/kappa*")
ka = {}; ki = {}
for (u, v) in edges:
    ka[(u, v)] = kap(Wc, d_amb, u, v); ki[(u, v)] = kap(Wc, d_int, u, v)
    print("    (%2d,%2d)     %+.6f         %+.6f          %.4f" % (core[u], core[v], ka[(u, v)], ki[(u, v)], ki[(u, v)]/ks))
print("    ambient: max |kappa - kappa*| = %.1e ; intrinsic: distinct ratios %s" % (max(abs(x - ks) for x in ka.values()), sorted(set(round(x/ks, 4) for x in ki.values()))))
pairs_changed = [(core[i], core[j], d_amb[(i, j)], d_int[(i, j)]) for i in range(n) for j in range(i+1, n) if d_amb[(i, j)] != d_int[(i, j)]]
print("    vertex pairs whose intrinsic distance exceeds the ambient one: %d of %d ; examples %s" % (len(pairs_changed), n*(n-1)//2, pairs_changed[:6]))
# (c) sources
shed = [0, 11, 12]
R_int = np.zeros(n); R_amb = np.zeros(n)
for (u, v) in edges: R_int[u] += ki[(u, v)]; R_int[v] += ki[(u, v)]; R_amb[u] += ka[(u, v)]; R_amb[v] += ka[(u, v)]
dshed = np.array([min(Gfull.distance(v, s) for s in shed) for v in core], float)
lost = np.array([sum(1 for s in shed if Gfull.has_edge(v, s)) + (1 if v in (7, 8) else 0) for v in core], float)
def pearson(x, y): return float(np.corrcoef(np.array(x, float), np.array(y, float))[0, 1])
print("(c) intrinsic R(v) vs ambient distance to the shed set: Pearson %+.4f ; vs number of edges lost in the surgery: %+.4f" % (pearson(R_int, dshed), pearson(R_int, lost)))
print("    v   deg  R_int/kappa*  d(v,shed)  lost")
for k, v in enumerate(core): print("   %2d    %d     %6.3f        %d        %d" % (v, int((Wc[k] > 0).sum()), R_int[k]/ks, int(dshed[k]), int(lost[k])))
json.dump(dict(T33_identity_maxerr=float(np.max(np.abs(T33 - (3 - np.diag(S))))), kappa_ambient={"%d-%d" % (core[u], core[v]): ka[(u, v)] for (u, v) in edges},
               kappa_intrinsic={"%d-%d" % (core[u], core[v]): ki[(u, v)] for (u, v) in edges}, R_int_over_kstar={str(v): float(R_int[idx[v]]/ks) for v in core},
               pearson_R_dshed=pearson(R_int, dshed), pearson_R_lost=pearson(R_int, lost)), open(os.path.join(OUT, "125b_probe_degeneracy_and_sources.json"), "w"), indent=1, default=float)
