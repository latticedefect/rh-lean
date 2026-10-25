# 135b_signed_vs_absolute_gap.sage  (2026-09-05)
# Both gap conventions at the original B_2(167), the surgery core (unweighted), and the exact fixed point (receipt 124 weights), all as
# random walks scaled to Perron 3:  absolute gap = 3 - max|lambda| (Deligne convention);  upper gap = 3 - lambda_2 (second largest signed).
# Also: the most negative eigenvalue, odd cycles in the core (bipartite?), girth, and the Krein-style split (#positive, #negative eigenvalues).
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
B = BrandtModule(167).hecke_matrix(2); N = B.nrows(); Bm = np.array([[float(B[i,j]) for j in range(N)] for i in range(N)])
fx = json.load(open(os.path.join(OUT, "124_exact_kappa_star_algebraic.json")))
core = sorted(set(int(x) for e in fx["weights"] for x in e.split("-"))); idx = {v: k for k, v in enumerate(core)}; n = len(core)
W = np.zeros((n, n))
for e, w in fx["weights"].items():
    a, b = (int(x) for x in e.split("-")); W[idx[a], idx[b]] = float(w); W[idx[b], idx[a]] = float(w)
A = (W > 0).astype(float)
def spec(M):
    d = M.sum(axis=1); S = np.diag(d**-0.5) @ M @ np.diag(d**-0.5); ev = np.sort(np.linalg.eigvalsh(S))[::-1]*3.0
    return ev
for name, M in (("original B_2(167) (symmetrised random walk)", Bm), ("surgery core, unweighted", A), ("exact fixed point core", W)):
    ev = spec(M); rest = ev[1:]
    print("%-44s Perron %.3f | lambda_2 %+.4f -> upper gap %.4f | lambda_min %+.4f | max|rest| %.4f -> absolute gap %.4f | #pos %d #neg %d" %
          (name, ev[0], rest[0], 3 - rest[0], ev[-1], np.max(np.abs(rest)), 3 - np.max(np.abs(rest)), int((ev > 1e-9).sum()), int((ev < -1e-9).sum())))
G = Graph([list(range(n)), [(i, j) for i in range(n) for j in range(i+1, n) if A[i, j] > 0]])
print("core: bipartite %s ; girth %s ; odd cycles present %s ; edges %d" % (G.is_bipartite(), G.girth(), not G.is_bipartite(), G.size()))
# note: the ORIGINAL Brandt matrix is not symmetric; report its true eigenvalues too
evB = np.sort(np.real(np.linalg.eigvals(Bm)))[::-1]
print("original B_2(167) true eigenvalues (signed): max %+.4f, lambda_2 %+.4f, min %+.4f -> upper gap %.4f, absolute gap %.4f" % (evB[0], evB[1], evB[-1], 3 - evB[1], 3 - max(abs(evB[1]), abs(evB[-1]))))
json.dump(dict(bipartite=bool(G.is_bipartite()), girth=int(G.girth()) if G.girth() != Infinity else None), open(os.path.join(OUT, "135b_signed_vs_absolute_gap.json"), "w"))
