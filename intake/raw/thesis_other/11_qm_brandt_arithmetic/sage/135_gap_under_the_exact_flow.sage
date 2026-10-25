# 135_gap_under_the_exact_flow.sage  (2026-09-05)
# Tom's claim to Turok's group (email 2026-08-30): "run a discrete Ricci flow on B_2(167) as the gravitational parent: the gap doesn't close,
# it grows."  Verified here with the EXACT fixed point (receipt 124 weights on the 12-core; self-loops and dead edges 0):
#   gap of the ORIGINAL B_2(167): Perron 3 minus the largest cuspidal |eigenvalue| (and the Laplacian gap of the unweighted core);
#   gap of the FIXED-POINT weighted core: for the weighted adjacency W* (scaled so that the Perron eigenvalue is 3, i.e. normalised random
#   walk D^-1 W* times 3), Perron minus next |eigenvalue|; also the normalised Laplacian gap 1 - lambda_2(D^-1/2 W D^-1/2).
#   Also the same at the four levels using receipt 123's fixed points? (weights not saved there) -> 167 only, exact.  Data only.
import json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out")
B = BrandtModule(167).hecke_matrix(2); N = B.nrows()
Bm = np.array([[float(B[i,j]) for j in range(N)] for i in range(N)])
ev = np.sort(np.abs(np.linalg.eigvals(Bm)))[::-1]; gap_orig = 3.0 - ev[1]
print("original B_2(167): Perron 3, next |eig| %.6f, gap %.6f (Deligne floor %.6f)" % (ev[1], gap_orig, (np.sqrt(2)-1)**2))
fx = json.load(open(os.path.join(OUT, "124_exact_kappa_star_algebraic.json")))
core = sorted(set(int(x) for e in fx["weights"] for x in e.split("-"))); idx = {v: k for k, v in enumerate(core)}; n = len(core)
W = np.zeros((n, n))
for e, w in fx["weights"].items():
    a, b = (int(x) for x in e.split("-")); W[idx[a], idx[b]] = float(w); W[idx[b], idx[a]] = float(w)
d = W.sum(axis=1); P = np.diag(1/d) @ W                     # random-walk operator on the fixed-point core
evP = np.sort(np.abs(np.linalg.eigvals(P)))[::-1]
S = np.diag(d**-0.5) @ W @ np.diag(d**-0.5); evS = np.sort(np.linalg.eigvalsh(S))[::-1]
print("fixed-point core (12 vertices, exact weights): random-walk spectrum scaled to Perron 3: next |eig| %.6f, gap %.6f ; normalised-Laplacian gap 1 - lambda_2 = %.6f ; |lambda_min| = %.6f" % (3*evP[1], 3*(1 - evP[1]), 1 - evS[1], abs(evS[-1])))
# unweighted core for comparison (surgery only, no reweighting)
A = (W > 0).astype(float); dA = A.sum(axis=1); PA = np.diag(1/dA) @ A; evA = np.sort(np.abs(np.linalg.eigvals(PA)))[::-1]
print("unweighted core (surgery only): random-walk gap scaled to 3: %.6f" % (3*(1 - evA[1])))
# original as a random walk too, for like-with-like
dB = Bm.sum(axis=1); PB = np.diag(1/dB) @ Bm; evB = np.sort(np.abs(np.linalg.eigvals(PB)))[::-1]
print("original as random walk scaled to 3: next |eig| %.6f, gap %.6f" % (3*evB[1], 3*(1 - evB[1])))
print("\nVERDICT: gap(fixed-point core) %s gap(original) — %.6f vs %.6f (random-walk normalisation, both scaled to Perron 3)" % (">" if 3*(1-evP[1]) > 3*(1-evB[1]) else "<=", 3*(1-evP[1]), 3*(1-evB[1])))
json.dump(dict(gap_original_brandt=float(gap_orig), gap_original_rw=float(3*(1-evB[1])), gap_core_unweighted_rw=float(3*(1-evA[1])), gap_core_fixedpoint_rw=float(3*(1-evP[1])), nl_gap_fixedpoint=float(1-evS[1])), open(os.path.join(OUT, "135_gap_under_the_exact_flow.json"), "w"), indent=1)
