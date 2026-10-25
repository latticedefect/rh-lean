"""
Across the golden primes, what is the fitted Gram diagonal? 2026-09-21.
Same nnls as receipt 379, run on the strict golden levels.
Prediction under test: the diagonal is phi.
"""
import json, math
import numpy as np
from scipy.optimize import nnls

PHI = (1 + math.sqrt(5)) / 2
idx = [2,3,5,7,11,13]
golden = [23, 67, 107, 167, 191, 199, 251]
out = []
print("phi = %.6f" % PHI)
print()
print("   p   dim   diag(m=2..13)                                        mean  mean/phi")
for p in golden:
    B = BrandtModule(p)
    M = np.array(B.hecke_matrix(2).change_ring(RDF), dtype=float)
    H = M.shape[0]
    vals, vecs = np.linalg.eig(M)
    vecs = vecs[:, np.argsort(vals.real)].real
    A = np.zeros((H, len(idx)))
    for c, m in enumerate(idx):
        Tm = np.array(B.hecke_matrix(m).change_ring(RDF), dtype=float)
        for f in range(H):
            v = vecs[:, f]
            A[f, c] = (v @ (Tm @ v)) / (v @ v)
    pairs = [(i, j) for i in range(len(idx)) for j in range(len(idx))]
    G = np.zeros((len(pairs), H)); b = np.zeros(len(pairs))
    for r, (i, j) in enumerate(pairs):
        G[r, :] = A[:, i] * A[:, j]; b[r] = 1.0 if i == j else 0.0
    w, res = nnls(G, b)
    diag = np.array([ (A[:, i] * A[:, i]) @ w for i in range(len(idx)) ])
    mean = float(diag.mean())
    print("%4d  %4d  %s  %.4f  %.4f"
          % (p, H, " ".join("%7.4f" % d for d in diag), mean, mean / PHI))
    out.append(dict(p=int(p), dim=int(H), diag=[float(d) for d in diag],
                    mean=mean, mean_over_phi=float(mean / PHI),
                    residual=float(res)))
json.dump(dict(phi=float(PHI), rows=out),
          open("sage/_out/380_golden_prime_diagonals.json","w"), indent=1)
print()
print("WROTE sage/_out/380_golden_prime_diagonals.json")
