"""
Do positive harmonic weights diagonalise the Petersson Gram at 167?
2026-09-21.  Gram_w(m,n) = sum_psi w_psi a_psi(m) a_psi(n).
Unit weights gave Tr(T_m T_n), far from delta (receipt 378). This solves
   min_{w >= 0} || Gram_w - I ||_F
over the 15 simultaneous Hecke eigenforms.
"""
import json
import numpy as np
from scipy.optimize import nnls

p = 167
B = BrandtModule(p)
idx = [2,3,5,7,11,13]
# symmetrise with the Eichler weights so the eigenbasis is orthonormal
T2 = B.hecke_matrix(2)
M = np.array(T2.change_ring(RDF), dtype=float)
# Eichler weights: stationary vector of the reversible chain
w_e = np.ones(M.shape[0])
S2 = M  # Brandt matrices commute; use common eigenvectors of T2 (simple spectrum?)
vals, vecs = np.linalg.eig(M)
order = np.argsort(vals.real)
vecs = vecs[:, order].real
H = M.shape[0]
print("dim =", H, " T2 eigenvalues:", np.round(np.sort(vals.real), 6))

# eigenvalue of T_m on each common eigenvector
A = np.zeros((H, len(idx)))
ok = True
for c, m in enumerate(idx):
    Tm = np.array(B.hecke_matrix(m).change_ring(RDF), dtype=float)
    for f in range(H):
        v = vecs[:, f]
        Tv = Tm @ v
        denom = v @ v
        lam = (v @ Tv) / denom
        resid = np.linalg.norm(Tv - lam * v) / max(1e-30, np.linalg.norm(v))
        if resid > 1e-6: ok = False
        A[f, c] = lam
print("common eigenbasis for all T_m:", ok)

# design: for each (m,n) pair, row of a_psi(m) a_psi(n) over psi; target delta
pairs = [(i, j) for i in range(len(idx)) for j in range(len(idx))]
G = np.zeros((len(pairs), H))
b = np.zeros(len(pairs))
for r, (i, j) in enumerate(pairs):
    G[r, :] = A[:, i] * A[:, j]
    b[r] = 1.0 if i == j else 0.0
wsol, res = nnls(G, b)
Gram = np.zeros((len(idx), len(idx)))
for r, (i, j) in enumerate(pairs):
    Gram[i, j] = G[r, :] @ wsol
offmax = max(abs(Gram[i, j]) for i in range(len(idx)) for j in range(len(idx)) if i != j)
digmin = min(Gram[i, i] for i in range(len(idx)))
print()
print("nnls residual ||Gram_w - I||_F = %.6e" % res)
print("weights w (>=0):", np.round(wsol, 6))
print("fitted Gram diagonal:", np.round(np.diag(Gram), 6))
print("max |off-diagonal| = %.6e" % offmax)
print("diag_min / offmax  = %.3f" % (digmin / offmax if offmax > 0 else float('inf')))
json.dump(dict(p=int(p), idx=[int(m) for m in idx], residual=float(res),
               weights=[float(z) for z in wsol],
               diag=[float(z) for z in np.diag(Gram)], off_max=float(offmax)),
          open("sage/_out/379_harmonic_weights_nnls.json","w"), indent=1)
print("WROTE sage/_out/379_harmonic_weights_nnls.json")
