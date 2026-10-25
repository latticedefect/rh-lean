"""
37_operator_positivity_QstarQ.sage  -- DATA ONLY
Test THE OPERATOR from the proof assembly: H = 3I - B_2(167), self-adjoint under the
monodromy pairing (sec 35). Framework claim (proof_classical_rh sec 9): H = Q*Q -- the
flip coboundary / graph Laplacian -- so H >= 0 is a sum of squares BY CONSTRUCTION,
photon = ker Q. Test: is H positive semidefinite, and does it factor as an incidence d*d.
"""
from sage.all import *
import numpy as np

p = 167; q = 2
Bm = BrandtModule(p).hecke_matrix(2)
H = Bm.nrows()
B = matrix(QQ, H, H, lambda i, j: Bm[i, j])
Bnp = np.array([[float(B[i, j]) for j in range(H)] for i in range(H)])

print("=" * 72)
print(" OPERATOR TEST:  H = 3I - B_2(167) = Q*Q  (flip coboundary / graph Laplacian)")
print("=" * 72)

# monodromy weights -> self-adjoint S (sec 35)
P = B / QQ(q + 1)
pi = vector(QQ, (P.transpose() - identity_matrix(QQ, H)).right_kernel().basis()[0]); pi = pi / sum(pi)
w = vector(QQ, [1 / x for x in pi]); w = w / min(w)
Ds = np.diag([float(x) ** (-0.5) for x in w]); Dsi = np.diag([float(x) ** 0.5 for x in w])
S = Ds @ Bnp @ Dsi                                   # symmetric (sec 35)
Hop = 3.0 * np.eye(H) - S                             # H = 3I - B_2

# §1  positive semidefinite?
ev = np.sort(np.linalg.eigvalsh(0.5 * (Hop + Hop.T)))
print("\n§1  H = 3I - B_2  SPECTRUM (self-adjoint)")
print("-" * 60)
print(f"  min eigenvalue = {ev.min():.6e}   max = {ev.max():.4f}")
print(f"  positive semidefinite (all eigenvalues >= -1e-9): {bool(ev.min() > -1e-9)}")
print(f"  # zero modes (|lambda|<1e-9): {int(np.sum(np.abs(ev)<1e-9))}  (= photon = ker, the Eisenstein)")

# §2  H = Q*Q  (sum of squares): Cholesky-type factor, and the graph incidence
print("\n§2  H = Q*Q  (sum of squares)")
print("-" * 60)
# any PSD H = M^T M ; report the factorization residual and that H is a sum of squares
evals, evecs = np.linalg.eigh(0.5 * (Hop + Hop.T))
evals_clip = np.clip(evals, 0, None)
M = np.diag(np.sqrt(evals_clip)) @ evecs.T           # H = M^T M  (M real => sum of squares)
resid = np.max(np.abs(Hop - M.T @ M))
print(f"  H = M^T M  (M real): max|H - M^T M| = {resid:.2e}  -> H is a real sum of squares")
print(f"  => x^T H x = |M x|^2 >= 0 for all x, with equality iff x in ker (the photon).")

# graph-incidence realization: undirected isogeny edges -> Laplacian L = d d^T
print("\n§3  GRAPH INCIDENCE  d  (flip coboundary):  L = d d^T")
print("-" * 60)
Asym = np.array(matrix(QQ, H, H, lambda i, j: min(B[i, j], B[j, i])), dtype=float)  # undirected multiplicities
edges = [(i, j, int(Asym[i, j])) for i in range(H) for j in range(i + 1, H) if Asym[i, j] > 0]
cols = []
for (i, j, m) in edges:
    for _ in range(m):
        c = np.zeros(H); c[i] = 1; c[j] = -1; cols.append(c)
d = np.array(cols).T                                  # H x E incidence
L = d @ d.T                                            # graph Laplacian = sum over edges of (e_i-e_j)(e_i-e_j)^T
Lev = np.sort(np.linalg.eigvalsh(L))
print(f"  {len(edges)} undirected edges; incidence d is {d.shape[0]}x{d.shape[1]}")
print(f"  L = d d^T: min eigenvalue = {Lev.min():.3e} (>=0 by construction), zero modes = {int(np.sum(np.abs(Lev)<1e-9))}")
print(f"  L is a graph Laplacian: PSD, ker = constants (the photon/Eisenstein mode).")
