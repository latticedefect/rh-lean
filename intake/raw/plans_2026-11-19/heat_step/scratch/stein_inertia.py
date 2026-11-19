"""Quick test (not a receipt): on a Brandt module, with Ramanujan at 2, does a form G with positive T_2-deficit
8G - B^T G B > 0 have exactly one negative direction (the photon, eigenvalue 3)? The Stein inertia theorem says the number
of negative directions of G is the number of eigenvalues of B/sqrt(8) outside the unit disk.
Run (repo root): sage -python intake/raw/plans_2026-11-19/heat_step/scratch/stein_inertia.py
"""
import numpy as np
from sage.all import BrandtModule
rng = np.random.default_rng(0)
for N in (23, 37, 101, 103, 131, 199):
    B = np.array(BrandtModule(N).hecke_matrix(2), dtype=float)
    n = B.shape[0]
    ev = np.linalg.eigvals(B)
    A = B / np.sqrt(8)
    out = int(np.sum(np.abs(np.linalg.eigvals(A)) > 1 + 1e-12))
    cusp_max = max(abs(e) for e in ev if abs(e - 3) > 1e-9) if n > 1 else 0.0
    neg_counts = []
    for trial in range(5):
        M = rng.standard_normal((n, n)); P = M @ M.T + 1e-3 * np.eye(n)
        # Stein: G - A^T G A = P/8  <=>  8G - B^T G B = P
        K = np.eye(n * n) - np.kron(A.T, A.T)
        G = np.linalg.solve(K, (P / 8).reshape(-1)).reshape(n, n)
        G = (G + G.T) / 2
        d = 8 * G - B.T @ G @ B
        assert np.linalg.eigvalsh((d + d.T) / 2).min() > 0
        w = np.linalg.eigvalsh(G)
        neg_counts.append(int(np.sum(w < 0)))
    print(f"level {N:3d}: dim {n:2d}, max |cusp eigenvalue of B(2)| = {cusp_max:.4f} (2sqrt2 = 2.8284), "
          f"eigenvalues of B/sqrt8 outside the disk: {out}, negative directions of G over 5 random P: {neg_counts}")
