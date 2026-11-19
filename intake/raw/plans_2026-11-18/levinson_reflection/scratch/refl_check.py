"""refl_check (quick test, not a receipt): the Lean `refl k t` (the middle-Schur partial correlation
(t(k+1) - u^T A^{-1} v)/(t(0) - u^T A^{-1} u), A = toep k t, u_i = t(i+1), v_i = t(k-i)) against the Levinson-Durbin reflection
coefficients of the same Toeplitz sequence, on random positive definite sequences.  Usage (repo root): sage -python intake/raw/plans_2026-11-18/levinson_reflection/scratch/refl_check.py"""
import numpy as np
rng = np.random.default_rng(20261118)

def toep(n, t):
    return np.array([[t[abs(i - j)] for j in range(n)] for i in range(n)])

def refl_lean(k, t):
    A = toep(k, t)
    u = np.array([t[i + 1] for i in range(k)]); v = np.array([t[k - i] for i in range(k)])
    Ai = np.linalg.inv(A) if k else np.zeros((0, 0))
    E = t[0] - (u @ Ai @ u if k else 0.0)
    return (t[k + 1] - (u @ Ai @ v if k else 0.0)) / E

def levinson(t, N):
    a = np.zeros(0); E = t[0]; g = []
    for k in range(N):
        acc = t[k + 1] - (a @ t[k:0:-1] if k else 0.0)
        gk = acc / E; g.append(gk)
        a = np.concatenate([a - gk * a[::-1], [gk]]); E *= 1 - gk * gk
    return np.array(g)

worst = 0.0
for trial in range(200):
    N = int(rng.integers(2, 12))
    x = rng.normal(size=4000)
    t = np.array([x[: len(x) - m] @ x[m:] / len(x) for m in range(N + 1)])   # a positive definite autocovariance
    gl = np.array([refl_lean(k, t) for k in range(N)])
    gd = levinson(t, N)
    worst = max(worst, np.max(np.abs(gl - gd)))
    pd = np.all(np.linalg.eigvalsh(toep(N + 1, t)) > 0)
    assert pd == (t[0] > 0 and np.all(np.abs(gl) < 1))
print(f"200 random sequences, N = 2..11: max |refl (Lean formula) - Levinson-Durbin| = {worst:.2e}; positive definite <=> bounds in every case")
