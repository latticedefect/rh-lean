# =============================================================================
# 33_ricci_tensor_from_directional_kappa.sage
# Path A (GR field equations): promote the per-edge Ollivier-Ricci curvature to a
# per-vertex Ricci scalar and test whether it is sourced by matter on B_2(167).
#   R(v)   = sum of incident Ollivier-Ricci kappa(e)        (vertex Ricci scalar)
#   G(v)   = R(v) - 1/2 <R>                                 (Einstein scalar)
#   T(v)   = sum_{cuspidal k} (3 - lambda_k) |psi_k(v)|^2    (matter mass density)
#            (psi_k = eigenvectors of the symmetrized S = D^-1/2 B D^1/2; Eisenstein
#             lambda=3 = the photon, excluded; mass = 3 - lambda = off-[111] distance)
# Test: Pearson G(v) vs T(v) -- the discrete field equation G ~ T at the vertex
# (embedding-free). Then the rank-2 tensor R_munu(v) = sum_e kappa(e) n_e (x) n_e via
# a spectral 3D embedding (embedding-DEPENDENT -- flagged), with tr R_munu(v) = R(v).
# kappa via exact Wasserstein-1 (LP), the script-07 method. DATE: 2026-06-30.
# =============================================================================

from sage.all import *
import numpy as np
from scipy.optimize import linprog

M = BrandtModule(167)
B = M.hecke_matrix(2)
N = B.nrows()
wts = [float(w) for w in M.monodromy_weights()]

# symmetrized S = D^-1/2 B D^1/2 (symmetric, real orthonormal eigenvectors)
Dh = np.diag([w**0.5 for w in wts]); Dhi = np.diag([w**-0.5 for w in wts])
Bm = np.array([[float(B[i, j]) for j in range(N)] for i in range(N)])
S = Dhi @ Bm @ Dh
S = 0.5 * (S + S.T)
evals, evecs = np.linalg.eigh(S)          # ascending
eis = int(np.argmin(np.abs(evals - 3.0)))  # Eisenstein photon, lambda = 3

# matter mass density T(v) = sum_{cuspidal} (3 - lambda_k)|psi_k(v)|^2
T = np.zeros(N)
for k in range(N):
    if k == eis:
        continue
    T += (3.0 - evals[k]) * evecs[:, k] ** 2

# per-edge Ollivier-Ricci kappa (exact Wasserstein-1, script-07 method)
A = Bm
edges = [(i, j) for i in range(N) for j in range(i + 1, N) if A[i, j] > 0 or A[j, i] > 0]


def bfs(src):
    d = [-1] * N; d[src] = 0; q = [src]; h = 0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(N):
            if A[u, v] > 0 and d[v] == -1:
                d[v] = d[u] + 1; q.append(v)
    return d


dm = [bfs(s) for s in range(N)]
Aeq = np.zeros((2 * N, N * N))
for i in range(N):
    for j in range(N):
        Aeq[i, i * N + j] = 1.0; Aeq[N + j, i * N + j] = 1.0
cost = np.array([float(dm[i][j]) for i in range(N) for j in range(N)])

kappa = {}
for (u, v) in edges:
    beq = np.concatenate([A[u] / 3.0, A[v] / 3.0])
    r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (N * N), method='highs')
    kappa[(u, v)] = 1.0 - r.fun

# per-vertex Ricci scalar and Einstein scalar
R = np.zeros(N)
for (u, v) in edges:
    R[u] += kappa[(u, v)]; R[v] += kappa[(u, v)]
Rbar = R.mean()
Geinstein = R - 0.5 * Rbar


def pearson(x, y):
    return float(np.corrcoef(np.array(x, float), np.array(y, float))[0, 1])


print("=" * 72)
print(" Path A: vertex Ricci scalar R(v), Einstein G(v) vs matter T(v) on B_2(167)")
print("=" * 72)
print("   v |   R(v)   |   G(v)   |   T(v)  ")
print("  " + "-" * 40)
for v in range(N):
    print("  %2d | %+7.4f | %+7.4f | %7.4f" % (v, R[v], Geinstein[v], T[v]))
print()
print("  mean R = %+.4f   (= 2*sum kappa / N = %+.4f)" % (Rbar, 2 * sum(kappa.values()) / N))
print("  Pearson  R(v) vs T(v)  = %+.4f" % pearson(R, T))
print("  Pearson  G(v) vs T(v)  = %+.4f" % pearson(Geinstein, T))
print("  Pearson |R(v)| vs T(v) = %+.4f   (matter sources |curvature|?)" % pearson(np.abs(R), T))

# rank-2 tensor via spectral 3D embedding (embedding-DEPENDENT -- flagged)
order = sorted([k for k in range(N) if k != eis], key=lambda k: -abs(evals[k]))[:3]
X = np.array([evecs[:, k] for k in order]).T   # N x 3 spectral coords
print("\n  spectral 3D embedding from eigenvectors at lambda = %s" %
      [round(float(evals[k]), 3) for k in order])
max_tr_err = 0.0
for v in range(N):
    Rmn = np.zeros((3, 3))
    for (u, w) in edges:
        if v in (u, w):
            other = w if u == v else u
            d = X[other] - X[v]; nrm = np.linalg.norm(d)
            if nrm > 1e-12:
                nh = d / nrm; Rmn += kappa[(u, w)] * np.outer(nh, nh)
    max_tr_err = max(max_tr_err, abs(np.trace(Rmn) - R[v]))
print("  max | tr R_munu(v) - R(v) | over vertices = %.2e   (|n|=1 trace consistency)" % max_tr_err)
print("  NOTE: the rank-2 tensor depends on the embedding choice; the scalar tests above do not.")
print("=" * 72)
