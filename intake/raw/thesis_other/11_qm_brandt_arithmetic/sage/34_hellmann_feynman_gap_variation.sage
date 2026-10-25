# =============================================================================
# 34_hellmann_feynman_gap_variation.sage
# Path B (GR field equations): is the field equation the STATIONARITY of the
# spectral gap under metric (edge-weight) perturbation?  S_EH ~ a_2 * int R sqrt(g),
# R = the mass/spectral gap (the keystone).  Varying w.r.t. the edge weight w_e is
# Hellmann-Feynman on the symmetrized S = D^-1/2 B_2 D^1/2:
#     d lambda_k / d w_e = 2 psi_k(u) psi_k(v)     (edge e = (u,v))
# The gap is lambda_max - lambda_2 (Perron 3 minus first excited).  The field-equation
# question: does the per-edge gap variation  d(gap)/d w_e  track the Ollivier-Ricci
# curvature kappa(e)?  (If so, "vary the action" = "the curvature" = G_munu.)
# Verifies Hellmann-Feynman against finite differences; reports the correlation;
# locates the stationary (vacuum) edges.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *
import numpy as np
from scipy.optimize import linprog

M = BrandtModule(167); B = M.hecke_matrix(2); N = B.nrows()
wts = [float(w) for w in M.monodromy_weights()]
Dh = np.diag([w**0.5 for w in wts]); Dhi = np.diag([w**-0.5 for w in wts])
Bm = np.array([[float(B[i, j]) for j in range(N)] for i in range(N)])
S = 0.5 * ((Dhi @ Bm @ Dh) + (Dhi @ Bm @ Dh).T)
evals, evecs = np.linalg.eigh(S)               # ascending
imax = int(np.argmax(evals)); i2 = int(np.argsort(evals)[-2])
lam_max, lam_2 = evals[imax], evals[i2]
psi_max, psi_2 = evecs[:, imax], evecs[:, i2]
print("=" * 74)
print(" Path B: gap variation (Hellmann-Feynman) vs Ollivier curvature on B_2(167)")
print("=" * 74)
print("  lambda_max = %.4f (Perron/photon), lambda_2 = %.4f, gap = %.4f"
      % (lam_max, lam_2, lam_max - lam_2))

edges = [(i, j) for i in range(N) for j in range(i + 1, N) if Bm[i, j] > 0 or Bm[j, i] > 0]

# Hellmann-Feynman per-edge derivatives (symmetric S, perturb S_uv = S_vu)
dlam2 = {e: 2 * psi_2[e[0]] * psi_2[e[1]] for e in edges}
dlmax = {e: 2 * psi_max[e[0]] * psi_max[e[1]] for e in edges}
dgap = {e: dlmax[e] - dlam2[e] for e in edges}

# finite-difference verification of d lambda_2 / d w_e
eps = 1e-5; maxerr = 0.0
for (u, v) in edges:
    Sp = S.copy(); Sp[u, v] += eps; Sp[v, u] += eps
    ev2 = np.sort(np.linalg.eigvalsh(Sp))[-2]
    fd = (ev2 - lam_2) / eps
    maxerr = max(maxerr, abs(fd - dlam2[(u, v)]))
print("  Hellmann-Feynman vs finite-difference (d lambda_2/d w_e): max err = %.2e" % maxerr)

# per-edge Ollivier-Ricci kappa (Wasserstein-1)
def bfs(src):
    d = [-1] * N; d[src] = 0; q = [src]; h = 0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(N):
            if Bm[u, v] > 0 and d[v] == -1:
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
    beq = np.concatenate([Bm[u] / 3.0, Bm[v] / 3.0])
    r = linprog(cost, A_eq=Aeq, b_eq=beq, bounds=[(0, None)] * (N * N), method='highs')
    kappa[(u, v)] = 1.0 - r.fun


def pear(d1, d2):
    x = np.array([d1[e] for e in edges]); y = np.array([d2[e] for e in edges])
    return float(np.corrcoef(x, y)[0, 1])


print()
print("  Pearson over the 19 edges:")
print("    d lambda_2/d w_e   vs  kappa(e)  = %+.4f" % pear(dlam2, kappa))
print("    d(gap)/d w_e       vs  kappa(e)  = %+.4f   (gap = lam_max - lam_2)" % pear(dgap, kappa))
print("    |d lambda_2/d w_e| vs |kappa(e)| = %+.4f"
      % float(np.corrcoef(np.abs([dlam2[e] for e in edges]), np.abs([kappa[e] for e in edges]))[0, 1]))
print()
print("  stationary (vacuum) edges |d(gap)/dw| < 0.02:")
stat = [e for e in edges if abs(dgap[e]) < 0.02]
print("    %d of %d edges: %s" % (len(stat), len(edges), stat))
print()
print("  NOTE: this tests the R (Ricci-scalar = gap) variation. The EH prefactor a_2 = N_B2 = 20")
print("  is a separate coefficient (Connes a_2 = EH); Ch10's 'N_B2 = gauge kinetic' is the loose")
print("  generic-kinetic reading of the same walk count, not the gravitational a_2.")
print("=" * 74)
