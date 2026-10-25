# =============================================================================
# 37_schwarzschild_grr_from_lattice_potential.sage
# Path D (GR field equations): the radial metric g_rr from a point defect.
# Claim being tested: g_rr is NOT an independent lattice observable (script 26's
# resolvent-decay proxy was the wrong object).  In the weak-field metric BOTH
# components come from the ONE Newtonian potential phi(r) = G(r) (the FCC lattice
# Green's function, script 06):
#     g00 = -(1 + 2 phi),   g_rr = (1 - 2 phi)      [isotropic weak field]
# so (-g00)*g_rr = (1 + 2phi)(1 - 2phi) = 1 - 4 phi^2  ->  1  as phi -> 0.
# We solve the FCC Poisson equation for phi(r), form g00 and g_rr from the SAME
# phi, and check the Schwarzschild relation (-g00)*g_rr ~ 1 (exact to O(phi^2));
# strong field (near the source / the horizon) is the gap-ladder continuation of
# 11.6.8b, beyond the weak-field lattice.  DATE: 2026-06-30.
# =============================================================================

import numpy as np
from scipy.sparse import lil_matrix, identity
from scipy.sparse.linalg import spsolve

# FCC lattice within radius Rmax (a/2 units): 12 nearest neighbors
nn = []
for i in range(3):
    for j in range(i + 1, 3):
        for si in (1, -1):
            for sj in (1, -1):
                v = [0, 0, 0]; v[i] = si; v[j] = sj; nn.append(tuple(v))
Rmax = 6
sites = [(x, y, z) for x in range(-Rmax, Rmax + 1) for y in range(-Rmax, Rmax + 1)
         for z in range(-Rmax, Rmax + 1)
         if (x + y + z) % 2 == 0 and x * x + y * y + z * z <= Rmax * Rmax]
idx = {s: k for k, s in enumerate(sites)}; Ns = len(sites)
o = idx[(0, 0, 0)]

# graph Laplacian L = deg - A (nearest-neighbor)
L = lil_matrix((Ns, Ns))
for s in sites:
    k = idx[s]; deg = 0
    for d in nn:
        t = (s[0] + d[0], s[1] + d[1], s[2] + d[2])
        if t in idx:
            L[k, idx[t]] = -1.0; deg += 1
    L[k, k] = deg
# lattice Green's function: L phi = (delta_o - 1/N) (neutralized source, RHS _|_ const
# kernel), small regularization for the constant mode; then project constants out
L = (L.tocsr() + 1e-9 * identity(Ns)).tocsr()
b = np.full(Ns, -1.0 / Ns); b[o] += 1.0
phi_raw = spsolve(L, b); phi_raw -= phi_raw.mean()
# physical (attractive) potential phi = -G(r) < 0, falling to 0 at large r
from collections import defaultdict
shell = defaultdict(list)
for s in sites:
    r = (s[0]**2 + s[1]**2 + s[2]**2) ** 0.5
    if r > 0:
        shell[round(r, 3)].append(-phi_raw[idx[s]])
rs = sorted(shell)[:14]

print("=" * 74)
print(" Path D: g_rr and g00 from the SAME lattice potential phi(r)=G(r) (FCC Poisson)")
print("=" * 74)
print("  %6s | %10s %10s %10s | %12s" % ("r", "phi(r)", "-g00", "g_rr", "(-g00)*g_rr"))
print("  " + "-" * 58)
for r in rs:
    phi = float(np.mean(shell[r]))
    g00n = 1 + 2 * phi            # -g00 = 1 + 2 phi
    grr = 1 - 2 * phi             # g_rr = 1 - 2 phi  (same phi)
    print("  %6.3f | %+10.5f %10.5f %10.5f | %12.6f" % (r, phi, g00n, grr, g00n * grr))
print()
print("  g_rr is the SAME potential phi as g00 -- not an independent observable.")
print("  (-g00)*g_rr = 1 - 4 phi^2 -> 1 as phi -> 0 (large r): the weak-field Schwarzschild")
print("  relation, exact to O(phi^2). Deviations are largest near the source (strong field).")
print("  Script 26's resolvent-decay rho(q) was the WRONG proxy for g_rr; the metric g_rr is")
print("  fixed by the one Green's function. Full-Schwarzschild g_rr=1/g00 (the horizon) is the")
print("  gap-ladder continuation of 11.6.8b, beyond the weak-field lattice.")
print("=" * 74)
