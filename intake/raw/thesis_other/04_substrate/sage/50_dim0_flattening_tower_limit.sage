# =============================================================================
# 50_dim0_flattening_tower_limit.sage
# Chase the flattening unlock (Tom 2026-06-29) — the computable angle.
# The direct R-on-propagator bridge has a dimension mismatch (R is 8D, the
# propagator 15D). But "rotation + Wick flatten the propagator" makes a
# falsifiable TOWER prediction: as the level p grows, B_2(p) becomes locally
# tree-like (the 2 CM defects j=0,1728 shrink to a vanishing fraction 2/H(p)),
# so the dim-0 propagator (H^2)^+ inhomogeneity should DECREASE toward the
# homogeneous (q+1)-regular-tree limit -- the scale-invariant vacuum.
#
# Test: relative per-vertex spread of (H^2)^+ across the framework tower.
#   spread -> 0  : flattening IS the tower/tree limit (unlock bounded).
#   spread flat  : broad inhomogeneity persists; rotation+Wick still needed.
#
# DATE: 2026-06-29
# =============================================================================

from sage.all import *

print("=" * 72)
print(" DIM-0 PROPAGATOR FLATTENING ACROSS THE TOWER (toward the tree limit)")
print("=" * 72)

PRIMES = [(23, 'seed'), (47, 'L_8'), (67, 'spacetime'), (107, 'n_e'),
          (167, 'vacuum'), (197, 'electron'), (263, 'muon'), (349, 'tau')]

def propagator_spread(p):
    B = matrix(RDF, BrandtModule(p).hecke_matrix(2))
    N = B.nrows()
    wts = list(BrandtModule(p).monodromy_weights())
    Dh  = diagonal_matrix(RDF, [sqrt(float(w)) for w in wts])
    Dhi = diagonal_matrix(RDF, [1 / sqrt(float(w)) for w in wts])
    S = Dhi * B * Dh
    S = (S + S.transpose()) / 2
    H = 3 * identity_matrix(RDF, N) - S
    prop = (H * H).pseudoinverse()
    diag = [prop[i, i] for i in range(N)]
    mean = sum(diag) / N
    spread = (max(diag) - min(diag)) / mean
    # generic-only spread (drop the 2 CM defect vertices, weight != 1)
    gen = [diag[i] for i in range(N) if wts[i] == 1]
    gmean = sum(gen) / len(gen)
    gspread = (max(gen) - min(gen)) / gmean
    defect_frac = float(sum(1 for w in wts if w != 1)) / N
    # coefficient of variation (std/mean) -- a smoother inhomogeneity measure
    var = sum((d - mean) ** 2 for d in diag) / N
    cv = sqrt(var) / mean
    return N, spread, gspread, cv, defect_frac

print("\n  %-5s %-10s %5s | %8s %10s | %8s | %8s" %
      ("p", "role", "H(p)", "spread", "gen-spread", "CV", "defect%"))
print("  " + "-" * 64)
data = []
for p, role in PRIMES:
    N, spread, gspread, cv, dfrac = propagator_spread(p)
    data.append((p, N, spread, cv, dfrac))
    print("  %-5d %-10s %5d | %8.4f %10.4f | %8.4f | %7.1f%%" %
          (p, role, N, spread, gspread, cv, 100 * dfrac))

print("\n  TREND across the tower (does inhomogeneity decrease as p grows?):")
print("  -" * 32)
# correlation of CV with H(p)
Ns = [d[1] for d in data]
cvs = [d[3] for d in data]
spr = [d[2] for d in data]
n = len(data)
mN, mC = sum(Ns) / n, sum(cvs) / n
cov = sum((Ns[i] - mN) * (cvs[i] - mC) for i in range(n))
sN = sqrt(sum((x - mN) ** 2 for x in Ns))
sC = sqrt(sum((x - mC) ** 2 for x in cvs))
corr_cv = cov / (sN * sC)
print("  CV (coeff of variation):   %s" % ["%.3f" % c for c in cvs])
print("  full spread:               %s" % ["%.2f" % s for s in spr])
print("  Pearson corr( H(p), CV ) = %+.3f" % corr_cv)
print("  CV first (p=23) -> last (p=349):  %.3f -> %.3f   (ratio %.2f)" %
      (cvs[0], cvs[-1], cvs[-1] / cvs[0]))
print("  defect fraction 2/H(p):    %s  (-> 0 as p grows)" %
      ["%.3f" % d[4] for d in data])

print("\n" + "=" * 72)
print(" READ: corr<0 and CV shrinking => flattening IS the tower/tree limit.")
print("       corr~0 / CV flat       => broad inhomogeneity persists (rotation+Wick).")
print("=" * 72)
