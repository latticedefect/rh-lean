# =============================================================================
# 35_continuum_tower_convergence.sage
# Path F (GR field equations): numerical evidence for the continuum limit of the
# spectral action along the framework prime tower.  As p -> infinity the level-p
# supersingular graph becomes locally tree-like (girth grows), so the eigenvalue
# measure of B_2(p) -> the Kesten-McKay measure of the (q+1)-regular tree (q=2),
# and the per-vertex walk densities sigma_{2k}/dim and a_{2k}/dim = N_B{2k}/dim
# converge to their tree values.  This is the local/continuum limit; the
# discrete-to-continuum Seeley-DeWitt theorem itself is Jacquet-Langlands (T_2 on
# B_2(167) = continuum weight-2 Hecke, Ch5 5.5.5) + Fan-Fathizadeh-Marcolli (the
# Bianchi-IX spectral-action Seeley-DeWitt coefficients ARE weight-2 modular forms,
# Ch4 4.5.x) -- both theorem-grade citations, this run is the numerical face.
#
# Kesten-McKay (3-regular tree) even moments m_{2k} = #closed walks length 2k from a
# vertex: m_2 = 3, m_4 = 15, m_6 = 87 (Tr(A^{2k}) per vertex on the infinite tree).
# So sigma_{2k}/dim -> {3, 15, 87} and a_2/dim = sigma_2/dim - 2 -> 1.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

TOWER = [23, 47, 67, 107, 167, 197, 263, 349]
KM = {2: 3, 4: 15, 6: 87}   # 3-regular tree return counts (Kesten-McKay even moments)

print("=" * 84)
print(" Path F: tower convergence to the Kesten-McKay (tree) continuum limit")
print("=" * 84)
print("  %4s %4s | %8s %8s %8s | %7s %7s %7s | %8s %8s" %
      ("p", "dim", "s2/d", "s4/d", "s6/d", "KM2", "KM4", "KM6", "a2/d", "|cusp|<=2sqrt2"))
print("  " + "-" * 80)
ram = 2 * sqrt(2.0)
for p in TOWER:
    M = BrandtModule(p); B = M.hecke_matrix(2); n = B.nrows()
    B2 = B * B; B4 = B2 * B2; B6 = B4 * B2
    s2, s4, s6 = float(B2.trace()), float(B4.trace()), float(B6.trace())
    a2 = (s2 - 2 * n) / n
    evs = sorted([float(e) for e in matrix(RDF, B).eigenvalues()])
    cusp_max = max(abs(e) for e in evs if abs(e - 3.0) > 1e-6)   # largest non-Eisenstein
    print("  %4d %4d | %8.4f %8.4f %8.4f | %7d %7d %7d | %8.4f   %.4f %s" %
          (p, n, s2 / n, s4 / n, s6 / n, KM[2], KM[4], KM[6], a2,
           cusp_max, "OK" if cusp_max <= ram + 1e-6 else "VIOL"))

print()
print("  Reading: sigma_{2k}/dim should approach the tree values {3, 15, 87} as p grows")
print("  (the local/continuum limit); a_2/dim = sigma_2/dim - 2 -> 1; every cuspidal")
print("  eigenvalue stays within the Ramanujan bound 2*sqrt(2) = %.4f (Deligne)." % ram)
print("  The discrete N_B{2n} <-> continuum Seeley-DeWitt identity is JL + Fan-Fathizadeh-")
print("  Marcolli (weight-2 modular forms), theorem-grade; this is its numerical face.")
print("=" * 84)
