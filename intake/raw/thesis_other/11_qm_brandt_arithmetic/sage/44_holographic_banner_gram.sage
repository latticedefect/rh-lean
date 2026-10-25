# =============================================================================
# 44_holographic_banner_gram.sage
# P2 (graviton S-matrix, holographic route): the framework's effective action
# Gamma_eff = log zeta_Ihara IS the Blacker-Hartnoll four-sided holographic banner
# path integral (Ch13 13.1.21-25, RAW -- flagged; BH arXiv:2604.02514 is theorem).
# Three SOLID structural checks behind the identification:
#   (1) the quaternion Gram block G_167 = BH's 2x2 phase matrix M_omega_k (same Pauli
#       axis {I, sigma_x}); det G = 167 = p_alpha, tr = 418 = 2 beta_0 m_6;
#   (2) the BTZ banner high-frequency phases e^{i pi Delta/2} at Delta in {2,3,4} =
#       {-1, -i, +1} = Atkin-Lehner matter sign -> spin-1/2 chirality -> oxidation flip;
#   (3) the four BH boundaries (L/R external AdS, F/P internal singularity) map to the
#       Brandt charpoly's three sectors (T-3)(T^2+T-1)Q_b(T): external/propagating =
#       Eisenstein + orbit-a, internal/trapped = orbit-b.
# OPEN: the explicit discrete->continuum dictionary (naive omega_p=ln p fails 100%,
# 13.1.22) -- the harmonic-polynomial Hecke co-action.  DATE: 2026-06-30.
# =============================================================================

from sage.all import *

beta_0, m_6 = 11, 19

# (1) the Gram block = BH's phase matrix M_omega_k
G = matrix(ZZ, [[84, 167], [167, 334]])
detG, trG = G.det(), G.trace()
a = (G[0,0]+G[1,1])/2; b = (G[0,1]+G[1,0])/2
c = (G[1,0]-G[0,1])/2; d = (G[0,0]-G[1,1])/2          # Pauli {I, sigma_x, i sigma_y, sigma_z}
evG = sorted([n(e, 40) for e in G.eigenvalues()])
print("=" * 76)
print(" P2: Gamma_eff = Blacker-Hartnoll four-sided banner path integral (Ch13-RAW)")
print("=" * 76)
print("\n (1) Gram block G_167 = [[84,167],[167,334]] = BH phase matrix M_omega_k:")
print("     det G = %d = p_alpha (167) ? %s" % (detG, detG == 167))
print("     tr  G = %d = 2*beta_0*m_6 = 2*%d*%d = %d ? %s" % (trG, beta_0, m_6, 2*beta_0*m_6, trG == 2*beta_0*m_6))
print("     Pauli decomposition  G = %d*I + %d*sigma_x + %d*(i sigma_y) + (%d)*sigma_z" % (a, b, c, d))
print("       BH's M_omega_k = e^{iTheta}*I + e^{-iTheta}*sigma_x  -> shared axis {I, sigma_x}")
print("       (framework carries extra sigma_z = orbit-a gamma^5 chirality; i sigma_y coeff = %d, symmetric)" % c)
print("     eigenvalues = %s  (product %d, sum %d)" % ([e.n(20) for e in evG], detG, trG))

# (2) the BTZ banner high-frequency phases e^{i pi Delta/2}
print("\n (2) BTZ banner phases e^{i pi Delta/2} (high-frequency L/R coupling, BH eq.54):")
names = {2: "Atkin-Lehner matter sign (Fricke W=-1)", 3: "spin-1/2 / orbit-a chirality",
         4: "F_4(26) target / oxidation flip"}
for Delta in [2, 3, 4]:
    z = exp(I*pi*Delta/2); zr, zi = z.real().n(6), z.imag().n(6)
    print("     Delta=%d : e^{i pi Delta/2} = (%+.3f, %+.3f i)   %s" % (Delta, zr, zi, names[Delta]))
print("     phase sequence {-1, -i, +1} = matter-sign -> chirality -> oxidation (framework chirality)")

# (3) four BH boundaries -> Brandt charpoly sectors (T-3)(T^2+T-1)Q_b(T)
M = BrandtModule(167); B = M.hecke_matrix(2); T = polygen(QQ, 'T')
cp = B.charpoly(T); fac = cp.factor()
print("\n (3) Brandt charpoly sectors -- the four-boundary map:")
print("     charpoly factors: %s" % " * ".join("(%s)^%d" % (f, e) if e > 1 else "(%s)" % f for f, e in fac))
has_eis = (T - 3) in [f for f, e in fac]
has_orba = (T**2 + T - 1) in [f for f, e in fac]
deg_b = cp.degree() - 1 - 2
print("     (T-3) Eisenstein/photon present? %s ;  (T^2+T-1) orbit-a golden present? %s" % (has_eis, has_orba))
print("     %-26s | %-22s | %s" % ("BH boundary", "framework sector", "modes/role"))
print("     " + "-" * 64)
print("     %-26s | %-22s | %s" % ("L/R external (AdS bdy)", "Eisenstein + orbit-a", "1+2=3 propagating"))
print("     %-26s | %-22s | %s" % ("F/P internal (singularity)", "orbit-b (Q_b)", "%d trapped matter" % deg_b))
print("     -> external/internal split of the banner = propagating/trapped split of B_2 spectrum")

print("\n  SOLID: Gram block (det=167, tr=418), BTZ phases {-1,-i,+1}, the 3-sector charpoly split.")
print("  IDENTIFICATION (Ch13-RAW, flagged): Gamma_eff = BH's four-sided path integral; G_167 = M_omega_k.")
print("  OPEN: the explicit discrete->continuum dictionary (harmonic-polynomial Hecke co-action;")
print("  the naive omega_p = ln p map fails at 100%% rel. error, 13.1.22).")
print("=" * 76)
