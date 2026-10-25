# =============================================================================
# 09_inter_rung_coupling_hypothesis.sage
# Inter-rung orbit subtraction: each force's coupling from cascade geometry
#
# At each cascade rung d = 8k, the equal-spin Myers-Perry orbits give:
#   photon sphere = (S_d + 1)^2     where S_d = (d-2)/2 = spins
#   ISCO          = (2*S_d + 1)^2
#
# The inter-rung subtraction photon(top) - sqrt_ISCO(bottom) gives:
#   (d=24, d=8):  144 - 7  = 137 = alpha^{-1}     [EM]
#   (d=16, d=8):  64 - 7   = 57  = n_c * m_6      [strong]
#   (d=24, d=16): 144 - 15 = 129 = n_c * 43       [weak]
#   (d=8,  d=24): 16 - 23  = -7  = -b             [gravity: sign flip]
#
# The hypothesis: each force IS an inter-rung coupling, with the force
# strength set by which pair of rungs it connects.
#
# Additional: 57 + 15 = 72 = alpha_s^{-2}, tying the strong coupling to
# the d=16 orbit subtraction plus the d=16 ISCO contribution.
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *

RF = RealField(200)
PI = RF(pi)

print("=" * 72)
print(" INTER-RUNG ORBIT SUBTRACTIONS AND FORCE COUPLINGS")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 THE CASCADE ORBIT TABLE
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 CASCADE ORBIT TABLE")
print("-" * 72)

rungs = [(8, 3, "n_c"), (16, 7, "b"), (24, 11, "beta_0")]

print("\n  %4s  %6s  %8s  %8s  %8s  %8s" % ("d", "spins", "S+1", "ps=(S+1)^2", "2S+1", "ISCO"))
print("  " + "-" * 55)
for d, S, name in rungs:
    ps = (S + 1)**2
    isco = (2*S + 1)**2
    sr = 2*S + 1
    print("  %4d  %6d  %8d  %8d  %8d  %8d" % (d, S, S+1, ps, sr, isco))

# ═══════════════════════════════════════════════════════════════════════
# §2 ALL INTER-RUNG SUBTRACTIONS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 INTER-RUNG SUBTRACTIONS: photon_sphere(j) - sqrt_ISCO(i)")
print("-" * 72)

framework_ids = {
    137: "alpha^{-1}",
    129: "n_c * 43",
    121: "11^2 = beta_0^2",
    57: "n_c * m_6 = 3*19",
    49: "b^2",
    41: "sigma_1^2 + S^2",
    9: "n_c^2 = h^v(F4)",
    1: "unit",
    -7: "-b",
}

print("\n  %12s" % "", end="")
for d_i, S_i, _ in rungs:
    print("  sr(d=%d)=%2d" % (d_i, 2*S_i+1), end="")
print()
print("  " + "-" * 50)

for d_j, S_j, _ in rungs:
    ps_j = (S_j + 1)**2
    print("  ps(d=%d)=%3d" % (d_j, ps_j), end="")
    for d_i, S_i, _ in rungs:
        sr_i = 2*S_i + 1
        val = ps_j - sr_i
        fw = framework_ids.get(val, "")
        print("  %12s" % ("%d %s" % (val, fw[:8])), end="")
    print()

# ═══════════════════════════════════════════════════════════════════════
# §3 THE FORCE ASSIGNMENT
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 FORCE ASSIGNMENT HYPOTHESIS")
print("-" * 72)

forces = [
    ("EM", 24, 8, 137, "alpha^{-1} = 144 - 7"),
    ("strong", 16, 8, 57, "n_c * m_6 = 3 * 19"),
    ("weak", 24, 16, 129, "n_c * 43"),
    ("gravity", 8, 24, -7, "-b (attractive: sign flip)"),
]

print("\n  %-10s  %6s  %6s  %8s  %s" % ("force", "top", "bottom", "value", "= framework"))
print("  " + "-" * 65)
for force, d_top, d_bot, val, fw in forces:
    S_top = (d_top - 2) // 2
    S_bot = (d_bot - 2) // 2
    ps = (S_top + 1)**2
    sr = 2*S_bot + 1
    print("  %-10s  d=%-4d  d=%-4d  %8d  %s" % (force, d_top, d_bot, val, fw))

# ═══════════════════════════════════════════════════════════════════════
# §4 THE DIAGONAL: SELF-SUBTRACTIONS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 SELF-SUBTRACTIONS (same rung)")
print("-" * 72)

for d, S, name in rungs:
    ps = (S + 1)**2
    sr = 2*S + 1
    val = ps - sr
    # (S+1)^2 - (2S+1) = S^2 + 2S + 1 - 2S - 1 = S^2
    print("  d=%2d: ps - sr = %3d - %2d = %3d = %d^2 = S_%d^2" % (d, ps, sr, val, S, d))

print("\n  Self-subtraction is ALWAYS S^2 (a perfect square)")
print("  d=8:  3^2 = 9  = n_c^2 = h^v(F4)")
print("  d=16: 7^2 = 49 = b^2")
print("  d=24: 11^2 = 121 = beta_0^2")

# ═══════════════════════════════════════════════════════════════════════
# §5 THE STRONG COUPLING DECOMPOSITION
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 STRONG COUPLING = ORBIT SUBTRACTION + ISCO")
print("-" * 72)

print("  alpha_s^{-2} = sigma_2(B_3) = 72")
print("  57 + 15 = 72")
print("  = (d=16 photon - d=8 sqrt_ISCO) + (d=16 sqrt_ISCO)")
print("  = (64 - 7) + 15")
print("  = orbit_subtraction(strong) + the d=16 ISCO contribution")
print()
print("  Similarly for EM:")
print("  alpha^{-1} = 137 = 144 - 7")
print("  137 + 7 = 144 = N_B6 = Z_A^2 = d=24 photon sphere")
print("  = orbit_subtraction(EM) + d=8 sqrt_ISCO = b")
print()
print("  Pattern: coupling + bottom_ISCO_root = top_photon_sphere")
print("  EM:     137 + 7  = 144  (top = d=24)")
print("  strong:  57 + 15 = 72   (but 72 ≠ top photon d=16 = 64)")
print("  Hmm, 57 + 15 = 72 works but 72 ≠ 64. Different pattern for strong.")
print()
print("  WAIT: 72 = Z_A * Z_B = sigma_2(B_3)")
print("  64 = rank(E8)^2 = d=16 photon sphere")
print("  72 - 64 = 8 = rank(E8)")
print("  So: sigma_2(B_3) = ps(d=16) + rank(E8)")
print("      alpha_s^{-2} = 64 + 8 = photon sphere + rank")

# ═══════════════════════════════════════════════════════════════════════
# §6 THE WEAK COUPLING FROM B_5
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§6 WEAK FORCE: B_5(167) SPECTRAL DATA")
print("-" * 72)

M = BrandtModule(167)
B5 = M.hecke_matrix(5)

sigma2_B5 = int((B5**2).trace())
print("  sigma_2(B_5) = %d" % sigma2_B5)
print("  136 = 8 * 17 = rank(E8) * H(197)")
print("  alpha_5 = 1/sqrt(136) = %.6f" % float(1/RF(136).sqrt()))
print()

# Eigenvalues of B_5
eigs5 = sorted([float(e) for e in B5.eigenvalues()], reverse=True)
print("  Eigenvalues of B_5(167):")
for i, e in enumerate(eigs5):
    marker = " <-- Perron" if abs(e - 6) < 0.01 else ""
    print("    lambda_%d = %+.6f%s" % (i, e, marker))

# The inter-rung subtraction 129 = 144 - 15
print("\n  Inter-rung (d=24, d=16): 144 - 15 = 129 = n_c * 43")
print("  129 / alpha^{-1} = 129/137 = %.6f" % (129/137))
print("  sin^2(theta_W) = 34/147 = %.6f" % (34/147))
print("  129 * sin^2(theta_W) = 129 * 34/147 = %.4f" % (129 * 34/147))
print("  = %d/%d" % (129*34, 147))
# 129*34 = 4386, 4386/147 = 29.836...
print("  ≈ 29.84 ≈ m_8 + 0.84")
print()

# The RATIO 137/129
print("  alpha^{-1} / weak_backbone = 137/129 = %.6f" % (137/129))
print("  (137 - 129) = 8 = rank(E8)")
print("  The EM backbone EXCEEDS the weak backbone by exactly rank(E8)")
print("  137 = 129 + 8 = (d=24 - d=16) + (d=16 - d=8) + rank")
print("  No: 137 = 144 - 7, 129 = 144 - 15, difference = 15 - 7 = 8 = rank(E8)")
print("  THE DIFFERENCE BETWEEN EM AND WEAK BACKBONES IS rank(E8)")
print("  Because sqrt_ISCO(d=16) - sqrt_ISCO(d=8) = 15 - 7 = 8 = rank(E8)")

print("\n" + "=" * 72)
print(" DONE")
print("=" * 72)
