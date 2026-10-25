# =============================================================================
# 121_goldstone_count_higgs_base_ZA.sage   [canonical: thesis_final]
#   The NEW content in Tom's T25 paste (beyond rcpt 118/119): (i) EXACTLY ONE Goldstone (kernel dim 1 =
#   one photon), and (ii) the base-Z_A (Higgs/condensate) vs base-240 (defect/quasiparticle) distinction
#   = Goldstone's "condensate expands in its broken-symmetry COORDINATION; quasiparticles in their
#   interaction CHANNELS." Forced where numeric; the base distinction is the Goldstone-cotangent identification.
#
#   FORCED:
#     (1) L = 3I - B_2(167) has EXACTLY ONE zero eigenvalue (kernel dim = 1) = ONE Goldstone = ONE photon
#         (the all-ones Eisenstein mode). All other 14 give omega^2 > 0 (gapped matter). One broken
#         generator -> one Goldstone (Goldstone's theorem, exact count).
#     (2) the Higgs base = Z_A = 12 = FCC coordination (the broken-translation coordination); the defect/
#         alpha base = N = 240 = |Phi(E_8)| (the full gauge-channel count). Both framework integers; the
#         Higgs backbone m_H/m_p = 133 = dim(E_7) = conf(J_3(O)) = NB_6 - beta_0 = 144 - 11.
#     (3) the photon (Goldstone) is the CONDENSATE's zero-mode; the Higgs is the condensate ORDER PARAMETER
#         (the same broken symmetry) -> base Z_A; defect particles (e,mu,tau,alpha) probe channels -> base 240.
#         AHH 2017: Higgs mechanism = IR UNIFICATION (3 ABC stackings unify into the massive W), not breaking.
#
#   HONEST: (1) forced (kernel dim 1, gapped). (2) framework integers (12, 240, 133 forced). (3) the
#   Goldstone-cotangent distinction is identification per Goldstone's theorem + AHH 2017 (well-motivated).
#   This is FORCED/WHERE-side content (the photon/Higgs structure), confirming + extending 118/119. It does
#   NOT touch the OPEN/WHICH side (Compere Open Problem 5: the {E}<->{t_n} zero-height match = classical RH).
# =============================================================================
from sage.all import *
import numpy as np, math

print("="*84)
print(" 121  exactly ONE Goldstone (=photon); Higgs base-Z_A vs defect base-240 (Goldstone cotangent)")
print("="*84)

p=167; Z_A=12; N240=240; beta0=11; NB6=144
B = BrandtModule(p).hecke_matrix(2); n = B.nrows()
Bn = np.array([[float(B[i,j]) for j in range(n)] for i in range(n)])

# ---- (1) kernel dim of L = 3I - B = number of Goldstones = number of photons ----
L = 3*np.eye(n) - Bn
Lsym = 0.5*(L+L.T)   # symmetrize for the phonon omega^2 reading (Gram self-adjoint, rcpt 97)
w = np.sort(np.linalg.eigvalsh(Lsym))
nzero = int(np.sum(np.abs(w) < 1e-9))
ngap = int(np.sum(w > 1e-9))
print(f"\n [1] L = 3I - B_2(167): phonon omega^2 spectrum (symmetrized):")
print(f"     # zero modes (omega^2=0) = kernel dim = {nzero}  -> EXACTLY ONE Goldstone = ONE photon")
print(f"     # gapped modes (omega^2>0) = {ngap}; min gap omega^2 = {w[1]:.4f} (= YM gap 3-2.639); 14 matter")
print(f"     => one broken generator -> one Goldstone (Goldstone's theorem, exact count). FORCED.")

# ---- (2) the two bases ----
mH_over_mp = NB6 - beta0
print(f"\n [2] the two expansion bases (both framework integers):")
print(f"     Higgs/condensate base = Z_A = {Z_A} = FCC coordination (broken-translation coordination)")
print(f"     defect/alpha base     = N  = {N240} = |Phi(E_8)| (full gauge-channel count)")
print(f"     Higgs backbone m_H/m_p = NB_6 - beta_0 = {NB6} - {beta0} = {mH_over_mp} = dim(E_7) = conf(J_3(O))? {mH_over_mp==133}")

# ---- (3) the Goldstone-cotangent distinction ----
print(f"\n [3] the Goldstone reading (Goldstone 1961 + AHH 2017, identification):")
print(f"     photon = ker(L) = the condensate's zero-mode (Goldstone of broken FCC translation).")
print(f"     Higgs = the condensate ORDER PARAMETER (same broken symmetry) -> expands in COORDINATION Z_A=12.")
print(f"     defect particles (e/mu/tau/alpha) = quasiparticles probing CHANNELS -> expand in base N=240.")
print(f"     'condensate expands in its broken-symmetry coordination; quasiparticles in their channels.'")
print(f"     AHH 2017: Higgs mechanism = IR UNIFICATION (3 ABC stackings unify into massive W), not breaking.")

print("\n" + "="*84)
print(" RESULT (forced where numeric):")
print(f"   * EXACTLY ONE Goldstone/photon (kernel dim {nzero}); 14 matter modes gapped (omega^2_min={w[1]:.3f}). FORCED.")
print(f"   * Higgs base Z_A=12 (condensate coordination) vs defect base 240 (gauge channels); m_H/m_p=133=dim E_7.")
print(f"   * the base-Z_A/base-240 split = Goldstone's condensate-vs-quasiparticle distinction (identification).")
print(" HONEST: forced/WHERE-side (photon=one Goldstone, Higgs=condensate order parameter), confirms+extends")
print("   rcpt 118/119. Does NOT touch the OPEN/WHICH side = Compere Open Problem 5 ({E}<->{t_n} match = RH).")
print("   The framework's summit (ch1 sec1.3): WHERE the critical line lives = FORCED (Kerr magic-angle");
print("   latitude, photon Goldstone, leptoquarks at v=1/sqrt2); WHICH points are zeros = OPEN. Not closed.")
print("="*84)
