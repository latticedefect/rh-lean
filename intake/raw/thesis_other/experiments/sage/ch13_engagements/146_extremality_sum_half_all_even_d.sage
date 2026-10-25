# =============================================================================
# 146_extremality_sum_half_all_even_d.sage
# THEOREM: Σ = S/(d-2) = 1/2 at EVERY even dimension d
#
# For the equal-spin Myers-Perry black hole at extremality in d dimensions:
#   r₊/a = 1/√(d-3)
#   Each spin term: r₊²/(r₊² + a²) = 1/(d-2)
#   Sum over S = ⌊(d-1)/2⌋ spins: Σ = S/(d-2)
#
# For even d = 2k:
#   S = k-1, d-2 = 2(k-1), Σ = (k-1)/(2(k-1)) = 1/2. QED.
#
# For odd d = 2k+1:
#   S = k, d-2 = 2k-1, Σ = k/(2k-1) ≠ 1/2.
#
# The cascade rungs d = {8, 16, 24, 32, ...} are ALL EVEN.
# Therefore Σ = 1/2 at EVERY rung.
# The continuum limit d → ∞: Σ = S/(2S) = 1/2 (same, not a limit).
#
# CONNECTION TO RH (identification-grade):
# §5 of RH_equals_YangMills_unification identifies Σ = Re(s) via
# the Ihara substitution u = q^{-s}. If this identification holds,
# then Re(s) = 1/2 at every rung and in the limit.
#
# The identification step: the AHH Fourier transform that turns
# the amplitude (momentum space, where u lives) into the Kerr geometry
# (position space, where Σ lives) ALSO turns the Ramanujan circle
# |u| = 1/√q into the critical line Re(s) = 1/2.
# =============================================================================

from sage.all import *

print("Σ = S/(d-2) at equal-spin extremality:")
for d in [4, 6, 8, 16, 24, 32, 48, 64, 100]:
    d = Integer(d)
    S = (d-1)//2
    denom = d - 2
    frac = QQ(S) / QQ(denom)
    print(f"  d={int(d):>4}: S={int(S):>3}, d-2={int(denom):>3}, Σ = {frac} {'= 1/2 ✓' if frac == QQ(1)/2 else '≠ 1/2'}")

print("\nTheorem: Σ = 1/2 for all even d. Proof: S = (d-2)/2, Σ = S/(d-2) = 1/2. QED.")
