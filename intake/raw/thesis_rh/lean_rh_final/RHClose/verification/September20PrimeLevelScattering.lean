import RHClose.AutomorphicScattering
import RiemannHypothesis.ChannelUnitarity

/-!
Follow the prime-level modular/Fricke construction into the actual global
scattering coefficient already imported from FLT. The two-cusp matrix is
the formula recorded in notes/attack_tower_limit_scattering_2026-08-31.md
and Angelantonj-Florakis-Pioline (2013), Section 4.1, after undoing their
completed-Eisenstein normalization.

This file verifies its channel algebra and proves that neither prime-level
factor creates or removes zeros in 0 < Re(s) < 1. It does not formalize the
Eisenstein constant-term formula or a Ricci-flow/scattering correspondence.
The meromorphic interpretation is used away from poles; the RH open wedge
3/4 < Re(s) < 1 is within that regular region.
No new conditional RH consumer is introduced.
-/

namespace RHClose.Verification.PrimeLevelScattering

open Complex

noncomputable section

/-- The two rational eigenvalues of the prime-level cusp-mixing matrix,
written in z=p^s, w=p^(1-s). -/
def plusFactor (z w : ℂ) : ℂ := (1 + w) / (1 + z)
def minusFactor (z w : ℂ) : ℂ := (w - 1) / (z - 1)

theorem plus_channel_algebra (p z w : ℂ) (hzw : z * w = p)
    (hminus : z - 1 ≠ 0) (hplus : z + 1 ≠ 0) :
    ((p - 1) + (z - w)) / (z ^ 2 - 1) = plusFactor z w := by
  have hden : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero hminus hplus
  unfold plusFactor
  have hp : 1 + z ≠ 0 := by simpa [add_comm] using hplus
  rw [← hzw]
  field_simp
  ring

theorem minus_channel_algebra (p z w : ℂ) (hzw : z * w = p)
    (hminus : z - 1 ≠ 0) (hplus : z + 1 ≠ 0) :
    ((p - 1) - (z - w)) / (z ^ 2 - 1) = minusFactor z w := by
  have hden : z ^ 2 - 1 ≠ 0 := by
    rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
    exact mul_ne_zero hminus hplus
  unfold minusFactor
  rw [← hzw]
  field_simp
  ring

theorem complementary_powers {p : ℝ} (hp : 1 < p) (s : ℂ) :
    (p : ℂ) ^ s * (p : ℂ) ^ (1 - s) = (p : ℂ) := by
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one hp).ne'
  rw [← Complex.cpow_add s (1 - s) hpC,
    show s + (1 - s) = 1 by ring, Complex.cpow_one]

theorem power_norm_gt_one {p : ℝ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    1 < ‖(p : ℂ) ^ s‖ := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < p)]
  exact Real.one_lt_rpow hp hs

theorem power_add_one_ne_zero {p : ℝ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    1 + (p : ℂ) ^ s ≠ 0 := by
  intro hz
  have heq : (p : ℂ) ^ s = -1 := by linear_combination hz
  have hnorm := power_norm_gt_one hp hs
  simp [heq] at hnorm

theorem power_sub_one_ne_zero {p : ℝ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) :
    (p : ℂ) ^ s - 1 ≠ 0 := by
  intro hz
  have heq : (p : ℂ) ^ s = 1 := sub_eq_zero.mp hz
  have hnorm := power_norm_gt_one hp hs
  simp [heq] at hnorm

def plusChannel (p : ℝ) (s : ℂ) : ℂ :=
  eisensteinScattering s * plusFactor ((p : ℂ) ^ s) ((p : ℂ) ^ (1 - s))

def minusChannel (p : ℝ) (s : ℂ) : ℂ :=
  eisensteinScattering s * minusFactor ((p : ℂ) ^ s) ((p : ℂ) ^ (1 - s))

/-- Instantiate both channel eigenvalues at the actual complementary
prime powers, retaining the full imported global scattering coefficient. -/
theorem channels_eq_two_cusp_formulas {p : ℝ} (hp : 1 < p) {s : ℂ}
    (hs : 0 < s.re) :
    plusChannel p s = eisensteinScattering s *
      (((p : ℂ) - 1 + ((p : ℂ) ^ s - (p : ℂ) ^ (1 - s))) /
        (((p : ℂ) ^ s) ^ 2 - 1)) ∧
    minusChannel p s = eisensteinScattering s *
      (((p : ℂ) - 1 - ((p : ℂ) ^ s - (p : ℂ) ^ (1 - s))) /
        (((p : ℂ) ^ s) ^ 2 - 1)) := by
  have hm := power_sub_one_ne_zero hp hs
  have hp' : (p : ℂ) ^ s + 1 ≠ 0 := by
    simpa [add_comm] using power_add_one_ne_zero hp hs
  constructor
  · rw [plus_channel_algebra _ _ _ (complementary_powers hp s) hm hp']
    rfl
  · rw [minus_channel_algebra _ _ _ (complementary_powers hp s) hm hp']
    rfl

/-- Prime-level Fricke factors are nonzero throughout the open strip. -/
theorem level_factors_ne_zero {p : ℝ} (hp : 1 < p) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    plusFactor ((p : ℂ) ^ s) ((p : ℂ) ^ (1 - s)) ≠ 0 ∧
      minusFactor ((p : ℂ) ^ s) ((p : ℂ) ^ (1 - s)) ≠ 0 := by
  have hreflect : 0 < (1 - s).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  constructor
  · exact div_ne_zero (power_add_one_ne_zero hp hreflect) (power_add_one_ne_zero hp hs0)
  · exact div_ne_zero (power_sub_one_ne_zero hp hreflect) (power_sub_one_ne_zero hp hs0)

/-- Both channels retain exactly the zeros of the existing global
scattering coefficient. Choosing a Fricke sign does not discharge its
zero-free wedge. This is an all-level statement, not a finite sample. -/
theorem both_channels_zero_iff {p : ℝ} (hp : 1 < p) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (plusChannel p s = 0 ↔ eisensteinScattering s = 0) ∧
      (minusChannel p s = 0 ↔ eisensteinScattering s = 0) := by
  obtain ⟨hplus, hminus⟩ := level_factors_ne_zero hp hs0 hs1
  simp only [plusChannel, minusChannel, mul_eq_zero, hplus, hminus, or_false, and_self]

end

end RHClose.Verification.PrimeLevelScattering

#print axioms RHClose.Verification.PrimeLevelScattering.plusFactor
#print axioms RHClose.Verification.PrimeLevelScattering.minusFactor
#print axioms RHClose.Verification.PrimeLevelScattering.plus_channel_algebra
#print axioms RHClose.Verification.PrimeLevelScattering.minus_channel_algebra
#print axioms RHClose.Verification.PrimeLevelScattering.complementary_powers
#print axioms RHClose.Verification.PrimeLevelScattering.power_norm_gt_one
#print axioms RHClose.Verification.PrimeLevelScattering.power_add_one_ne_zero
#print axioms RHClose.Verification.PrimeLevelScattering.power_sub_one_ne_zero
#print axioms RHClose.Verification.PrimeLevelScattering.plusChannel
#print axioms RHClose.Verification.PrimeLevelScattering.minusChannel
#print axioms RHClose.Verification.PrimeLevelScattering.channels_eq_two_cusp_formulas
#print axioms RHClose.Verification.PrimeLevelScattering.level_factors_ne_zero
#print axioms RHClose.Verification.PrimeLevelScattering.both_channels_zero_iff
#print axioms RHClose.AutomorphicScattering.rh_iff_scattering_zero_free_wedge
#print axioms RiemannHypothesis.ChannelUnitarity.channel_unitarity
