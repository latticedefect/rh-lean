import Vendor.Whole.Dec13.BoostRotation.BoostRotation

/-!
# The double copy doubles the rapidity: gravity is `T_{q²} − q`

The classical double copy reads the gravitational impulse as the electromagnetic one with the rapidity doubled
(new-physics `thesis_final` Chapter 12 §12.1.3, line 339, citing Arkani-Hamed, Huang, O'Connell; cited, not checked here).
On the Hecke side of `RH.BoostRotation` (vacuum `q + 1 = 2√q cosh η`, matter `λ = 2√q cos θ`, `η = ½ log q`) doubling the
rapidity is squaring the step:

* `doubled_character`: `(2 cosh η)² − 2 = 2 cosh 2η`, in characters `χ₁² − 2χ₀ = χ₂ − χ₀`;
* `gravity_eq_hecke`: the gravity kernel `λ² − 2q` is `T_{q²} − q` on an eigenvector (`heckePow q λ 2 − q`);
* `gravity_vacuum`: on the vacuum it is `q² + 1 = 2q cosh 2η = 2q cosh(rapidity (q²))`, the vacuum of degree `q²`;
* `gravity_matter`: on matter it is `2q cos 2θ`, the angle doubled;
* `gravity_decay`, `gravity_decay_le`: the decay per step is `cos 2θ / cosh 2η`, at most `sech 2η = 2q/(q² + 1)`;
* `gravity_decays_faster`: `sech 2η < sech η` for `q > 1`: gravity's step decays faster than the electromagnetic one;
* `gravity_gap`, `gravity_gap_ge`: gravity's gap is `2q(cosh 2η − cos 2θ) ≥ (q − 1)²`, the gap floor of degree `q²`.

So gravity at the prime `p` is electromagnetism at `p²`: one dimension rung up in the rapidity ladder of
`RH.BoostRotation.rapidity_pow`.
-/

set_option autoImplicit false

namespace RH.DoubleCopy

open Real RH.BoostRotation

/-- The gravity kernel of a step of eigenvalue `λ`: `λ² − 2q`. -/
def gravity (q lam : ℝ) : ℝ := lam ^ 2 - 2 * q

/-- `(2 cosh η)² − 2 = 2 cosh 2η`. -/
theorem doubled_rapidity (η : ℝ) : (2 * cosh η) ^ 2 - 2 = 2 * cosh (2 * η) := by
  rw [cosh_two_mul]; nlinarith [cosh_sq η]

/-- In characters: `χ₁² − 2χ₀ = χ₂ − χ₀` on the boost side. -/
theorem doubled_character (η : ℝ) :
    boostChar 1 η ^ 2 - 2 * boostChar 0 η = boostChar 2 η - boostChar 0 η := by
  have h2 : boostChar 2 η = 2 * cosh (2 * η) + 1 := by
    simp only [boostChar, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast
    rw [show ((2 : ℝ) - 2 * 1) * η = 0 by ring, show ((2 : ℝ) - 2 * 2) * η = -(2 * η) by ring,
      show ((2 : ℝ) - 2 * 0) * η = 2 * η by ring, cosh_neg, cosh_zero]
    ring
  rw [boostChar_one, boostChar_zero, h2]
  linarith [doubled_rapidity η]

/-- **Gravity is `T_{q²} − q`**: `λ² − 2q = heckePow q λ 2 − q`. -/
theorem gravity_eq_hecke (q lam : ℝ) : gravity q lam = heckePow q lam 2 - q := by
  simp [gravity, heckePow]; ring

/-- On the vacuum: `(q + 1)² − 2q = q² + 1 = 2q cosh 2η`. -/
theorem gravity_vacuum {q : ℝ} (hq : 0 < q) :
    gravity q (q + 1) = q ^ 2 + 1 ∧ gravity q (q + 1) = 2 * q * cosh (2 * rapidity q) := by
  have hs : √q ^ 2 = q := sq_sqrt hq.le
  refine ⟨by unfold gravity; ring, ?_⟩
  have hc : cosh (2 * rapidity q) = 2 * cosh (rapidity q) ^ 2 - 1 := by
    rw [cosh_two_mul]; linarith [cosh_sq (rapidity q)]
  unfold gravity
  rw [vacuum_eq hq, hc]
  linear_combination (4 * cosh (rapidity q) ^ 2) * hs

/-- The doubled rapidity of `q` is the rapidity of `q²`: gravity's vacuum is the vacuum of degree `q²`. -/
theorem gravity_vacuum_square {q : ℝ} (hq : 0 < q) :
    gravity q (q + 1) = 2 * √(q ^ 2) * cosh (rapidity (q ^ 2)) := by
  rw [(gravity_vacuum hq).2, rapidity_pow, sqrt_sq hq.le]
  push_cast; ring_nf

/-- On matter `λ = 2√q cos θ`: `λ² − 2q = 2q cos 2θ`. -/
theorem gravity_matter {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) : gravity q (2 * √q * cos θ) = 2 * q * cos (2 * θ) := by
  have hs : √q ^ 2 = q := sq_sqrt hq
  unfold gravity
  rw [cos_two_mul]
  linear_combination (4 * cos θ ^ 2) * hs

/-- **The decay per gravitational step is the doubled angle over the doubled boost**. -/
theorem gravity_decay {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    gravity q (2 * √q * cos θ) / gravity q (q + 1) = cos (2 * θ) / cosh (2 * rapidity q) := by
  rw [gravity_matter hq.le, (gravity_vacuum hq).2]
  have : 0 < cosh (2 * rapidity q) := cosh_pos _
  field_simp

theorem sech_two_rapidity {q : ℝ} (hq : 0 < q) : 1 / cosh (2 * rapidity q) = 2 * q / (q ^ 2 + 1) := by
  have h := gravity_vacuum hq
  have hc : 0 < cosh (2 * rapidity q) := cosh_pos _
  have e : cosh (2 * rapidity q) = (q ^ 2 + 1) / (2 * q) := by
    rw [eq_div_iff (by positivity)]; linarith [h.1, h.2]
  rw [e, one_div_div]

/-- No gravitational mode outruns `sech 2η = 2q/(q² + 1)`. -/
theorem gravity_decay_le {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    |gravity q (2 * √q * cos θ) / gravity q (q + 1)| ≤ 2 * q / (q ^ 2 + 1) := by
  rw [gravity_decay hq, ← sech_two_rapidity hq, abs_div, abs_of_pos (cosh_pos _)]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (cosh_pos _).le

/-- **Gravity decays faster**: `sech 2η < sech η` for `q > 1`, i.e. `2q/(q² + 1) < 2√q/(q + 1)`. -/
theorem gravity_decays_faster {q : ℝ} (hq : 1 < q) : 2 * q / (q ^ 2 + 1) < 2 * √q / (q + 1) := by
  have hq0 : 0 < q := by linarith
  have hs : 0 < √q := sqrt_pos.2 hq0
  have hss : √q ^ 2 = q := sq_sqrt hq0.le
  have h1 : 1 < √q := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_lt_sqrt (by norm_num) hq
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  -- `2q(q + 1) < 2√q(q² + 1)` with `q = s²`: `s(s² + 1) < s⁴ + 1`, i.e. `(s − 1)(s³ − 1) > 0`
  have key : √q * (√q ^ 2 + 1) < √q ^ 4 + 1 := by
    nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h1), mul_pos hs (mul_pos (sub_pos.2 h1) (sub_pos.2 h1)),
      mul_pos (mul_pos hs hs) (mul_pos (sub_pos.2 h1) (sub_pos.2 h1))]
  have : q ^ 2 = √q ^ 4 := by rw [show √q ^ 4 = (√q ^ 2) ^ 2 by ring, hss]
  rw [this]
  nlinarith [hss]

/-- **Gravity's gap**: vacuum minus matter is `2q(cosh 2η − cos 2θ)`. -/
theorem gravity_gap {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    gravity q (q + 1) - gravity q (2 * √q * cos θ) = 2 * q * (cosh (2 * rapidity q) - cos (2 * θ)) := by
  rw [(gravity_vacuum hq).2, gravity_matter hq.le]; ring

/-- Gravity's gap floor is `(q − 1)²`, the floor `(√(q²) − 1)²` of degree `q²`. -/
theorem gravity_gap_ge {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    (q - 1) ^ 2 ≤ gravity q (q + 1) - gravity q (2 * √q * cos θ) := by
  rw [gravity_matter hq.le, (gravity_vacuum hq).1]
  nlinarith [cos_le_one (2 * θ)]

end RH.DoubleCopy
