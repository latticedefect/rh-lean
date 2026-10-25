import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
# The front: where a level's zeros can be (2026-10-20)

The data (`PHOTON_RESULTS.md`) shows one rate: the renormalized photon level is locked to its limit `L_*` with error
`A·e^{−c√p + π|t|/2}`, where `c = 4π/|D| = 2N/X` (the window `N = p/|D|` over the AFE scale `X = √p/2π`). At
`0.55 + 0.5i` the error is 1.0e−4, 1.9e−8 and 2.7e−12, against `e^{−c√p}` = 2.7e−4, 7.0e−8 and 4.9e−12. The `e^{π|t|/2}` is
the `Γ` loss. This file is the solution of the zero-location experiment given that rate.

* `zero_near_limit_or_above_front` (**proved**): a zero `ρ` of the level has `‖L(ρ)‖ ≤ A·e^{−c√p + π|Im ρ|/2}`.
* `front` (**proved**): if `L(ρ) ≠ 0`, then `|Im ρ| ≥ (2/π)(c√p − log(A/‖L(ρ)‖))`. A level zero is either
  pinned to a zero of the limit, or above the front `t_f ≈ (2c/π)√p ≈ 0.074√p` (5.2, 10.5, 16.6, 23.4 at
  p = 5003, 20021, 50021, 100019).
* `zero_free_below_front` (**proved**): where `‖L‖ > A·e^{−c√p + π|t|/2}`, the level has no zero.

So the level's off-line zeros live only above its front, or next to off-line zeros of the limit. The front rises
like `√p`, while the visible window (`TowerProbe`) rises only like `√(log p)`.
-/

namespace OAI

noncomputable section

namespace Bridge.Front

/-- **A level zero is pinned to the limit or sits above the front.** -/
theorem zero_near_limit_or_above_front {R L : ℂ → ℂ} {A c q : ℝ}
    (hrate : ∀ s : ℂ, ‖R s - L s‖ ≤ A * Real.exp (-c * Real.sqrt q + Real.pi / 2 * |s.im|))
    {ρ : ℂ} (hρ : R ρ = 0) :
    ‖L ρ‖ ≤ A * Real.exp (-c * Real.sqrt q + Real.pi / 2 * |ρ.im|) := by
  have h := hrate ρ
  rwa [hρ, zero_sub, norm_neg] at h

/-- **The front.** A zero of the level where the limit is nonzero lies at height at least
`(2/π)(c√q − log(A/‖L(ρ)‖))`. -/
theorem front {R L : ℂ → ℂ} {A c q : ℝ} (hA : 0 < A)
    (hrate : ∀ s : ℂ, ‖R s - L s‖ ≤ A * Real.exp (-c * Real.sqrt q + Real.pi / 2 * |s.im|))
    {ρ : ℂ} (hρ : R ρ = 0) (hL : L ρ ≠ 0) :
    2 / Real.pi * (c * Real.sqrt q - Real.log (A / ‖L ρ‖)) ≤ |ρ.im| := by
  have h := zero_near_limit_or_above_front hrate hρ
  have hL0 : 0 < ‖L ρ‖ := norm_pos_iff.mpr hL
  have hlog : Real.log ‖L ρ‖ ≤ Real.log A + (-c * Real.sqrt q + Real.pi / 2 * |ρ.im|) := by
    have := Real.log_le_log hL0 h
    rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  rw [Real.log_div hA.ne' hL0.ne']
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
  nlinarith

/-- **Zero-free below the front:** wherever the limit beats the error, the level has no zero. -/
theorem zero_free_below_front {R L : ℂ → ℂ} {A c q : ℝ}
    (hrate : ∀ s : ℂ, ‖R s - L s‖ ≤ A * Real.exp (-c * Real.sqrt q + Real.pi / 2 * |s.im|))
    {s : ℂ} (hs : A * Real.exp (-c * Real.sqrt q + Real.pi / 2 * |s.im|) < ‖L s‖) : R s ≠ 0 := by
  intro h0
  exact absurd (zero_near_limit_or_above_front hrate h0) (not_le.mpr hs)

end Bridge.Front

end

end OAI

#print axioms OAI.Bridge.Front.front
#print axioms OAI.Bridge.Front.zero_free_below_front
