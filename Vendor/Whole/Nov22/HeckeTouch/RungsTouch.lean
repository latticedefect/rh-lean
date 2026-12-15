-- MOVED from intake/raw/plans_2026-11-22/hecke_touch/RungsTouch.lean@b75b7a677 (whole file, raw).
import Vendor.Nov22.HeckeTouch
import Vendor.Whole.Nov16.TouchStep
import Vendor.Whole.Nov16.Bootstrap

/-!
# RungsTouch — the touch on every rung of the ladder, `D = 2, 4, 8, 16, 24, 32`

Rung `D` of the record's ladder (the lattices `ℤ²`, `ℤ⁴` or `D₄`, `E₈`, `E₈²` or `D₁₆⁺`, Leech, rank 32) carries a theta series of
weight `D/2`: an Eisenstein part, whose Hecke value at a prime `p` is `σ_{D/2−1}(p)`, and a cusp part. Its Kerr hole has
`M = D/4`, `a = √(D − 1)/2`, horizons `r₊ = (D − 1)/2`, `r₋ = ½`.

* `sigma_prime`: `σ_k(p) = 1 + p^k`.
* `eisenstein_photon_at_touch`, `eisenstein_touches`: the Eisenstein value is the photon at the touch of the rung of `p^k`,
  `σ_k(p) = 2√(p^k) cosh(touch (p^k + 1))`, and that touch is `k` touches of `p`.
* `rung_horizon_gap`: the rung's horizon gap is `r₊ − r₋ = D/2 − 1`; `photon_touches_eq_gap`: for `D = 2m + 2` the
  Eisenstein photon of rung `D` sits `m = r₊ − r₋` touches out.
* `rung_photon_8`, `rung_photon_16`, `rung_photon_24`, `rung_photon_32`, `rung_photon_4`: 3, 7, 11, 15 and 1 touches.
* `touch_two`, `horizons_meet_two`: at the bottom rung `D = 2` the two horizons meet and the touch is `0`: the extremal hole,
  no band between the real angles and the touch.
* `cusp_gap_weight`: a cusp value `a` with Deligne's bound `|a| ≤ 2√(p^k)` (a hypothesis) stays below the photon by at least
  `(√(p^k) − 1)²`.
-/

set_option autoImplicit false

namespace RH.RungsTouch

open RH.TouchStep RH.HeckeTouch RH.KerrComplexTime

/-- `σ_k(p) = 1 + p^k` at a prime. -/
theorem sigma_prime (k : ℕ) {p : ℕ} (hp : p.Prime) : ((ArithmeticFunction.sigma k p : ℕ) : ℝ) = 1 + (p : ℝ) ^ k := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ]

/-- **The Eisenstein value is the photon at the touch of the rung of `p^k`**: `σ_k(p) = 2√(p^k) cosh(touch (p^k + 1))`. -/
theorem eisenstein_photon_at_touch (k : ℕ) (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma k p : ℕ) : ℝ) =
      2 * Real.sqrt ((p ^ k : ℕ) : ℝ) * Real.cosh (touch (((p ^ k : ℕ) : ℝ) + 1)) := by
  have h1 : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  have h := touch_equation h1
  rw [sigma_prime k hp]
  push_cast at h ⊢
  linarith

/-- **That touch is `k` touches of `p`**: `touch (p^k + 1) = k · touch (p + 1)`. -/
theorem eisenstein_touches (k : ℕ) (hk : 1 ≤ k) {p : ℕ} (hp : p.Prime) :
    touch (((p ^ k : ℕ) : ℝ) + 1) = k * touch ((p : ℝ) + 1) :=
  touch_pow hp.one_lt hk

/-- **The rung's horizon gap**: for `D > 2`, `r₊ − r₋ = D/2 − 1` for the hole `M = D/4`, `a = √(D − 1)/2`. -/
theorem rung_horizon_gap {D : ℝ} (hD : 2 < D) :
    rp (D / 4) (Real.sqrt (D - 1) / 2) - rm (D / 4) (Real.sqrt (D - 1) / 2) = D / 2 - 1 := by
  obtain ⟨h1, h2⟩ := RH.Bootstrap.Kerr.rung_horizons (p := D - 1) (by linarith)
  rw [show (D - 1 + 1) / 4 = D / 4 by ring] at h1 h2
  rw [h1, h2]
  ring

/-- **The Eisenstein photon of rung `D = 2m + 2` sits `m = r₊ − r₋` touches out.** -/
theorem photon_touches_eq_gap (m : ℕ) (hm : 1 ≤ m) {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma m p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ m : ℕ) : ℝ) * Real.cosh (m * touch ((p : ℝ) + 1)) ∧
      (m : ℝ) = rp (((2 * m + 2 : ℕ) : ℝ) / 4) (Real.sqrt (((2 * m + 2 : ℕ) : ℝ) - 1) / 2)
        - rm (((2 * m + 2 : ℕ) : ℝ) / 4) (Real.sqrt (((2 * m + 2 : ℕ) : ℝ) - 1) / 2) := by
  refine ⟨?_, ?_⟩
  · rw [eisenstein_photon_at_touch m hm hp, eisenstein_touches m hm hp]
  · have hD : (2 : ℝ) < ((2 * m + 2 : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      push_cast; linarith
    rw [rung_horizon_gap hD]
    push_cast
    ring

/-- Rung 8 (`E₈`): the weight-4 photon, 3 touches out. -/
theorem rung_photon_8 {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 3 p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ 3 : ℕ) : ℝ) * Real.cosh (3 * touch ((p : ℝ) + 1)) := by
  have h := (photon_touches_eq_gap 3 (by norm_num) hp).1
  push_cast at h ⊢; exact h

/-- Rung 16 (`E₈²`, `D₁₆⁺`): the weight-8 photon, 7 touches out. -/
theorem rung_photon_16 {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 7 p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ 7 : ℕ) : ℝ) * Real.cosh (7 * touch ((p : ℝ) + 1)) := by
  have h := (photon_touches_eq_gap 7 (by norm_num) hp).1
  push_cast at h ⊢; exact h

/-- Rung 24 (Leech): the weight-12 photon, 11 touches out. -/
theorem rung_photon_24 {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 11 p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cosh (11 * touch ((p : ℝ) + 1)) := by
  have h := (photon_touches_eq_gap 11 (by norm_num) hp).1
  push_cast at h ⊢; exact h

/-- Rung 32: the weight-16 photon, 15 touches out. -/
theorem rung_photon_32 {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 15 p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ 15 : ℕ) : ℝ) * Real.cosh (15 * touch ((p : ℝ) + 1)) := by
  have h := (photon_touches_eq_gap 15 (by norm_num) hp).1
  push_cast at h ⊢; exact h

/-- Rung 4 (`ℤ⁴`, `D₄`): the weight-2 photon `σ₁(p) = p + 1`, 1 touch out: the families' photon of `HeckeTouch`. -/
theorem rung_photon_4 {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) = 2 * Real.sqrt ((p ^ 1 : ℕ) : ℝ) * Real.cosh (1 * touch ((p : ℝ) + 1)) := by
  have h := (photon_touches_eq_gap 1 (by norm_num) hp).1
  push_cast at h ⊢; exact h

/-- **At the bottom rung the horizons meet**: `r₊ = r₋ = ½` for `D = 2`. -/
theorem horizons_meet_two : rp (2 / 4) (Real.sqrt (2 - 1) / 2) = 1 / 2 ∧ rm (2 / 4) (Real.sqrt (2 - 1) / 2) = 1 / 2 := by
  have hs : Real.sqrt (2 - 1 : ℝ) = 1 := by norm_num
  have hD : D (2 / 4 : ℝ) (Real.sqrt (2 - 1) / 2) = 0 := by
    unfold D; rw [hs]; norm_num
  unfold rp rm
  rw [hD]
  norm_num

/-- **At the bottom rung the touch is `0`**: the extremal hole, where the real angles and the touch coincide. -/
theorem touch_two : touch 2 = 0 := by
  unfold touch
  obtain ⟨h1, h2⟩ := horizons_meet_two
  rw [h1, h2, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.log_one, zero_div]

/-- **A Deligne-bounded cusp value stays below the photon**: if `|a| ≤ 2√(p^k)` then
`(√(p^k) − 1)² ≤ (1 + p^k) − |a|`, i.e. `2√(p^k)(cosh(k · touch (p + 1)) − 1) ≤ σ_k(p) − |a|`. -/
theorem cusp_gap_weight (k : ℕ) {p : ℕ} (hp : p.Prime) (a : ℝ) (ha : |a| ≤ 2 * Real.sqrt ((p ^ k : ℕ) : ℝ)) :
    (Real.sqrt ((p ^ k : ℕ) : ℝ) - 1) ^ 2 ≤ ((ArithmeticFunction.sigma k p : ℕ) : ℝ) - |a| := by
  rw [sigma_prime k hp]
  have hs : Real.sqrt ((p ^ k : ℕ) : ℝ) ^ 2 = ((p ^ k : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  push_cast at hs ha ⊢
  nlinarith

/-- **On the critical line each prime's clock is one touch inside the unit circle**: `‖p^{−(½ + it)}‖ = e^{−touch (p + 1)}`.
On the proof path it is the size of each Euler factor's clock in the deep RH reading (`RH.ClockSum`): radius `e^{−touch}`,
phase `t log p`. -/
theorem clock_radius {p : ℕ} (hp : p.Prime) (t : ℝ) :
    ‖(p : ℂ) ^ (-((1 / 2 : ℂ) + t * Complex.I))‖ = Real.exp (-touch ((p : ℝ) + 1)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Complex.norm_natCast_cpow_of_pos hp.pos, touch_eq (by linarith), add_sub_cancel_right, Real.rpow_def_of_pos hp0]
  congr 1
  simp
  ring

end RH.RungsTouch

#print axioms RH.RungsTouch.sigma_prime
#print axioms RH.RungsTouch.eisenstein_photon_at_touch
#print axioms RH.RungsTouch.eisenstein_touches
#print axioms RH.RungsTouch.rung_horizon_gap
#print axioms RH.RungsTouch.photon_touches_eq_gap
#print axioms RH.RungsTouch.rung_photon_8
#print axioms RH.RungsTouch.rung_photon_16
#print axioms RH.RungsTouch.rung_photon_24
#print axioms RH.RungsTouch.rung_photon_32
#print axioms RH.RungsTouch.rung_photon_4
#print axioms RH.RungsTouch.horizons_meet_two
#print axioms RH.RungsTouch.touch_two
#print axioms RH.RungsTouch.cusp_gap_weight
#print axioms RH.RungsTouch.clock_radius
