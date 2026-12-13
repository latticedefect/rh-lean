-- VENDORED from intake/raw/plans_2026-11-22/hecke_touch/ErgoTemp.lean@8bab6a574 (whole file; commit 8bab6a574, plans 2026-11-22/hecke touch: ErgoTemp): the module laid out at Gate A as Plans.Nov22.ErgoTemp, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov22.ErgoBand
import Vendor.Whole.Nov16.HorizonWindow
import Vendor.Whole.Nov16.Bootstrap
import Definitions.Def_U64_ErgoBand

/-!
# ErgoTemp — the ergosphere and the temperature of a prime's Kerr hole, against the photon and matter

The prime `p`'s Kerr hole (`M = (p + 1)/4`, `a = √p/2`, horizons `p/2` and `½`). A Hecke value `λ` read as `λ = 2√p c`
(`c = cos θ` for a real angle):

* `ergo_sq_eq`: the ergosurfaces `M ± √(M² − a² c²)` have `M² − a² c² = ((p + 1)² − λ²)/16`;
* `ergo_outside_iff_ramanujan`: the ergosurface at `c` lies at or outside the outer horizon (`M² − a² c² ≥ M² − a²`) exactly
  when `λ² ≤ 4p`: Ramanujan is the matter frequency sitting in the ergoregion;
* `ergo_photon`: at the photon `λ = p + 1` the two ergosurfaces meet (`M² − a² c² = 0`): the touch;
* `surface_gravity_prime`: the hole's outer surface gravity `κ₊ = (p − 1)/(p (p + 1)) = tanh(touch (p + 1))/p`, whose
  Hawking temperature is `κ₊/2π`; `surface_gravity_extremal`: it is `0` when the horizons meet;
* `rungTemp_eq`: the record's horizon-window temperature is `rungTemp D = 2√2 cosh(imAngle 2 (D/4))`, the Hecke value at `2` of
  the point `Re s = D/4`; `rungTemp_in_window_iff`: `2√2 < rungTemp D < 3` exactly when `D ≠ 2` and `0 < D < 4`, i.e. the
  window is the band between the real angles and the touch at `q = 2`.
-/

set_option autoImplicit false

namespace RH.ErgoTemp

open RH.TouchStep RH.KerrComplexTime RH.ErgoBand

/-- **The ergosurfaces at a Hecke value**: `M² − a² (λ/(2√p))² = ((p + 1)² − λ²)/16` for the prime's hole. -/
theorem ergo_sq_eq_vendored {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * (lam / (2 * Real.sqrt p)) ^ 2 = ((p + 1) ^ 2 - lam ^ 2) / 16 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have hs0 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  field_simp
  ring

/-- **Ramanujan is the matter frequency in the ergoregion**: the ergosurface at `c = λ/(2√p)` is at or outside the outer horizon
(`M² − a² c² ≥ M² − a²`) exactly when `λ² ≤ 4p`. -/
theorem ergo_outside_iff_ramanujan_vendored {p : ℝ} (hp : 0 < p) (lam : ℝ) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * (lam / (2 * Real.sqrt p)) ^ 2 ≥ ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2
      ↔ lam ^ 2 ≤ 4 * p := by
  rw [ergo_sq_eq_vendored hp]
  have ha2 : (Real.sqrt p / 2) ^ 2 = p / 4 := by rw [div_pow, Real.sq_sqrt hp.le]; norm_num
  rw [ha2]
  constructor <;> intro h <;> nlinarith

/-- **At the photon the ergosurfaces meet**: `λ = p + 1` gives `M² − a² c² = 0`. -/
theorem ergo_photon_vendored {p : ℝ} (hp : 0 < p) :
    ((p + 1) / 4) ^ 2 - (Real.sqrt p / 2) ^ 2 * ((p + 1) / (2 * Real.sqrt p)) ^ 2 = 0 := by
  rw [ergo_sq_eq_vendored hp]; ring

/-- **The temperature of a prime's hole**: `κ₊ = (p − 1)/(p (p + 1)) = tanh(touch (p + 1))/p`. -/
theorem surface_gravity_prime {p : ℝ} (hp : 1 < p) :
    kp ((p + 1) / 4) (Real.sqrt p / 2) = (p - 1) / (p * (p + 1)) ∧
      kp ((p + 1) / 4) (Real.sqrt p / 2) = Real.tanh (touch (p + 1)) / p := by
  obtain ⟨h1, h2⟩ := RH.Bootstrap.Kerr.rung_horizons hp
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hp0 : 0 < p := by linarith
  have ha2 : (Real.sqrt p / 2) ^ 2 = p / 4 := by rw [div_pow, hs]; norm_num
  have hk : kp ((p + 1) / 4) (Real.sqrt p / 2) = (p - 1) / (p * (p + 1)) := by
    unfold kp; rw [h1, h2, ha2]; field_simp; ring
  refine ⟨hk, ?_⟩
  rw [hk, touch_eq (by linarith : (2 : ℝ) < p + 1), add_sub_cancel_right, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq,
    Real.cosh_eq, Real.exp_neg]
  have he : Real.exp (Real.log p / 2) = Real.sqrt p := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0]; congr 1; ring
  rw [he]
  have hs0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  generalize Real.sqrt p = s at hs hs0 ⊢
  subst hs
  field_simp

/-- **The extremal hole is cold**: when the horizons meet, `κ₊ = 0`. -/
theorem surface_gravity_extremal {M a : ℝ} (h : rp M a = rm M a) : kp M a = 0 := by
  unfold kp; rw [h, sub_self, zero_div]

/-- **The window temperature is the Hecke value at `2` of `Re s = D/4`**: `rungTemp D = 2√2 cosh(imAngle 2 (D/4))`. -/
theorem rungTemp_eq (D : ℝ) : RH.HorizonWindow.rungTemp D = 2 * Real.sqrt 2 * Real.cosh (imAngle 2 (D / 4)) := by
  unfold RH.HorizonWindow.rungTemp imAngle
  rw [Real.cosh_eq, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : Real.sqrt 2 = Real.exp (Real.log 2 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  push_cast
  rw [hs]
  have key : (2 : ℝ) * Real.exp (Real.log 2 / 2) *
      ((Real.exp ((D / 4 - 1 / 2) * Real.log 2) + Real.exp (-((D / 4 - 1 / 2) * Real.log 2))) / 2)
      = Real.exp (Real.log 2 / 2 + (D / 4 - 1 / 2) * Real.log 2) + Real.exp (Real.log 2 / 2 + -((D / 4 - 1 / 2) * Real.log 2)) := by
    rw [Real.exp_add, Real.exp_add]; ring
  rw [key]
  congr 1 <;> congr 1 <;> ring

/-- **The window is the band at `q = 2`**: for `D > 0`, `2√2 < rungTemp D < 3` exactly when `D ≠ 2` and `D < 4`. -/
theorem rungTemp_in_window_iff {D : ℝ} (hD : 0 < D) :
    (2 * Real.sqrt 2 < RH.HorizonWindow.rungTemp D ∧ RH.HorizonWindow.rungTemp D < 3) ↔ (D ≠ 2 ∧ D < 4) := by
  have h2 : (1 : ℕ) < 2 := by norm_num
  have ht : 2 * Real.sqrt 2 * Real.cosh (touch ((2 : ℕ) + 1 : ℝ)) = 3 := by
    have := touch_equation h2; push_cast at this ⊢; linear_combination 4 * this
  have hs : 0 < 2 * Real.sqrt 2 := by positivity
  have hband := strip_iff_inside_touch h2 (D / 4)
  have hline := line_iff_real_angle_vendored h2 (D / 4)
  have htp : 0 < touch ((2 : ℕ) + 1 : ℝ) := by
    rw [touch_eq_half_log h2]; norm_num; exact Real.log_pos (by norm_num)
  rw [rungTemp_eq]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨fun h => ?_, ?_⟩
    · have : imAngle 2 (D / 4) = 0 := (hline).2 (by rw [h]; norm_num)
      rw [this, Real.cosh_zero, mul_one] at hlo; exact lt_irrefl _ hlo
    · have hc : Real.cosh (imAngle 2 (D / 4)) < Real.cosh (touch ((2 : ℕ) + 1 : ℝ)) := by
        rw [← ht] at hhi; exact lt_of_mul_lt_mul_left hhi hs.le
      rw [Real.cosh_lt_cosh, abs_of_pos htp] at hc
      have := (hband.2 hc).2; linarith
  · rintro ⟨hne, hlt⟩
    refine ⟨?_, ?_⟩
    · have h0 : imAngle 2 (D / 4) ≠ 0 := fun h => hne (by have := (hline).1 h; linarith)
      have : 1 < Real.cosh (imAngle 2 (D / 4)) := Real.one_lt_cosh.2 h0
      nlinarith
    · have hin := hband.1 ⟨by linarith, by linarith⟩
      have hc : Real.cosh (imAngle 2 (D / 4)) < Real.cosh (touch ((2 : ℕ) + 1 : ℝ)) := by
        rw [Real.cosh_lt_cosh, abs_of_pos htp]; exact hin
      rw [← ht]; exact mul_lt_mul_of_pos_left hc hs

end RH.ErgoTemp

#print axioms RH.ErgoTemp.ergo_sq_eq_vendored
#print axioms RH.ErgoTemp.ergo_outside_iff_ramanujan_vendored
#print axioms RH.ErgoTemp.ergo_photon_vendored
#print axioms RH.ErgoTemp.surface_gravity_prime
#print axioms RH.ErgoTemp.surface_gravity_extremal
#print axioms RH.ErgoTemp.rungTemp_eq
#print axioms RH.ErgoTemp.rungTemp_in_window_iff
