-- MOVED from intake/raw/plans_2026-11-21/kerr_factor/KerrFactor.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov16.Bootstrap

/-!
# KerrFactor: a prime's Euler factor on the critical line is its Kerr hole

Tom, 2026-11-21: "its 1 its the kerr hole at the end.. the two edge of a cricle the prime sit at 1/2 the center its the
definition of 1".

The Kerr hole of the prime `p` (`RH.Bootstrap.Kerr`): `M = (p + 1)/4`, `a = √p/2`, horizons `r₊ = p/2`, `r₋ = ½`.

* `prime_sits_at_half`: its inner horizon is `½` for every prime.
* `horizons_circle`: the two horizons are the two ends of a diameter of the circle of centre `M` and radius `(p − 1)/4`.
* `horizons_norm_product`: normalised by the spin, `(r₊/a)(r₋/a) = 1`.
* `euler_factor_normSq`: on the critical line, a prime's Euler factor `1 − u/√p` (`u = χ(p) p^{−it}`, `|u| = 1`) has
  `|1 − u/√p|² = (4/p)(M − a Re u)`: the Kerr denominator `M − a cos θ` of `RH.Bootstrap.Kerr.euler_term_kerr`.
* `euler_factor_ge`: `|1 − u/√p|² ≥ (√p − 1)²/p > 0`: the hole is below extremality (`a < M`), so no factor vanishes.

On the proof path: the Kerr reading of each Euler factor of the deep RH door (`drh_challenge/DRHDoors.lean`). Each factor is
bounded away from 0; the open node `exists_ne_zero_limit` is about the limit of the product of infinitely many of them, which
this does not settle.
-/

set_option autoImplicit false

namespace RH.KerrFactor

open RH.KerrComplexTime

/-- **The prime sits at `½`.** The inner horizon of the prime's Kerr hole is `½`. -/
theorem prime_sits_at_half {p : ℝ} (hp : 1 < p) : rm ((p + 1) / 4) (Real.sqrt p / 2) = 1 / 2 :=
  (RH.Bootstrap.Kerr.rung_horizons hp).2

/-- **The two edges of a circle.** The horizons are `M ± (p − 1)/4`: the ends of a diameter of the circle of centre `M`. -/
theorem horizons_circle {p : ℝ} (hp : 1 < p) :
    rp ((p + 1) / 4) (Real.sqrt p / 2) = (p + 1) / 4 + (p - 1) / 4 ∧
      rm ((p + 1) / 4) (Real.sqrt p / 2) = (p + 1) / 4 - (p - 1) / 4 := by
  unfold rp rm
  rw [RH.Bootstrap.Kerr.rung_D hp]
  exact ⟨rfl, rfl⟩

/-- **The definition of `1`.** Normalised by the spin, the horizons multiply to `1`. -/
theorem horizons_norm_product {p : ℝ} (hp : 1 < p) :
    rp ((p + 1) / 4) (Real.sqrt p / 2) / (Real.sqrt p / 2) * (rm ((p + 1) / 4) (Real.sqrt p / 2) / (Real.sqrt p / 2)) = 1 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hpos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  rw [(RH.Bootstrap.Kerr.rung_horizons hp).1, (RH.Bootstrap.Kerr.rung_horizons hp).2]
  field_simp
  nlinarith [hs]

/-- **The Euler factor on the critical line is the Kerr denominator.** For `|u| = 1`,
`|1 − u/√p|² = (4/p)((p + 1)/4 − (√p/2) Re u)`. -/
theorem euler_factor_normSq {p : ℝ} (hp : 0 < p) (u : ℂ) (hu : ‖u‖ = 1) :
    Complex.normSq (1 - u / (Real.sqrt p : ℂ)) = 4 / p * ((p + 1) / 4 - Real.sqrt p / 2 * u.re) := by
  have hn : u.re ^ 2 + u.im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq u
    rw [hu, Complex.normSq_apply] at this; nlinarith [this]
  obtain ⟨s, hs0, rfl⟩ : ∃ s : ℝ, 0 < s ∧ p = s ^ 2 :=
    ⟨Real.sqrt p, Real.sqrt_pos.mpr hp, (Real.sq_sqrt hp.le).symm⟩
  rw [Real.sqrt_sq hs0.le, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.one_re, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.sub_im, Complex.one_im, Complex.div_im, Complex.normSq_ofReal]
  field_simp
  linear_combination (2 * s ^ 2) * hn

/-- **No factor vanishes: the hole is below extremality.** `|1 − u/√p|² ≥ (√p − 1)²/p`. -/
theorem euler_factor_ge {p : ℝ} (hp : 1 < p) (u : ℂ) (hu : ‖u‖ = 1) :
    (Real.sqrt p - 1) ^ 2 / p ≤ Complex.normSq (1 - u / (Real.sqrt p : ℂ)) := by
  rw [euler_factor_normSq (by linarith) u hu]
  have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt (by linarith)
  have hre : u.re ≤ 1 := by
    have := Complex.re_le_norm u; rw [hu] at this; exact this
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hp0 : 0 < p := by linarith
  have key : (Real.sqrt p - 1) ^ 2 ≤ 4 * ((p + 1) / 4 - Real.sqrt p / 2 * u.re) := by
    nlinarith [mul_le_mul_of_nonneg_left hre hs.le, hs2]
  calc (Real.sqrt p - 1) ^ 2 / p ≤ 4 * ((p + 1) / 4 - Real.sqrt p / 2 * u.re) / p :=
        div_le_div_of_nonneg_right key hp0.le
    _ = 4 / p * ((p + 1) / 4 - Real.sqrt p / 2 * u.re) := by ring

end RH.KerrFactor
