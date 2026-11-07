-- VENDORED from intake/raw/plans_2026-11-03/attack_curves/Rung.lean@28098772 (whole file; commit 28098772, E8 rung D=8m multiplier sign): the module laid out at Gate A as Plans.Nov03.Rung, minus the
-- declarations frozen in ['Def_RH_Triangle_Rung'], namespaces {'RH.Plans.RHCurves': 'RH.RHCurves', 'RH.Plans.Horn': 'RH.Horn', 'RH.Plans.HornWick': 'RH.HornWick', 'RH.Plans.SheetSwap': 'RH.SheetSwap', 'RH.Plans.StepanovChase': 'RH.StepanovChase', 'RH.Plans.Screw': 'RH.Screw', 'RH.Plans.Companion': 'RH.Companion', 'RH.Plans.TriangleFamily': 'RH.TriangleFamily', 'RH.Plans.TriangleGeometric': 'RH.TriangleGeometric'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit41. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_Triangle_Rung

/-!
# The Eisenstein multiplier of the rung D = 8m, for every m (attack_curves, 2026-11-03)

For the even unimodular rung `D = 8m` (E8: m = 1, E8 ⊕ E8 and the like: m = 2, Leech: m = 3) the Eisenstein part of the
completed lattice zeta is `Λ(w) = (2π)^{-w} Γ(w) ζ(w) ζ(w - 4m + 1)`, unitary line `Re w = 2m`, `w = 2m + u`.

* `eis_even_form` (complex `u`): `Λ(2m+u) = 2 (-1)^m (2π)^{-4m} cos(πu/2) Γ(2m+u) Γ(2m-u) ζ(2m+u) ζ(2m-u)`,
  manifestly even in `u` (the functional equation `w ↦ 4m - w`), the only `m`-dependence of the sign is `(-1)^m`.
* `eis_multiplier` (`u = i t`): the value is the real number `(-1)^m · 2 (2π)^{-4m} cosh(πt/2) |Γ(2m+it)|² |ζ(2m+it)|²`.
* `eis_multiplier_sign` : `(-1)^m · value > 0` for all real `t`; so the photon-free fold multiplier of the rung has the
  constant sign `(-1)^m` on the whole unitary line, no sign change. m = 1: negative (E8, Lorentzian),
  m = 2: positive (Euclidean), m = 3: negative (Leech): the cascade 8 → 16 → 24 of `fold_test_v2` as ONE identity for all m.
Pure Mathlib; axioms the standard trio.
-/

open Complex

namespace RH.AttackCurves

/-- Complex-`u` form: the Eisenstein multiplier is `cos(πu/2) Γ(2m+u)Γ(2m-u) ζ(2m+u)ζ(2m-u)` up to `2(-1)^m(2π)^{-4m}`. -/
theorem eis_even_form_vendored (m : ℕ) (hm : 1 ≤ m) (u : ℂ) (hs1 : ∀ n : ℕ, (2 * m - u : ℂ) ≠ -n)
    (hs2 : (2 * m - u : ℂ) ≠ 1) :
    (2 * (Real.pi : ℂ)) ^ (-((2 * m + u : ℂ))) * Gamma (2 * m + u) * riemannZeta (2 * m + u)
      * riemannZeta (1 - (2 * m - u))
    = 2 * (-1) ^ m * ((2 * (Real.pi : ℂ)) ^ (4 * m))⁻¹ * Complex.cos (Real.pi * u / 2)
        * Gamma (2 * m + u) * Gamma (2 * m - u) * riemannZeta (2 * m + u) * riemannZeta (2 * m - u) := by
  rw [riemannZeta_one_sub hs1 hs2]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcos : Complex.cos (Real.pi * (2 * m - u) / 2) = (-1) ^ m * Complex.cos (Real.pi * u / 2) := by
    have : (Real.pi : ℂ) * (2 * m - u) / 2 = ((m * Real.pi : ℝ) : ℂ) - Real.pi * u / 2 := by
      push_cast; ring
    rw [this, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi]
    push_cast; ring
  have hpow : (2 * (Real.pi : ℂ)) ^ (-((2 * m + u : ℂ))) * (2 * (Real.pi : ℂ)) ^ (-(2 * m - u : ℂ))
      = ((2 * (Real.pi : ℂ)) ^ (4 * m))⁻¹ := by
    rw [← Complex.cpow_add _ _ hpi]
    have : -((2 * m + u : ℂ)) + -(2 * m - u : ℂ) = -((4 * m : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.cpow_neg, Complex.cpow_natCast]
  rw [hcos]
  calc (2 * (Real.pi : ℂ)) ^ (-((2 * m + u : ℂ))) * Gamma (2 * m + u) * riemannZeta (2 * m + u) *
        (2 * (2 * (Real.pi : ℂ)) ^ (-(2 * m - u : ℂ)) * Gamma (2 * m - u) *
          ((-1) ^ m * Complex.cos (Real.pi * u / 2)) * riemannZeta (2 * m - u))
      = 2 * (-1) ^ m * Complex.cos (Real.pi * u / 2) *
        ((2 * (Real.pi : ℂ)) ^ (-((2 * m + u : ℂ))) * (2 * (Real.pi : ℂ)) ^ (-(2 * m - u : ℂ))) *
        Gamma (2 * m + u) * Gamma (2 * m - u) * riemannZeta (2 * m + u) * riemannZeta (2 * m - u) := by
        ring
    _ = _ := by rw [hpow]; ring

/-- On the unitary line `u = i t` the multiplier is a real number with the sign `(-1)^m`. -/
theorem eis_multiplier_vendored (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    (2 * (Real.pi : ℂ)) ^ (-((2 * m + t * I : ℂ))) * Gamma (2 * m + t * I) * riemannZeta (2 * m + t * I)
      * riemannZeta (1 - (2 * m - t * I))
    = (((-1 : ℝ) ^ m * 2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
        * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2 : ℝ) : ℂ) := by
  set sp : ℂ := 2 * m + t * I with hsp
  set sm : ℂ := 2 * m - t * I with hsm
  have hconj : (starRingEnd ℂ) sp = sm := by
    apply Complex.ext <;> simp [hsp, hsm]
  have hre : sm.re = 2 * m := by rw [hsm]; simp
  have hs1 : ∀ n : ℕ, sm ≠ -n := by
    intro n h; have := congrArg Complex.re h; rw [hre] at this; simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hs2 : sm ≠ 1 := by
    intro h; have := congrArg Complex.re h; rw [hre] at this; simp at this
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [riemannZeta_one_sub hs1 hs2]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcos : Complex.cos (Real.pi * sm / 2) = (((-1:ℝ)^m * Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) := by
    have : (Real.pi : ℂ) * sm / 2 = ((m * Real.pi : ℝ) : ℂ) - ((Real.pi * t / 2 : ℝ) : ℂ) * I := by
      rw [hsm]; push_cast; ring
    rw [this, Complex.cos_sub, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_nat_mul_pi,
      Real.sin_nat_mul_pi, Complex.cos_mul_I]
    push_cast; simp
  have hpow : (2 * (Real.pi : ℂ)) ^ (-sp) * (2 * (Real.pi : ℂ)) ^ (-sm)
      = (((2 * Real.pi) ^ (4 * m))⁻¹ : ℝ) := by
    rw [← Complex.cpow_add _ _ hpi]
    have : -sp + -sm = -((4 * m : ℕ) : ℂ) := by rw [hsp, hsm]; push_cast; ring
    rw [this, Complex.cpow_neg, Complex.cpow_natCast]; push_cast; rfl
  have hG : Gamma sp * Gamma sm = ((‖Gamma sp‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hconj, Complex.Gamma_conj, Complex.mul_conj, Complex.sq_norm]
  have hZ : riemannZeta sp * riemannZeta sm = ((‖riemannZeta sp‖ ^ 2 : ℝ) : ℂ) := by
    rw [← hconj, riemannZeta_conj, Complex.mul_conj, Complex.sq_norm]
  rw [hcos]
  calc (2 * (Real.pi : ℂ)) ^ (-sp) * Gamma sp * riemannZeta sp *
        (2 * (2 * (Real.pi : ℂ)) ^ (-sm) * Gamma sm * (((-1:ℝ)^m * Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) * riemannZeta sm)
      = 2 * (((-1:ℝ)^m * Real.cosh (Real.pi * t / 2) : ℝ) : ℂ) *
        ((2 * (Real.pi : ℂ)) ^ (-sp) * (2 * (Real.pi : ℂ)) ^ (-sm)) * (Gamma sp * Gamma sm) *
        (riemannZeta sp * riemannZeta sm) := by ring
    _ = _ := by rw [hpow, hG, hZ]; push_cast; ring




/-- No sign change on the whole unitary line: `(-1)^m · eisMult m t > 0`. -/
theorem eis_multiplier_sign_vendored (m : ℕ) (hm : 1 ≤ m) (t : ℝ) : 0 < (-1 : ℝ) ^ m * eisMult m t := by
  have hre : (1:ℝ) < (2 * (m:ℂ) + t * I).re := by
    simp; have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have hG : Gamma (2 * m + t * I) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hZ : riemannZeta (2 * m + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
  have h1 : 0 < ‖Gamma (2 * m + t * I)‖ := norm_pos_iff.2 hG
  have h2 : 0 < ‖riemannZeta (2 * m + t * I)‖ := norm_pos_iff.2 hZ
  have h3 : 0 < Real.cosh (Real.pi * t / 2) := Real.cosh_pos _
  have h4 : 0 < ((2 * Real.pi) ^ (4 * m))⁻¹ := by positivity
  have e : (-1 : ℝ) ^ m * eisMult m t =
      2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
        * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2 := by
    unfold eisMult
    have : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * 2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
          * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2)
        = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * (2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2)
          * ‖Gamma (2 * m + t * I)‖ ^ 2 * ‖riemannZeta (2 * m + t * I)‖ ^ 2) := by ring
      _ = _ := by rw [this]; ring
  rw [e]; positivity

end RH.AttackCurves
