import YMCentre.Toy2D.AngleSeries

/-!
# Angle recursion and `cHat` (`YMCentre/Toy2D/BesselAngle.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §2.2.

* `J_recursion` (integration by parts, valid for EVERY real `β`):
  `(k+1) J_{k+1} = (β/2)(J_k − J_{k+2})`  (`k J_k = (β/2)(J_{k−1} − J_{k+1})`, shifted to avoid `ℕ`
  subtraction). Boundary terms vanish because `sin((k+1)π) = sin 0 = 0`.
* `cHat` is PATH_PLAN §4 T3's definition verbatim. With the Weyl density `(2/π) sin²θ` it is
  `E_ν[χ_k]/d_k`, `d_k = k+1` (the `1/d_j` note is correct: `calib_toy2d_v3` check B, rel. error
  `1.6e-45`). `cHat_eq`: `cHat β k = J_{k+1}/J_1` for `β > 0` (`= I_{k+1}(β)/I_1(β)`).
Indexing: `k` is the doubled spin. PATH_PLAN's adjoint `ĉ_{j=1}` is `cHat β 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open Real intervalIntegral MeasureTheory

/-- `sin θ sin((k+1)θ) = (cos kθ − cos (k+2)θ)/2`. -/
lemma sin_mul_sin_succ (k : ℕ) (θ : ℝ) :
    Real.sin θ * Real.sin (((k : ℝ) + 1) * θ) =
      (Real.cos ((k : ℝ) * θ) - Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2 := by
  have h1 : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
      Real.cos (((k : ℝ) + 1) * θ) * Real.cos θ - Real.sin (((k : ℝ) + 1) * θ) * Real.sin θ := by
    rw [← Real.cos_add]; congr 1; push_cast; ring
  have h2 : Real.cos ((k : ℝ) * θ) =
      Real.cos (((k : ℝ) + 1) * θ) * Real.cos θ + Real.sin (((k : ℝ) + 1) * θ) * Real.sin θ := by
    rw [← Real.cos_sub]; congr 1; ring
  rw [h1, h2]; ring

/-- Weighted sine integral `∫₀^π e^{β cos θ} sin θ sin((k+1)θ) dθ` (numerator of `cHat`). -/
def Sw (β : ℝ) (k : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, Real.exp (β * Real.cos θ) * Real.sin θ * Real.sin (((k : ℝ) + 1) * θ)

private lemma cont_exp_cos (β : ℝ) : Continuous fun θ : ℝ => Real.exp (β * Real.cos θ) :=
  Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)

private lemma iiE (β k : ℝ) :
    IntervalIntegrable (fun θ : ℝ => Real.exp (β * Real.cos θ) * Real.cos (k * θ)) volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ => Real.exp (β * Real.cos θ) * Real.cos (k * θ)).intervalIntegrable
    _ _

lemma Sw_eq (β : ℝ) (k : ℕ) : Sw β k = (J β k - J β (k + 2)) / 2 := by
  unfold Sw J
  have h : ∀ θ : ℝ, Real.exp (β * Real.cos θ) * Real.sin θ * Real.sin (((k : ℝ) + 1) * θ) =
      (Real.exp (β * Real.cos θ) * Real.cos ((k : ℝ) * θ) -
        Real.exp (β * Real.cos θ) * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2 := by
    intro θ; rw [mul_assoc, sin_mul_sin_succ]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (iiE β k) (iiE β ((k + 2 : ℕ) : ℝ))]

/-- **IBP recursion** (all `β`): `(k+1) J_{k+1} = (β/2)(J_k − J_{k+2})`. -/
theorem J_recursion (β : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * J β (k + 1) = β / 2 * (J β k - J β (k + 2)) := by
  set c : ℝ := (k : ℝ) + 1 with hc
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun θ => Real.exp (β * Real.cos θ))
      (Real.exp (β * Real.cos x) * (β * -Real.sin x)) x :=
    fun x _ => ((Real.hasDerivAt_cos x).const_mul β).exp
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun θ => Real.sin (c * θ))
      (Real.cos (c * x) * c) x := by
    intro x _
    simpa using ((hasDerivAt_id x).const_mul c).sin
  have hu' : Continuous fun x : ℝ => Real.exp (β * Real.cos x) * (β * -Real.sin x) :=
    (cont_exp_cos β).mul (continuous_const.mul Real.continuous_sin.neg)
  have hv' : Continuous fun x : ℝ => Real.cos (c * x) * c := (cont_cos_mul c).mul continuous_const
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  have hsπ : Real.sin (c * π) = 0 := by
    rw [hc, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring]; exact Real.sin_nat_mul_pi _
  rw [hsπ, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_zero, zero_sub] at ibp
  -- ibp : ∫ e^{βcos} (cos(cθ) c) = −∫ e^{βcos}(β(−sin θ)) sin(cθ) = β · Sw β k
  have hL : ∫ x in (0 : ℝ)..π, Real.exp (β * Real.cos x) * (Real.cos (c * x) * c) =
      c * J β (k + 1) := by
    unfold J
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; push_cast; rw [hc]; ring
  have hR : ∫ x in (0 : ℝ)..π, Real.exp (β * Real.cos x) * (β * -Real.sin x) * Real.sin (c * x) =
      -(β * Sw β k) := by
    unfold Sw
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext x; rw [hc]; ring
  rw [hL, hR, neg_neg] at ibp
  rw [ibp, Sw_eq]; ring

/-- PATH_PLAN §4 T3 `cHat`, verbatim (`k` = doubled spin, `d_k = k + 1`). -/
def cHat (β : ℝ) (k : ℕ) : ℝ :=
  (∫ θ in (0)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ * Real.sin ((k + 1) * θ)) /
  ((k + 1) * ∫ θ in (0)..Real.pi, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2)

lemma Sw_eq_J {β : ℝ} (hβ : β ≠ 0) (k : ℕ) : Sw β k = ((k : ℝ) + 1) / β * J β (k + 1) := by
  have h := J_recursion β k
  rw [Sw_eq]; field_simp; linarith

/-- `J_k − J_{k+2} = (2(k+1)/β) J_{k+1}`. -/
lemma J_sub_two {β : ℝ} (hβ : β ≠ 0) (k : ℕ) :
    J β k - J β (k + 2) = 2 * ((k : ℝ) + 1) / β * J β (k + 1) := by
  have h := J_recursion β k
  field_simp; linarith

theorem cHat_eq {β : ℝ} (hβ : 0 < β) (k : ℕ) : cHat β k = J β (k + 1) / J β 1 := by
  have hnum : (∫ θ in (0 : ℝ)..π, Real.exp (β * Real.cos θ) * Real.sin θ *
      Real.sin (((k : ℝ) + 1) * θ)) = Sw β k := rfl
  have hden : (∫ θ in (0 : ℝ)..π, Real.exp (β * Real.cos θ) * Real.sin θ ^ 2) = Sw β 0 := by
    unfold Sw; congr 1; ext θ; simp [sq, mul_assoc]
  rw [cHat, hnum, hden, Sw_eq_J hβ.ne', Sw_eq_J hβ.ne']
  have h1 := (J_pos hβ 1).ne'
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem cHat_zero {β : ℝ} (hβ : 0 < β) : cHat β 0 = 1 := by
  rw [cHat_eq hβ]; exact div_self (J_pos hβ 1).ne'

theorem cHat_pos {β : ℝ} (hβ : 0 < β) (k : ℕ) : 0 < cHat β k := by
  rw [cHat_eq hβ]; exact div_pos (J_pos hβ _) (J_pos hβ 1)

end YMCentre.Toy2D
