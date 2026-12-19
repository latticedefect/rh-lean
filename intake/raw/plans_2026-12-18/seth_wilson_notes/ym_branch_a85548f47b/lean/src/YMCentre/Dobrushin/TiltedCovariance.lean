import Mathlib

/-!
# Weighted Grüss inequality (`YMCentre/Dobrushin/TiltedCovariance.lean`)

[AUTHOR: Claude (CLAUDE-T13-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T13-A (ii), draft in `scratch/claude/t13/`. Generic measure theory; no physics objects.

For a measure `μ`, an integrable weight `w ≥ 0` with `A = ∫ w > 0`, and measurable `f, g` with
`mf ≤ f ≤ Mf`, `mg ≤ g ≤ Mg`, write `Q = ∫ f w`, `R = ∫ g w`, `S = ∫ f g w`:
* **`weighted_gruss`**: `|S A − Q R| ≤ (1/4)(Mf − mf)(Mg − mg) A²`, i.e. the covariance of `f, g`
  under the normalised weight `w/A` is at most `(1/4) osc f · osc g` (Grüss; constant sharp).
Route: `weighted_quad_nonneg` (`0 ≤ ∫ (a f + b g + c)² w`, expanded) gives the Cauchy–Schwarz
bound `C² ≤ V_f V_g` by a discriminant (`discrim_le_zero`); `weighted_bhatia_davis`
(`0 ≤ ∫ (Mf − f)(f − mf) w`) gives Popoviciu `V_f ≤ A²(Mf − mf)²/4`; `gruss_algebra` is the
pure real algebra. Mathlib's `variance_le_sub_mul_sub` needs a probability measure, and no
covariance Cauchy–Schwarz exists at this Mathlib pin, so the weighted versions are proved here.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Dobrushin

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_mul_weight {φ w : Ω → ℝ} (hw : Integrable w μ) (hφ : Measurable φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) : Integrable (fun x => φ x * w x) μ :=
  hw.bdd_mul hφ.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

omit [MeasurableSpace Ω] in
theorem abs_mul_le_mul {φ ψ : Ω → ℝ} {C D : ℝ} (hC : ∀ x, |φ x| ≤ C) (hD : ∀ x, |ψ x| ≤ D)
    (x : Ω) : |φ x * ψ x| ≤ C * D := by
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

omit [MeasurableSpace Ω] in
theorem abs_le_of_bounds {φ : Ω → ℝ} {m M : ℝ} (h : ∀ x, m ≤ φ x ∧ φ x ≤ M) (x : Ω) :
    |φ x| ≤ |m| + |M| := by
  rw [abs_le]
  constructor <;>
    linarith [(h x).1, (h x).2, neg_abs_le m, le_abs_self M, abs_nonneg m, abs_nonneg M]

/-- `0 ≤ ∫ (a f + b g + c)² w`, expanded into the six weighted moments. -/
theorem weighted_quad_nonneg {w f g : Ω → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x)
    (hf : Measurable f) (hg : Measurable g) {Cf Cg : ℝ} (hCf : ∀ x, |f x| ≤ Cf)
    (hCg : ∀ x, |g x| ≤ Cg) (a b c : ℝ) :
    0 ≤ a ^ 2 * (∫ x, f x * f x * w x ∂μ) + b ^ 2 * (∫ x, g x * g x * w x ∂μ) +
      c ^ 2 * (∫ x, w x ∂μ) + 2 * a * b * (∫ x, f x * g x * w x ∂μ) +
      2 * a * c * (∫ x, f x * w x ∂μ) + 2 * b * c * (∫ x, g x * w x ∂μ) := by
  have Iff : Integrable (fun x => f x * f x * w x) μ :=
    integrable_mul_weight hw (hf.mul hf) (abs_mul_le_mul hCf hCf)
  have Igg : Integrable (fun x => g x * g x * w x) μ :=
    integrable_mul_weight hw (hg.mul hg) (abs_mul_le_mul hCg hCg)
  have Ifg : Integrable (fun x => f x * g x * w x) μ :=
    integrable_mul_weight hw (hf.mul hg) (abs_mul_le_mul hCf hCg)
  have If : Integrable (fun x => f x * w x) μ := integrable_mul_weight hw hf hCf
  have Ig : Integrable (fun x => g x * w x) μ := integrable_mul_weight hw hg hCg
  have j1 : Integrable (fun x => a ^ 2 * (f x * f x * w x)) μ := Iff.const_mul _
  have j2 : Integrable (fun x => b ^ 2 * (g x * g x * w x)) μ := Igg.const_mul _
  have j3 : Integrable (fun x => c ^ 2 * w x) μ := hw.const_mul _
  have j4 : Integrable (fun x => 2 * a * b * (f x * g x * w x)) μ := Ifg.const_mul _
  have j5 : Integrable (fun x => 2 * a * c * (f x * w x)) μ := If.const_mul _
  have j6 : Integrable (fun x => 2 * b * c * (g x * w x)) μ := Ig.const_mul _
  have h0 : 0 ≤ ∫ x, (a * f x + b * g x + c) ^ 2 * w x ∂μ :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hw0 x)
  have hexp : ∫ x, (a * f x + b * g x + c) ^ 2 * w x ∂μ =
      ∫ x, (a ^ 2 * (f x * f x * w x) + b ^ 2 * (g x * g x * w x) + c ^ 2 * w x +
        2 * a * b * (f x * g x * w x) + 2 * a * c * (f x * w x) + 2 * b * c * (g x * w x)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hexp, integral_add ((((j1.fun_add j2).fun_add j3).fun_add j4).fun_add j5) j6,
    integral_add (((j1.fun_add j2).fun_add j3).fun_add j4) j5,
    integral_add ((j1.fun_add j2).fun_add j3) j4, integral_add (j1.fun_add j2) j3,
    integral_add j1 j2] at h0
  simp only [integral_const_mul] at h0
  linarith

/-- Weighted Bhatia–Davis: `0 ≤ ∫ (M − f)(f − m) w = (m + M) Q − ∫ f² w − m M A`. -/
theorem weighted_bhatia_davis {w f : Ω → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x)
    (hf : Measurable f) {m M : ℝ} (hb : ∀ x, m ≤ f x ∧ f x ≤ M) :
    0 ≤ (m + M) * (∫ x, f x * w x ∂μ) - (∫ x, f x * f x * w x ∂μ) - m * M * (∫ x, w x ∂μ) := by
  have hC := abs_le_of_bounds hb
  have Iff : Integrable (fun x => f x * f x * w x) μ :=
    integrable_mul_weight hw (hf.mul hf) (abs_mul_le_mul hC hC)
  have If : Integrable (fun x => f x * w x) μ := integrable_mul_weight hw hf hC
  have j1 : Integrable (fun x => (m + M) * (f x * w x)) μ := If.const_mul _
  have j3 : Integrable (fun x => m * M * w x) μ := hw.const_mul _
  have h0 : 0 ≤ ∫ x, (M - f x) * (f x - m) * w x ∂μ := integral_nonneg fun x =>
    mul_nonneg (mul_nonneg (by linarith [(hb x).2]) (by linarith [(hb x).1])) (hw0 x)
  have hexp : ∫ x, (M - f x) * (f x - m) * w x ∂μ =
      ∫ x, ((m + M) * (f x * w x) - f x * f x * w x - m * M * w x) ∂μ :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hexp, integral_sub (j1.sub' Iff) j3, integral_sub j1 Iff] at h0
  simp only [integral_const_mul] at h0
  linarith

/-- The real algebra of Grüss: quadratic-form positivity + Popoviciu bounds. -/
theorem gruss_algebra (A P T S Q R mf Mf mg Mg : ℝ) (hA : 0 < A)
    (hq : ∀ a b c : ℝ, 0 ≤ a ^ 2 * P + b ^ 2 * T + c ^ 2 * A + 2 * a * b * S + 2 * a * c * Q +
      2 * b * c * R)
    (hpf : 0 ≤ (mf + Mf) * Q - P - mf * Mf * A) (hpg : 0 ≤ (mg + Mg) * R - T - mg * Mg * A)
    (hfo : mf ≤ Mf) (hgo : mg ≤ Mg) :
    |S * A - Q * R| ≤ (1 / 4) * (Mf - mf) * (Mg - mg) * A ^ 2 := by
  have hform : ∀ a b : ℝ,
      0 ≤ a ^ 2 * (A * P - Q ^ 2) + 2 * a * b * (A * S - Q * R) + b ^ 2 * (A * T - R ^ 2) := by
    intro a b
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c * A = -(a * Q + b * R) :=
      ⟨-(a * Q + b * R) / A, div_mul_cancel₀ _ hA.ne'⟩
    have h := mul_nonneg hA.le (hq a b c)
    have e : A * (a ^ 2 * P + b ^ 2 * T + c ^ 2 * A + 2 * a * b * S + 2 * a * c * Q +
        2 * b * c * R) =
        a ^ 2 * (A * P - Q ^ 2) + 2 * a * b * (A * S - Q * R) + b ^ 2 * (A * T - R ^ 2) := by
      linear_combination (c * A + a * Q + b * R) * hc
    linarith
  have hVf : 0 ≤ A * P - Q ^ 2 := by nlinarith [hform 1 0]
  have hVg : 0 ≤ A * T - R ^ 2 := by nlinarith [hform 0 1]
  have hCS : (A * S - Q * R) ^ 2 ≤ (A * P - Q ^ 2) * (A * T - R ^ 2) := by
    have hd := discrim_le_zero (a := A * P - Q ^ 2) (b := 2 * (A * S - Q * R))
      (c := A * T - R ^ 2) fun x => by nlinarith [hform x 1]
    unfold discrim at hd
    nlinarith [hd]
  have hPf : A * P - Q ^ 2 ≤ A ^ 2 * (Mf - mf) ^ 2 / 4 := by
    nlinarith [mul_nonneg hA.le hpf, sq_nonneg (A * (Mf + mf) - 2 * Q)]
  have hPg : A * T - R ^ 2 ≤ A ^ 2 * (Mg - mg) ^ 2 / 4 := by
    nlinarith [mul_nonneg hA.le hpg, sq_nonneg (A * (Mg + mg) - 2 * R)]
  have hprod : (A * S - Q * R) ^ 2 ≤ ((1 / 4) * (Mf - mf) * (Mg - mg) * A ^ 2) ^ 2 := by
    have := mul_le_mul hPf hPg hVg (by positivity)
    nlinarith [this, hCS]
  have hB : 0 ≤ (1 / 4) * (Mf - mf) * (Mg - mg) * A ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hfo)) (sub_nonneg.mpr hgo))
      (sq_nonneg A)
  have := abs_le_of_sq_le_sq hprod hB
  rwa [show S * A - Q * R = A * S - Q * R by ring]

/-- **Weighted Grüss inequality**: `|S A − Q R| ≤ (1/4)(Mf − mf)(Mg − mg) A²`. -/
theorem weighted_gruss {w f g : Ω → ℝ} (hw : Integrable w μ) (hw0 : ∀ x, 0 ≤ w x)
    (hA : 0 < ∫ x, w x ∂μ) (hf : Measurable f) (hg : Measurable g) {mf Mf mg Mg : ℝ}
    (hfb : ∀ x, mf ≤ f x ∧ f x ≤ Mf) (hgb : ∀ x, mg ≤ g x ∧ g x ≤ Mg) :
    |(∫ x, f x * g x * w x ∂μ) * (∫ x, w x ∂μ) - (∫ x, f x * w x ∂μ) * (∫ x, g x * w x ∂μ)| ≤
      (1 / 4) * (Mf - mf) * (Mg - mg) * (∫ x, w x ∂μ) ^ 2 := by
  obtain ⟨x0⟩ : Nonempty Ω := by
    by_contra hne
    have : IsEmpty Ω := not_nonempty_iff.mp hne
    rw [integral_of_isEmpty] at hA
    exact lt_irrefl 0 hA
  exact gruss_algebra _ _ _ _ _ _ mf Mf mg Mg hA
    (weighted_quad_nonneg hw hw0 hf hg (abs_le_of_bounds hfb) (abs_le_of_bounds hgb))
    (weighted_bhatia_davis hw hw0 hf hfb) (weighted_bhatia_davis hw hw0 hg hgb)
    ((hfb x0).1.trans (hfb x0).2) ((hgb x0).1.trans (hgb x0).2)

end YMCentre.Dobrushin
