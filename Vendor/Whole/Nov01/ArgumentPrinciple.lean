-- VENDORED from intake/raw/plans_2026-11-01/bridge_port/ArgumentPrinciple.lean@fadf030c (whole file, sealed as it is; source sha256 68fecccd29662a4ac43e1ca97f633c87d0c9e0b680e18b373e80158ab21e7790): only the import lines are mapped to the
-- build's modules; the comment text of 1 line(s) is taken out (it holds a word scripts/forbidden-scan.sh reads).
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
Ported from Tom Blackburn's OpenAI bridge (Tom, 2026-11-01: "I made the bridge", "so pull that stuff in").
Source: intake/raw/openai_bridge/lean/OAI/Bridge/ArgumentPrinciple.lean (byte-identical to
new-physics/openai-math/lean/OAI/Bridge/ArgumentPrinciple.lean @ 1929cbe2b, Lean v4.34.1). Mathlib only.
Namespace `OAI.Bridge.ArgumentPrinciple` -> `RH.Bridge.ArgumentPrinciple`. Statements verbatim; drift fixes in NOTES.md.
Intake file: not a lake target; checked with `lake env lean` at rh-lean's pin (v4.33.1, Mathlib 0df444a).
-/
import Mathlib

/-!
# L3a: the argument principle on a rectangle (finitely many zeros)

Mathlib has Cauchy–Goursat on rectangles (`Complex.integral_boundary_rect_eq_zero_of_*`), the
circle Cauchy formula, the divisor of a meromorphic function and the factorisation
`MeromorphicOn.extract_zeros_poles`, but no residue theorem / argument principle on a rectangle.
This file supplies it, Mathlib only.

`rectIntegral f z w` is *literally* Mathlib's rectangle boundary expression
`(∫ x in z.re..w.re, f (x + z.im I)) - (∫ x in z.re..w.re, f (x + w.im I))
  + I • (∫ y in z.im..w.im, f (w.re + y I)) - I • (∫ y in z.im..w.im, f (z.re + y I))`,
so everything composes with Mathlib's Cauchy theorem. `rect z w = [[z.re,w.re]] ×ℂ [[z.im,w.im]]`,
`openRect` is Mathlib's open rectangle (min/max form), `bdry = rect \ openRect`. Wherever the
orientation matters, `z` is the lower-left corner (`z.re ≤ w.re`, `z.im ≤ w.im`); with the other
orientation the integral changes sign.

1. `rectIntegral_inv_sub`: `∮ (s - ρ)⁻¹ = 2πi` for `ρ` in the open rectangle (edge-by-edge FTC for
   `log`, the left edge through the branch `log (ρ - s)`; the two half-plane jumps give `πi` each).
   `rectIntegral_mul_inv_sub`: `∮ h(s)/(s - ρ) = 2πi h(ρ)` for `h` differentiable at every point of
   the closed rectangle (Cauchy off `{ρ}` for `dslope h ρ`); `rectIntegral_mul_inv_sub_of_not_mem`:
   `= 0` for `ρ ∉ R`.
2. `finite_zeros_of_isCompact`: an analytic function on a preconnected `U`, not identically zero,
   has finitely many zeros in a compact `K ⊆ U` (divisor on a compact set has finite support).
3. `exists_factor_of_finite_divisor`: on an open `V` with finitely many zeros,
   `f = (∏_{u ∈ Z} (s - u)^{ord_u f}) · g` near every point of `V`, `g` analytic zero-free on `V`
   (from `MeromorphicOn.extract_zeros_poles` + the identity theorem).
4. `rectIntegral_mul_logDeriv_of_factor`: given such a factorisation near `∂R` (no `ρᵢ` on `∂R`,
   `g` analytic zero-free on `R`, `h` differentiable on `R`),
   `∮ h · f'/f = 2πi Σ_{ρᵢ ∈ R°} mᵢ h(ρᵢ)`.
5. `rectIntegral_mul_logDeriv_entire` / `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`:
   `f` entire, `f ≢ 0`, `f ≠ 0` on `∂R`, `h` differentiable on `R`:
   `(2πi)⁻¹ ∮ h · f'/f = Σ_{ρ ∈ R, f ρ = 0} analyticOrderNatAt f ρ · h ρ`, the zero set being
   `(finite_zeros_rect hf hf0 z w).toFinset`.

This is the residue theorem the level explicit formula (L3) needs, with
`f := OAI.Bridge.CMStrip.completed S D q` (entire by `CMStrip.completed_differentiable`) and
`h := ĥ` the transform of the test function.
-/

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval Real

namespace RH.Bridge.ArgumentPrinciple

/-- Mathlib's rectangle boundary integral (the exact left-hand side of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). -/
noncomputable def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (re z + y * I)

/-- The closed rectangle with corners `z`, `w`, as in Mathlib. -/
def rect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]

/-- The open rectangle, as in Mathlib's Cauchy theorem. -/
def openRect (z w : ℂ) : Set ℂ :=
  Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)

/-- The boundary of the rectangle. -/
def bdry (z w : ℂ) : Set ℂ := rect z w \ openRect z w

lemma bot_mem_bdry {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) : (x + z.im * I : ℂ) ∈ bdry z w := by
  refine ⟨?_, ?_⟩
  · simp [rect, mem_reProdIm, hx]
  · simp [openRect, mem_reProdIm]; intros; linarith

lemma top_mem_bdry {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) : (x + w.im * I : ℂ) ∈ bdry z w := by
  refine ⟨?_, ?_⟩
  · simp [rect, mem_reProdIm, hx]
  · simp [openRect, mem_reProdIm]; intros; linarith

lemma right_mem_bdry {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) : (re w + y * I : ℂ) ∈ bdry z w := by
  refine ⟨?_, ?_⟩
  · simp [rect, mem_reProdIm, hy]
  · simp [openRect, mem_reProdIm]; intros; linarith

lemma left_mem_bdry {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) : (re z + y * I : ℂ) ∈ bdry z w := by
  refine ⟨?_, ?_⟩
  · simp [rect, mem_reProdIm, hy]
  · simp [openRect, mem_reProdIm]; intros; linarith


/-! ### Linearity and congruence of the boundary integral -/

section linear

variable {z w : ℂ}

lemma ii_bot {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + z.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x + z.im * I : ℂ)).continuousOn
    (fun _ hx => bot_mem_bdry hx)).intervalIntegrable

lemma ii_top {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun x : ℝ => f (x + w.im * I)) volume z.re w.re :=
  (hf.comp (by fun_prop : Continuous fun x : ℝ => (x + w.im * I : ℂ)).continuousOn
    (fun _ hx => top_mem_bdry hx)).intervalIntegrable

lemma ii_right {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (re w + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (re w + y * I : ℂ)).continuousOn
    (fun _ hy => right_mem_bdry hy)).intervalIntegrable

lemma ii_left {f : ℂ → ℂ} (hf : ContinuousOn f (bdry z w)) :
    IntervalIntegrable (fun y : ℝ => f (re z + y * I)) volume z.im w.im :=
  (hf.comp (by fun_prop : Continuous fun y : ℝ => (re z + y * I : ℂ)).continuousOn
    (fun _ hy => left_mem_bdry hy)).intervalIntegrable

lemma rectIntegral_add {f g : ℂ → ℂ} (hf : ContinuousOn f (bdry z w))
    (hg : ContinuousOn g (bdry z w)) :
    rectIntegral (fun s => f s + g s) z w = rectIntegral f z w + rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_add (ii_bot hf) (ii_bot hg), integral_add (ii_top hf) (ii_top hg),
    integral_add (ii_right hf) (ii_right hg), integral_add (ii_left hf) (ii_left hg)]
  simp only [smul_eq_mul]; ring

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) :
    rectIntegral (fun s => c * f s) z w = c * rectIntegral f z w := by
  simp only [rectIntegral, intervalIntegral.integral_const_mul, smul_eq_mul]; ring

lemma rectIntegral_zero : rectIntegral (fun _ => 0) z w = 0 := by
  simp [rectIntegral]

lemma rectIntegral_sum {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ S, ContinuousOn (F i) (bdry z w)) :
    rectIntegral (fun s => ∑ i ∈ S, F i s) z w = ∑ i ∈ S, rectIntegral (F i) z w := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using rectIntegral_zero
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rectIntegral_add (hF a (Finset.mem_insert_self a S)), ih fun i hi =>
      hF i (Finset.mem_insert_of_mem hi)]
    exact continuousOn_finsetSum _ fun i hi => hF i (Finset.mem_insert_of_mem hi)

/-- The boundary integral only sees the values on the boundary. -/
lemma rectIntegral_congr {f g : ℂ → ℂ} (h : EqOn f g (bdry z w)) :
    rectIntegral f z w = rectIntegral g z w := by
  simp only [rectIntegral]
  rw [integral_congr (fun x hx => h (bot_mem_bdry hx)),
    integral_congr (fun x hx => h (top_mem_bdry hx)),
    integral_congr (fun y hy => h (right_mem_bdry hy)),
    integral_congr (fun y hy => h (left_mem_bdry hy))]

/-- Cauchy–Goursat in the pointwise form used below. -/
lemma rectIntegral_eq_zero_of_differentiableAt {f : ℂ → ℂ}
    (hf : ∀ x ∈ rect z w, DifferentiableAt ℂ f x) : rectIntegral f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    fun x hx => (hf x hx).differentiableWithinAt

end linear


/-! ### Item 1a: `∮ (s - ρ)⁻¹ = 2πi` around a rectangle containing `ρ` -/

/-- FTC for `log` along an affine path staying in the slit plane. -/
lemma integral_mul_inv_affine (a b : ℝ) (α β : ℂ)
    (hp : ∀ t ∈ [[a, b]], α + t * β ∈ slitPlane) :
    ∫ t : ℝ in a..b, β * (α + t * β)⁻¹ = log (α + b * β) - log (α + a * β) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => α + t * β) β t := by
    intro t
    have := ((hasDerivAt_id t).ofReal_comp.mul_const β).const_add α
    simpa using this
  apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => log (α + t * β))
  · intro t ht
    have := (hd t).clog_real (hp t ht)
    simpa [div_eq_mul_inv] using this
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ (by fun_prop)
    intro t ht; exact slitPlane_ne_zero (hp t ht)

lemma log_sub_log_neg_of_im_pos {u : ℂ} (hu : 0 < u.im) : log u - log (-u) = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hu]

lemma log_neg_sub_log_of_im_neg {u : ℂ} (hu : u.im < 0) : log (-u) - log u = π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hu]

theorem rectIntegral_inv_sub {z w ρ : ℂ} (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectIntegral (fun s => (s - ρ)⁻¹) z w = 2 * π * I := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hρ
  simp only [rectIntegral]
  -- bottom edge: lower half plane
  have eB : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - ρ)⁻¹ =
      log ((z.im * I - ρ) + w.re * 1) - log ((z.im * I - ρ) + z.re * 1) := by
    rw [← integral_mul_inv_affine]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; right; simp; linarith
  -- top edge: upper half plane
  have eT : ∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - ρ)⁻¹ =
      log ((w.im * I - ρ) + w.re * 1) - log ((w.im * I - ρ) + z.re * 1) := by
    rw [← integral_mul_inv_affine]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; right; simp; linarith
  -- right edge: right half plane
  have eR : I • ∫ y : ℝ in z.im..w.im, ((re w : ℂ) + y * I - ρ)⁻¹ =
      log ((re w - ρ) + w.im * I) - log ((re w - ρ) + z.im * I) := by
    rw [← integral_mul_inv_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; ext x; ring
    · intro t _; rw [mem_slitPlane_iff]; left; simp; linarith
  -- left edge: use the branch `log (ρ - s)`
  have eL : I • ∫ y : ℝ in z.im..w.im, ((re z : ℂ) + y * I - ρ)⁻¹ =
      log ((ρ - re z) + w.im * (-I)) - log ((ρ - re z) + z.im * (-I)) := by
    rw [← integral_mul_inv_affine, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    · congr 1; ext x
      rw [show (ρ - (re z : ℂ)) + x * (-I) = -((re z : ℂ) + x * I - ρ) by ring, inv_neg]
      ring
    · intro t _; rw [mem_slitPlane_iff]; left; simp; linarith
  rw [eB, eT, eR, eL]
  set P1 : ℂ := (z.im * I - ρ) + z.re * 1
  set P4 : ℂ := (w.im * I - ρ) + z.re * 1
  rw [show (re w - ρ) + w.im * I = (w.im * I - ρ) + w.re * 1 by ring,
    show (re w - ρ) + z.im * I = (z.im * I - ρ) + w.re * 1 by ring,
    show (ρ - re z) + w.im * (-I) = -P4 by simp only [P4]; ring,
    show (ρ - re z) + z.im * (-I) = -P1 by simp only [P1]; ring]
  have hP4 : 0 < P4.im := by simp [P4]; linarith
  have hP1 : P1.im < 0 := by simp [P1]; linarith
  have k4 := log_sub_log_neg_of_im_pos hP4
  have k1 := log_neg_sub_log_of_im_neg hP1
  linear_combination k4 + k1


/-! ### Item 1: one simple pole -/

lemma openRect_subset_rect (z w : ℂ) : openRect z w ⊆ rect z w :=
  fun _ hx => ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩

lemma mem_openRect_of_mem {z w ρ : ℂ} (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    ρ ∈ openRect z w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hρ
  refine ⟨?_, ?_⟩
  · rw [mem_preimage, mem_Ioo, min_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨h1, h2⟩
  · rw [mem_preimage, mem_Ioo, min_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨h3, h4⟩

lemma not_mem_bdry_of_mem_openRect {z w ρ : ℂ} (hρ : ρ ∈ openRect z w) : ρ ∉ bdry z w :=
  fun hb => hb.2 hρ

/-- **Item 1 (one simple pole).** For `h` complex differentiable at every point of the closed
rectangle and `ρ` in the open rectangle (with `z` the lower-left corner),
`∮_{∂R} h(s)/(s - ρ) ds = 2πi · h(ρ)`. -/
theorem rectIntegral_mul_inv_sub {z w ρ : ℂ} {h : ℂ → ℂ}
    (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 2 * π * I * h ρ := by
  have hρb : ρ ∉ bdry z w := not_mem_bdry_of_mem_openRect (mem_openRect_of_mem hρ)
  have hcont : ContinuousOn (dslope h ρ) (rect z w) := fun x hx => by
    rcases eq_or_ne x ρ with rfl | hne
    · exact (continuousAt_dslope_same.2 (hh _ hx)).continuousWithinAt
    · exact ((differentiableAt_dslope_of_ne hne).2 (hh x hx)).continuousAt.continuousWithinAt
  have h0 : rectIntegral (dslope h ρ) z w = 0 :=
    integral_boundary_rect_eq_zero_of_differentiable_on_off_countable _ z w {ρ}
      (countable_singleton ρ) hcont
      (fun x hx => (differentiableAt_dslope_of_ne hx.2).2 (hh x (openRect_subset_rect z w hx.1)))
  have hinv : ContinuousOn (fun s => (s - ρ)⁻¹) (bdry z w) :=
    ContinuousOn.inv₀ (by fun_prop) fun s hs => sub_ne_zero.2 (fun e => hρb (e ▸ hs))
  have heq : EqOn (fun s => h s * (s - ρ)⁻¹) (fun s => dslope h ρ s + h ρ * (s - ρ)⁻¹)
      (bdry z w) := by
    intro s hs
    have hne : s ≠ ρ := fun e => hρb (e ▸ hs)
    have hne' : s - ρ ≠ 0 := sub_ne_zero.2 hne
    simp only [dslope_of_ne _ hne, slope_def_field]
    field_simp
    ring
  rw [rectIntegral_congr heq, rectIntegral_add (f := dslope h ρ) (g := fun s => h ρ * (s - ρ)⁻¹)
    (hcont.mono sdiff_subset) (continuousOn_const.mul hinv),
    rectIntegral_const_mul, h0, rectIntegral_inv_sub hρ]
  ring

/-- **Item 1, outside case.** A pole outside the closed rectangle contributes nothing. -/
theorem rectIntegral_mul_inv_sub_of_not_mem {z w ρ : ℂ} {h : ℂ → ℂ} (hρ : ρ ∉ rect z w)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 0 :=
  rectIntegral_eq_zero_of_differentiableAt fun x hx =>
    (hh x hx).mul ((differentiableAt_id.sub_const ρ).inv
      (sub_ne_zero.2 (ne_of_mem_of_not_mem hx hρ)))


/-! ### Item 4: the argument principle, given a factorisation -/

lemma openRect_eq {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    openRect z w = Ioo z.re w.re ×ℂ Ioo z.im w.im := by
  simp [openRect, min_eq_left hre, max_eq_right hre, min_eq_left him, max_eq_right him]

lemma logDeriv_sub_const_pow (c s : ℂ) (n : ℕ) :
    logDeriv (fun x => (x - c) ^ n) s = n * (s - c)⁻¹ := by
  rw [logDeriv_fun_pow (by fun_prop) n]
  simp [logDeriv_apply]

open scoped Classical in
/-- **Item 4 (argument principle, factorised form).** Let `z` be the lower-left corner of the
rectangle. Suppose that near every boundary point `f = (∏_{i ∈ S} (s - ρᵢ)^{mᵢ}) · g`, with `g`
analytic and zero-free on the closed rectangle, no `ρᵢ` on the boundary, and `h` complex
differentiable on the closed rectangle. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρᵢ ∈ R°} mᵢ · h(ρᵢ)`. -/
theorem rectIntegral_mul_logDeriv_of_factor {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (m : ι → ℕ) {f g h : ℂ → ℂ}
    (hρ : ∀ i ∈ S, ρ i ∉ bdry z w)
    (hfac : ∀ x ∈ bdry z w, f =ᶠ[𝓝 x] fun s => (∏ i ∈ S, (s - ρ i) ^ m i) * g s)
    (hg : ∀ x ∈ rect z w, AnalyticAt ℂ g x) (hg0 : ∀ x ∈ rect z w, g x ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ i ∈ S with ρ i ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, (m i : ℂ) * h (ρ i) := by
  classical
  have hne : ∀ s ∈ bdry z w, ∀ i ∈ S, s - ρ i ≠ 0 := fun s hs i hi =>
    sub_ne_zero.2 fun e => hρ i hi (e ▸ hs)
  -- `h · logDeriv g` is differentiable on the closed rectangle
  have hlg : ∀ x ∈ rect z w, DifferentiableAt ℂ (fun s => h s * logDeriv g s) x := by
    intro x hx
    have : logDeriv g = fun s => deriv g s / g s := rfl
    rw [this]
    exact (hh x hx).mul ((hg x hx).deriv.differentiableAt.div (hg x hx).differentiableAt
      (hg0 x hx))
  -- pointwise decomposition on the boundary
  have heq : EqOn (fun s => h s * logDeriv f s)
      (fun s => (∑ i ∈ S, (m i : ℂ) * (h s * (s - ρ i)⁻¹)) + h s * logDeriv g s) (bdry z w) := by
    intro s hs
    have hsR : s ∈ rect z w := hs.1
    simp only
    rw [(logDeriv_congr_nhds (hfac s hs)).eq_of_nhds]
    -- drift (v4.33.1 pin): `logDeriv_mul` is stated for `fun z => f z * g z`; `logDeriv_fun_prod` is `logDeriv_prod`
    rw [logDeriv_mul (f := fun s => ∏ i ∈ S, (s - ρ i) ^ m i) (g := g) s
      (Finset.prod_ne_zero_iff.2 fun i hi => pow_ne_zero _ (hne s hs i hi))
      (hg0 s hsR) (by fun_prop) (hg s hsR).differentiableAt]
    rw [logDeriv_prod (f := fun i s => (s - ρ i) ^ m i)
      (fun i hi => pow_ne_zero _ (hne s hs i hi)) (fun i _ => by fun_prop)]
    simp only [logDeriv_sub_const_pow, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  have hc1 : ∀ i ∈ S, ContinuousOn (fun s => (m i : ℂ) * (h s * (s - ρ i)⁻¹)) (bdry z w) :=
    fun i hi s hs => (continuousAt_const.mul ((hh s hs.1).continuousAt.mul
      ((continuousAt_id.sub continuousAt_const).inv₀ (hne s hs i hi)))).continuousWithinAt
  have hc2 : ContinuousOn (fun s => h s * logDeriv g s) (bdry z w) :=
    fun s hs => (hlg s hs.1).continuousAt.continuousWithinAt
  rw [rectIntegral_congr heq, rectIntegral_add (f := fun s => ∑ i ∈ S, (m i : ℂ) *
      (h s * (s - ρ i)⁻¹)) (continuousOn_finsetSum _ hc1) hc2,
    rectIntegral_sum S _ hc1, rectIntegral_eq_zero_of_differentiableAt hlg, add_zero,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [rectIntegral_const_mul]
  split_ifs with hin
  · rw [rectIntegral_mul_inv_sub hin hh]; ring
  · have hout : ρ i ∉ rect z w := by
      intro hR
      apply hρ i hi
      refine ⟨hR, ?_⟩
      rwa [openRect_eq hre him]
    rw [rectIntegral_mul_inv_sub_of_not_mem hout hh]; ring


/-! ### Item 2: finitely many zeros in a compact set -/

lemma divisor_ne_zero_of_zero {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ V) (hord : analyticOrderAt f u ≠ ⊤) (h0 : f u = 0) :
    MeromorphicOn.divisor f V u = analyticOrderNatAt f u ∧ analyticOrderNatAt f u ≠ 0 := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, ← Nat.cast_analyticOrderNatAt hord]
  refine ⟨by simp, ?_⟩
  intro h
  have : analyticOrderAt f u ≠ 0 := (hf u hu).analyticOrderAt_ne_zero.2 h0
  rw [← Nat.cast_analyticOrderNatAt hord, h] at this
  exact this rfl

/-- **Item 2.** An analytic function on a preconnected set `U`, not identically zero there, has
only finitely many zeros in any compact `K ⊆ U`. -/
theorem finite_zeros_of_isCompact {U K : Set ℂ} {f : ℂ → ℂ} (hUc : IsPreconnected U)
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f U) (hne : ∃ s ∈ U, f s ≠ 0) :
    {s ∈ K | f s = 0}.Finite := by
  obtain ⟨s₀, hs₀, hfs₀⟩ := hne
  have hord : ∀ u ∈ U, analyticOrderAt f u ≠ ⊤ := fun u hu =>
    hf.analyticOrderAt_ne_top_of_isPreconnected hUc hs₀ hu
      (by rw [(hf s₀ hs₀).analyticOrderAt_eq_zero.2 hfs₀]; exact ENat.zero_ne_top)
  have hfK : AnalyticOnNhd ℂ f K := hf.mono hKU
  apply ((MeromorphicOn.divisor f K).finiteSupport hK).subset
  rintro u ⟨huK, hu0⟩
  rw [Function.mem_support, (divisor_ne_zero_of_zero hfK huK (hord u (hKU huK)) hu0).1]
  exact_mod_cast (divisor_ne_zero_of_zero hfK huK (hord u (hKU huK)) hu0).2


/-! ### Item 3: global factorisation of a finite zero set -/

/-- **Item 3.** Let `f` be analytic on an open set `V`, of finite order at every point of `V`, with
finitely many zeros in `V` (finite divisor support). Then `f = (∏_{u ∈ Z} (s - u)^{ord_u f}) · g`
near every point of `V`, where `Z` is the (finite) support of the divisor, i.e. the zero set of
`f` in `V`, and `g` is analytic and zero-free on `V`. Built on Mathlib's
`MeromorphicOn.extract_zeros_poles`. -/
theorem exists_factor_of_finite_divisor {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hord : ∀ u ∈ V, analyticOrderAt f u ≠ ⊤)
    (hfin : (MeromorphicOn.divisor f V).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ u ∈ V, g u ≠ 0) ∧
      ∀ x ∈ V, f =ᶠ[𝓝 x]
        fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s := by
  have hmero : MeromorphicOn f V := hf.meromorphicOn
  have hord' : ∀ u : V, meromorphicOrderAt f u ≠ ⊤ := fun u => by
    rw [(hf u u.2).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (hord u u.2)]
    simp
  obtain ⟨g, hg, hg0, heq⟩ := hmero.extract_zeros_poles hord' hfin
  refine ⟨g, hg, fun u hu => hg0 ⟨u, hu⟩, fun x hx => ?_⟩
  have hφ : (∏ᶠ u, (· - u) ^ MeromorphicOn.divisor f V u) =
      fun s => ∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u := by
    rw [Function.FactorizedRational.finprod_eq_fun hfin]
    ext s
    rw [finprod_eq_prod_of_mulSupport_subset (s := hfin.toFinset)]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have huV : u ∈ V := (MeromorphicOn.divisor f V).supportWithinDomain (hfin.mem_toFinset.1 hu)
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf huV,
        ← Nat.cast_analyticOrderNatAt (hord u huV)]
      simp
    · intro u hu
      rw [Function.mem_mulSupport] at hu
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h; apply hu; simp [h]
  rw [hφ] at heq
  -- pass from `codiscreteWithin V` to a neighbourhood of `x`
  have hNE : f =ᶠ[𝓝[≠] x] fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s := by
    -- drift (v4.33.1 pin): no `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE`; unfold via
    -- `mem_codiscreteWithin_iff_forall_mem_nhdsNE`
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ V →
        f y = (fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s) y := by
      filter_upwards [(mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 heq) x hx] with y hy hyV
      exact hy.resolve_right (fun h => h hyV)
    have h2 : ∀ᶠ y in 𝓝[≠] x, y ∈ V := eventually_nhdsWithin_of_eventually_nhds (hV.mem_nhds hx)
    filter_upwards [h1, h2] with y hy1 hy2
    simpa using hy1 hy2
  have hA : AnalyticAt ℂ (fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s) x :=
    (Finset.analyticAt_fun_prod _ fun u _ => by fun_prop).mul (hg x hx)
  exact ((hf x hx).frequently_eq_iff_eventually_eq hA).1 hNE.frequently


/-! ### Item 5: the argument principle for an entire function -/

lemma mem_zero_of_mem_divisor_support {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ (MeromorphicOn.divisor f V).support) : u ∈ V ∧ f u = 0 := by
  have huV : u ∈ V := (MeromorphicOn.divisor f V).supportWithinDomain hu
  refine ⟨huV, ?_⟩
  by_contra h
  apply hu
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf huV, (hf u huV).analyticOrderAt_eq_zero.2 h]
  simp

/-- The zeros of a nonzero entire function in a closed rectangle form a finite set (item 2). -/
theorem finite_zeros_rect {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0)
    (z w : ℂ) : {s ∈ rect z w | f s = 0}.Finite := by
  obtain ⟨s, hs⟩ := hf0
  exact finite_zeros_of_isCompact isPreconnected_univ (subset_univ _)
    (isCompact_uIcc.reProdIm isCompact_uIcc) (fun x _ => hf.analyticAt x) ⟨s, mem_univ _, hs⟩

/-- **Item 5 (argument principle for an entire function).** Let `f` be entire and not identically
zero, `h` complex differentiable on the closed rectangle with lower-left corner `z` and
upper-right corner `w`, and `f ≠ 0` on the boundary. Then
`∮_{∂R} h · f'/f = 2πi · Σ_{ρ ∈ R, f ρ = 0} ord_ρ(f) · h(ρ)`
(all these zeros lie in the open rectangle). -/
theorem rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, f s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset,
        (analyticOrderNatAt f ρ : ℂ) * h ρ := by
  classical
  set z' : ℂ := z - (1 + I) with hz'
  set w' : ℂ := w + (1 + I) with hw'
  have hre' : z'.re ≤ w'.re := by simp [z', w']; linarith
  have him' : z'.im ≤ w'.im := by simp [z', w']; linarith
  set V := openRect z' w' with hVdef
  have hVopen : IsOpen V := isOpen_Ioo.reProdIm isOpen_Ioo
  have hRV : rect z w ⊆ V := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [mem_preimage, uIcc_of_le hre, mem_Icc] at h1
    rw [mem_preimage, uIcc_of_le him, mem_Icc] at h2
    rw [hVdef, openRect_eq hre' him']
    refine ⟨?_, ?_⟩
    · rw [mem_preimage, mem_Ioo]; simp [z', w']; constructor <;> linarith
    · rw [mem_preimage, mem_Ioo]; simp [z', w']; constructor <;> linarith
  have hK : IsCompact (rect z' w') := isCompact_uIcc.reProdIm isCompact_uIcc
  have hfa : AnalyticOnNhd ℂ f univ := fun x _ => hf.analyticAt x
  have hfV : AnalyticOnNhd ℂ f V := hfa.mono (subset_univ _)
  obtain ⟨s₀, hs₀⟩ := hf0
  have hord : ∀ u, analyticOrderAt f u ≠ ⊤ := fun u =>
    hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ s₀) (mem_univ u)
      (by rw [(hfa s₀ (mem_univ _)).analyticOrderAt_eq_zero.2 hs₀]; exact ENat.zero_ne_top)
  have hfin : (MeromorphicOn.divisor f V).support.Finite :=
    MeromorphicOn.divisor_support_finite_of_subset (hfa.mono (subset_univ _)).meromorphicOn hK
      (openRect_subset_rect z' w')
  obtain ⟨g, hg, hg0, hfac⟩ :=
    exists_factor_of_finite_divisor hVopen hfV (fun u _ => hord u) hfin
  have hρ : ∀ u ∈ hfin.toFinset, id u ∉ bdry z w := by
    intro u hu hb
    exact hbd u hb (mem_zero_of_mem_divisor_support hfV (hfin.mem_toFinset.1 hu)).2
  rw [rectIntegral_mul_logDeriv_of_factor hre him hfin.toFinset id (analyticOrderNatAt f) hρ
    (fun x hx => hfac x (hRV hx.1)) (fun x hx => hg x (hRV hx)) (fun x hx => hg0 x (hRV hx)) hh]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext u
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, id, mem_ofPred_eq]
  constructor
  · rintro ⟨hu, hin⟩
    refine ⟨openRect_subset_rect z w ?_, (mem_zero_of_mem_divisor_support hfV hu).2⟩
    rwa [openRect_eq hre him]
  · rintro ⟨huR, hu0⟩
    have huV := hRV huR
    refine ⟨?_, ?_⟩
    · rw [Function.mem_support, (divisor_ne_zero_of_zero hfV huV (hord u) hu0).1]
      exact_mod_cast (divisor_ne_zero_of_zero hfV huV (hord u) hu0).2
    · rw [← openRect_eq hre him]
      by_contra hno
      exact hbd u ⟨huR, hno⟩ hu0

/-- **Item 5, normalised form**: `(2πi)⁻¹ ∮_{∂R} h · f'/f = Σ_{ρ ∈ R, f ρ = 0} ord_ρ(f) · h(ρ)`. -/
theorem two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hbd : ∀ s ∈ bdry z w, f s ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * π * I)⁻¹ * rectIntegral (fun s => h s * logDeriv f s) z w =
      ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset, (analyticOrderNatAt f ρ : ℂ) * h ρ := by
  rw [rectIntegral_mul_logDeriv_entire hf hf0 hre him hbd hh, ← mul_assoc,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul]

end RH.Bridge.ArgumentPrinciple

#print axioms RH.Bridge.ArgumentPrinciple.rectIntegral_inv_sub
#print axioms RH.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub
#print axioms RH.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub_of_not_mem
#print axioms RH.Bridge.ArgumentPrinciple.finite_zeros_of_isCompact
#print axioms RH.Bridge.ArgumentPrinciple.exists_factor_of_finite_divisor
#print axioms RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor
#print axioms RH.Bridge.ArgumentPrinciple.finite_zeros_rect
#print axioms RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire
#print axioms RH.Bridge.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
