-- Definitions for the argument principle on a rectangle: the boundary integral, the rectangle, its boundary, the
-- corners `llc a T = a − iT`, `urc b T = b + iT`, and the finiteness of an entire function's zeros in a rectangle
-- (a Def-embedded theorem: it is needed to *define* the finite set of zeros that the κ certificate quantifies over).
-- From `openai-math/lean/OAI/Bridge/ArgumentPrinciple.lean` and `BrandtProbe/LevelExplicit.lean` (2026-10-24).
import Mathlib

namespace RH

open Complex Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval

/-- Mathlib's rectangle boundary integral (the left-hand side of
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn`). -/
noncomputable def rectIntegral (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (re w + y * I)) - I • ∫ y : ℝ in z.im..w.im, f (re z + y * I)

/-- The closed rectangle with corners `z`, `w`. -/
def rect (z w : ℂ) : Set ℂ := [[z.re, w.re]] ×ℂ [[z.im, w.im]]

/-- The open rectangle. -/
def openRect (z w : ℂ) : Set ℂ :=
  Ioo (min z.re w.re) (max z.re w.re) ×ℂ Ioo (min z.im w.im) (max z.im w.im)

/-- The boundary of the rectangle. -/
def bdry (z w : ℂ) : Set ℂ := rect z w \ openRect z w

/-- Lower-left corner `a − T·I` of the rectangle `[a,b] × [−T,T]`. -/
def llc (a T : ℝ) : ℂ := (a : ℂ) - (T : ℂ) * I

/-- Upper-right corner `b + T·I`. -/
def urc (b T : ℝ) : ℂ := (b : ℂ) + (T : ℂ) * I

@[simp] lemma llc_re (a T : ℝ) : (llc a T).re = a := by simp [llc]
@[simp] lemma llc_im (a T : ℝ) : (llc a T).im = -T := by simp [llc]
@[simp] lemma urc_re (b T : ℝ) : (urc b T).re = b := by simp [urc]
@[simp] lemma urc_im (b T : ℝ) : (urc b T).im = T := by simp [urc]

lemma divisor_ne_zero_of_zero {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ V) (hord : analyticOrderAt f u ≠ ⊤) (h0 : f u = 0) :
    MeromorphicOn.divisor f V u = analyticOrderNatAt f u ∧ analyticOrderNatAt f u ≠ 0 := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, ← Nat.cast_analyticOrderNatAt hord]
  refine ⟨by simp, ?_⟩
  intro h
  have : analyticOrderAt f u ≠ 0 := (hf u hu).analyticOrderAt_ne_zero.2 h0
  rw [← Nat.cast_analyticOrderNatAt hord, h] at this
  exact this rfl

/-- An analytic function on a preconnected set `U`, not identically zero there, has finitely many zeros in any
compact `K ⊆ U`. -/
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

/-- The zeros of a nonzero entire function in a closed rectangle form a finite set. -/
theorem finite_zeros_rect {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0)
    (z w : ℂ) : {s ∈ rect z w | f s = 0}.Finite := by
  obtain ⟨s, hs⟩ := hf0
  exact finite_zeros_of_isCompact isPreconnected_univ (subset_univ _)
    (isCompact_uIcc.reProdIm isCompact_uIcc) (fun x _ => hf.analyticAt x) ⟨s, mem_univ _, hs⟩

end RH
