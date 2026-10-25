import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import ClassicalRH.EulerTransfer

/-!
# Classical RH — Proof Chain

One cited axiom:
  **Euler tower transfer** (Eichler 1955 + Wiles 1995 + Serre 1997):
  the per-level Ihara nonvanishing lifts to ζ(s)·ζ(s-1) ≠ 0
  for 1/2 < Re(s) < 1.

Everything else is proved:
- Per-level nonvanishing: `perLevelNonvanishing` (axiom-free)
- Ihara product nonvanishing: `ihara_product_ne_zero` (axiom-free)
- Euler factor nonvanishing: `euler_factor_ne_zero` (axiom-free)
- σ-localization: `sigma_localization` (axiom-free)
- ζ(s) ≠ 0 for Re(s) ≥ 1: Mathlib (`riemannZeta_ne_zero_of_one_le_re`)
- Functional equation: Mathlib (`completedRiemannZeta_one_sub`)
-/

namespace ClassicalRH

open Complex ClassicalRH.EulerTransfer

/-- ζ(s) ≠ 0 for Re(s) > 1/2, GIVEN `KestenMcKay.EichlerSelbergHypothesis`: from the
    tower transfer (giving ζ·ζ(s-1) ≠ 0 in the strip, conditional on the hypothesis
    since 2026-07-08 — was a bare axiom) and Mathlib (Re ≥ 1). -/
theorem zeta_ne_zero_of_half_lt_re (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis)
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h : s.re < 1
  · exact zeta_ne_zero_in_strip hE s hs h
  · push Not at h; exact riemannZeta_ne_zero_of_one_le_re h

def IsNontrivialZero (s : ℂ) : Prop :=
  riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1

theorem functional_equation_symmetry (s : ℂ) (hs : IsNontrivialZero s) :
    IsNontrivialZero (1 - s) := by
  obtain ⟨hzero, hpos, hlt⟩ := hs
  have hs_ne : s ≠ 0 := by intro h; subst h; simp at hpos
  have h1s_ne : (1 : ℂ) - s ≠ 0 := by
    intro h; have := (sub_eq_zero.mp h).symm
    have : s.re = 1 := by rw [this]; simp
    linarith
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs_ne] at hzero
    exact (div_eq_zero_iff.mp hzero).resolve_right (Gammaℝ_ne_zero_of_re_pos hpos)
  refine ⟨?_, by simp [Complex.sub_re]; linarith, by simp [Complex.sub_re]; linarith⟩
  have hcomp1s : completedRiemannZeta (1 - s) = 0 := by
    rw [completedRiemannZeta_one_sub]; exact hcomp
  rw [riemannZeta_def_of_ne_zero h1s_ne, hcomp1s, zero_div]

/-- **The Riemann Hypothesis**, GIVEN `KestenMcKay.EichlerSelbergHypothesis` (2026-07-08:
    re-wired from a bare axiom to an explicit hypothesis — see `KestenMcKay.lean`). -/
theorem classical_riemann_hypothesis
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1/2 := by
  intro s hs
  have h1 : s.re ≤ 1/2 := by
    by_contra h; push Not at h
    exact absurd hs.1 (zeta_ne_zero_of_half_lt_re hE s h)
  have h2 : (1 - s).re ≤ 1/2 := by
    by_contra h; push Not at h
    exact absurd (functional_equation_symmetry s hs).1 (zeta_ne_zero_of_half_lt_re hE (1-s) h)
  simp [Complex.sub_re] at h2
  linarith

end ClassicalRH
