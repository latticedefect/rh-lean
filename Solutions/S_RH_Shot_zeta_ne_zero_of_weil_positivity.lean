-- GENERATED from dag/plans/2026-10-29_closing_shot.md@99066a1 §11 :: RH.Shot.zeta_ne_zero_of_weil_positivity
-- (intake copy intake/raw/plans_2026-10-29/closing_shot/S11_WeilRect.lean: the plan's code block verbatim; compiled at the pin as module Plans.ClosingShot.S11_WeilRect = the
-- config preamble + the copy) with helpers from closing_shot/S10_ZetaExplicit.lean.
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_zeta_ne_zero_of_weil_positivity.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['xi_eq', 'xi_zero_of_zeta_zero'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Shot_weil_rect']; bundles: ['Def_RH_Shot_TestH', 'Def_RH_Shot_Xi'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Shot_TestH
import Definitions.Def_RH_Shot_Xi
import Theorems.Thm_RH_Shot_weil_rect
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

section

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- The zeros of `ξ` with `0 < Re s < 1`... are the zeros of `ζ` there: `ξ s = s(s−1)Λ(s)` and `Λ = Γℝ · ζ`. -/
private lemma xi_eq (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) : xi s = s * (s - 1) * completedRiemannZeta s := by
  unfold xi
  rw [completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1, sub_ne_zero.mpr (Ne.symm h1)]
  ring

end RH.Shot

end

section

open Complex RH.ArgumentPrinciple

namespace RH.Shot

/-- A zero of ζ in the strip is a zero of ξ. -/
private lemma xi_zero_of_zeta_zero {s : ℂ} (hz : riemannZeta s = 0) (h0 : 0 < s.re) (h1 : s.re < 1) : xi s = 0 := by
  have hs0 : s ≠ 0 := fun h => by rw [h] at h0; simp at h0
  have hs1 : s ≠ 1 := fun h => by rw [h] at h1; simp at h1
  rw [xi_eq s hs0 hs1]
  have hΓ := Complex.Gammaℝ_ne_zero_of_re_pos h0
  rw [riemannZeta_def_of_ne_zero hs0, div_eq_zero_iff] at hz
  rcases hz with h | h
  · rw [h, mul_zero]
  · exact absurd h hΓ

/-- **Weil positivity on rectangles gives the root's leaf.** If every zero of ξ right of the line lies in some rectangle
with zero-free boundary, closed under `ρ ↦ 1 − conj ρ` on the zeros of ξ (the functional equation and reflection),
on which the explicit-formula pairing is nonnegative for every polynomial test function, then `ζ(s) ≠ 0` for `Re s > 1/2`. -/
theorem _root_.P2MW.S_RH_Shot_zeta_ne_zero_of_weil_positivity.solution
    (hW : ∀ s : ℂ, xi s = 0 → 1 / 2 < s.re → ∃ z w : ℂ, z.re ≤ w.re ∧ z.im ≤ w.im ∧ s ∈ rect z w ∧
      (∀ u ∈ bdry z w, xi u ≠ 0) ∧
      (∀ ρ ∈ rect z w, xi ρ = 0 → (1 - starRingEnd ℂ ρ) ∈ rect z w ∧ xi (1 - starRingEnd ℂ ρ) = 0) ∧
      ∀ p : Polynomial ℂ,
        0 ≤ ((2 * (Real.pi : ℂ) * I)⁻¹ * rectIntegral (fun s => testH p s * logDeriv xi s) z w).re)
    (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  push Not at h1
  have hx := xi_zero_of_zeta_zero hz (by linarith) h1
  obtain ⟨z, w, hre, him, hsR, hbd, hsym, hpos⟩ := hW s hx hs
  have := RH.Shot.weil_rect hre him hbd hsym hpos hsR hx
  linarith

end RH.Shot

end
