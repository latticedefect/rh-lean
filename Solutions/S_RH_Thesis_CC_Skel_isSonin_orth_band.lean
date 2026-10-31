-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.isSonin_orth_band
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Skeleton = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Skel_isSonin_orth_band.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_CC_Skel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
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

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

namespace RH.Thesis.CC.Skel

/-! ### Sonin functions are orthogonal to the ranges of `P_l` and `P̂_l` (so `IsSonin` is the orthogonal complement of `ran P ∨ ran P̂`
on the Schwartz class, as in CC §4 / Connes–Moscovici) -/

open scoped FourierTransform in
/-- orthogonal to everything band-limited to `[-l, l]` (the range of `P̂_l = 𝔽 P_l 𝔽⁻¹`). -/
theorem _root_.P2MW.S_RH_Thesis_CC_Skel_isSonin_orth_band.solution {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ y, l < |y| → 𝓕 (η : ℝ → ℂ) y = 0) : ∫ x, inner ℂ (η x) (ξ x) = 0 := by
  rw [← SchwartzMap.integral_inner_fourier_fourier η ξ]
  have : (fun y => inner ℂ ((𝓕 η) y) ((𝓕 ξ) y)) = fun _ => (0 : ℂ) := by
    funext y
    by_cases hy : |y| ≤ l
    · have h0 : (𝓕 ξ) y = 0 := hξ.2.2 y hy
      rw [h0]; simp
    · have h0 : (𝓕 η) y = 0 := hη y (not_le.mp hy)
      rw [h0]; simp
  rw [this]; simp

/-! ### Easy facts, proved -/

/-! ### The named, un-proved statements -/

/-! ### CC Theorem 1 (translated), proved from the named statements -/

end RH.Thesis.CC.Skel

end
