-- GENERATED from intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean@fec890b (namespace RH.Thesis.CC.Skel) :: RH.Thesis.CC.Skel.cc_theorem1_translated
-- (intake copy intake/raw/plans_2026-10-31/connes_consani/Skeleton.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Skeleton = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_CC_Skel_cc_theorem1_translated.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_CC_Skel_cc_inequality5', 'RH_Thesis_CC_Skel_sonTr_nonneg']; bundles: ['Def_RH_Thesis_CC_Skel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit16.json (gen.py --units unit16).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_CC_Skel
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_CC_Skel_cc_inequality5
import Theorems.Thm_RH_Thesis_CC_Skel_sonTr_nonneg
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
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

/-! ### Easy facts, proved -/

/-! ### The named, un-proved statements -/

/-! ### CC Theorem 1 (translated), proved from the named statements -/

/-- **Connes–Consani, Theorem 1, translated.**  PROVED from `sonin_trace_identity` and `eps_form_bound`, which are
Connes–Consani's published Theorems 7 and 11, not yet formalized (open statements N1 and N2).  It covers only the
hyperplane `∫ g = 0` (that is `ĝ(0) = 0`) of the photon-free windows of level `x ≤ 2`, not every photon-free window. -/
theorem _root_.P2MW.S_RH_Thesis_CC_Skel_cc_theorem1_translated.solution : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → (∫ w, g w) = 0 → 0 ≤ weilForm x g := by
  intro x hx hx2 g hg hM h0
  have := RH.Thesis.CC.Skel.cc_inequality5 x hx hx2 g hg hM
  rw [h0] at this
  have h3 := RH.Thesis.CC.Skel.sonTr_nonneg g
  nlinarith

end RH.Thesis.CC.Skel

end
