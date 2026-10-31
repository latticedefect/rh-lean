-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.zeta_ne_zero_of_square_plus_nonneg
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Attempt = the
-- config preamble + lines 4-41 of with source patch(es) ['close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_zeta_ne_zero_of_square_plus_nonneg.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_TheSwing_stability_iff_rh', 'RH_Window_leaf_of_thesisRH']; bundles: ['Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Lattice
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

namespace RH.Window

/-- The same with a non-negative remainder. -/
theorem _root_.P2MW.S_RH_Window_zeta_ne_zero_of_square_plus_nonneg.solution (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : ℝ → (ℝ → ℝ) → H) (R : ℝ → (ℝ → ℝ) → ℝ)
    (hR : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → 0 ≤ R x g)
    (hV : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
      RH.Thesis.weilForm x g = ‖V x g‖ ^ 2 + R x g) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  RH.Window.leaf_of_thesisRH (RH.Thesis.TheSwing.stability_iff_rh.mp fun x hx g hg => by
    rw [hV x hx g hg]; have := hR x hx g hg; positivity)

end RH.Window

end
