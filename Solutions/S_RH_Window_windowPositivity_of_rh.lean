-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.windowPositivity_of_rh
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Attempt = the
-- config preamble + lines 4-41 of with source patch(es) ['close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_windowPositivity_of_rh.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_TheSwing_stability_iff_rh']; bundles: ['Def_RH_Thesis_WeilForm', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Mathlib.Data.Real.Basic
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

/-- Tightness: RH gives window positivity at every level (the door's hypothesis is exactly RH). -/
theorem _root_.P2MW.S_RH_Window_windowPositivity_of_rh.solution (h : RH.Thesis.RiemannHypothesis) :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g → 0 ≤ RH.Thesis.weilForm x g :=
  RH.Thesis.TheSwing.stability_iff_rh.mpr h

end RH.Window

end
