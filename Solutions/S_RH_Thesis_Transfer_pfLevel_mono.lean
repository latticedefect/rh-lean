-- GENERATED from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.pfLevel_mono
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Transfer = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Transfer_pfLevel_mono.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Transfer_weilForm_eq_of_le']; bundles: ['Def_RH_Thesis_Transfer'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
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

namespace RH.Thesis.Transfer
open RH.Thesis

/-- **Downward transfer is free.** -/
theorem _root_.P2MW.S_RH_Thesis_Transfer_pfLevel_mono.solution {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : PFLevel x) : PFLevel y := by
  intro g hg hM
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← RH.Thesis.Transfer.weilForm_eq_of_le hy hyx hg]
  exact h g hgx hM

end RH.Thesis.Transfer

end
