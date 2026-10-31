-- GENERATED from intake/raw/plans_2026-10-31/hub/Hub.lean@dbc2b90 (namespace RH.Hub) :: RH.Hub.leaf_iff_thesisRH
-- (intake copy intake/raw/plans_2026-10-31/hub/Hub.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Hub = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Hub_leaf_iff_thesisRH.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Hub_leaf_iff_mathlibRH', 'RH_Hub_mathlibRH_imp_thesisRH']; bundles: ['Def_RH_Hub'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Hub
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Hub_mathlibRH_imp_thesisRH
import Theorems.Thm_RH_Window_leaf_of_thesisRH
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

/-!

One checked statement tying the faces together: the leaf, Mathlib's `RiemannHypothesis`, the thesis's RH, Weil stability on
windows, photon-free positivity and the self-adjoint face (`hsa`) are equivalent (`hub`, a `List.TFAE`). Built only from
sealed nodes (`riemann_hypothesis_of_zeta_ne_zero`, `leaf_of_thesisRH`, `stability_iff_rh`, `photonFree_iff_rh`,
`riemannZeta_ne_zero_of_real`, `mul_one_sub_im_eq_zero_iff`) and Mathlib. LSP-checked at the pin, pure trio. Intake.
-/

namespace RH.Hub

theorem _root_.P2MW.S_RH_Hub_leaf_iff_thesisRH.solution : Leaf ↔ RH.Thesis.RiemannHypothesis :=
  ⟨fun h => RH.Hub.mathlibRH_imp_thesisRH (RH.Hub.leaf_iff_mathlibRH.mp h), RH.Window.leaf_of_thesisRH⟩

end RH.Hub

end
