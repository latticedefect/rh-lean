-- GENERATED from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Transfer = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Transfer_photonFree_of_base_and_transfer']; bundles: ['Def_RH_Thesis_Transfer'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Transfer
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_Thesis_Transfer_photonFree_of_base_and_transfer
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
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

namespace RH.Thesis.Transfer
open RH.Thesis RH.Thesis.PhotonFree

/-- **The leaf from base + transfer.** -/
theorem _root_.P2MW.S_RH_Thesis_Transfer_zeta_ne_zero_of_base_and_transfer.solution
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_photonFree (RH.Thesis.Transfer.photonFree_of_base_and_transfer hbase hstep)

end RH.Thesis.Transfer

end
