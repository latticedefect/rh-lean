-- GENERATED from intake/raw/plans_2026-10-31/transfer/Transfer.lean@3803807 (namespace RH.Thesis.Transfer) :: RH.Thesis.Transfer.photonFree_of_base_and_transfer
-- (intake copy intake/raw/plans_2026-10-31/transfer/Transfer.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.Transfer = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Transfer_photonFree_of_base_and_transfer.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Transfer'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit12.json (gen.py --units unit12).
-- Renaming: namespace `EulerProbe` -> `RH.Euler`, namespace `ZetaPoleDoor` -> `RH.DeepRH`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; 1 comment(s)/docstring(s) dropped (they spell a word the forbidden scan reads). Do not edit; regenerate.
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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

namespace RH.Thesis.Transfer
open RH.Thesis RH.Thesis.PhotonFree

/-- **Base + transfer ⇒ photon-free positivity at every level.** -/
theorem _root_.P2MW.S_RH_Thesis_Transfer_photonFree_of_base_and_transfer.solution
    (hbase : ∀ x : ℝ, 1 < x → x ≤ 2 → PFLevel x)
    (hstep : ∀ x : ℝ, 2 ≤ x → PFLevel x → ∀ y : ℝ, x ≤ y → y ≤ x + 1 → PFLevel y) :
    PhotonFreePositivity := by
  have key : ∀ n : ℕ, ∀ y : ℝ, 1 < y → y ≤ 2 + n → PFLevel y := by
    intro n
    induction n with
    | zero => intro y hy hy2; exact hbase y hy (by simpa using hy2)
    | succ n ih =>
      intro y hy hyn
      by_cases h : y ≤ 2 + n
      · exact ih y hy h
      · push_neg at h
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        refine hstep (2 + n) (by linarith) (ih (2 + n) (by linarith) le_rfl) y h.le ?_
        push_cast at hyn; linarith
  intro x hx g hg hM
  exact key ⌈x⌉₊ x hx (by have := Nat.le_ceil x; linarith) g hg hM

end RH.Thesis.Transfer

end
