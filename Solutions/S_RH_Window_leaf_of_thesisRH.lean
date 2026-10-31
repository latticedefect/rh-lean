-- GENERATED from dag/plans/2026-10-30_window_doors.md@efba052 §1 :: RH.Window.leaf_of_thesisRH
-- (intake copy intake/raw/plans_2026-10-30/window_doors/Attempt.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.Attempt = the
-- config preamble + lines 4-41 of with source patch(es) ['close_namespace'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Window_leaf_of_thesisRH.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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

/-- The thesis's RH gives our leaf exactly (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem _root_.P2MW.S_RH_Window_leaf_of_thesisRH.solution (h : RH.Thesis.RiemannHypothesis) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

end RH.Window

end
