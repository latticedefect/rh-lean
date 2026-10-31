-- GENERATED from intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean@cc91f7e (namespace RiemannHypothesis.PhotonFree, lines 129-218) :: RiemannHypothesis.PhotonFree.zeta_ne_zero_of_photonFree
-- (intake copy intake/raw/plans_2026-10-30/window_doors/PhotonFreeCriterion.lean: the plan's code block verbatim; compiled at the pin as module RHWindow.PhotonFree = the
-- config preamble + lines 129-218 of the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_PhotonFree_photonFree_iff_rh']; bundles: ['Def_RH_Thesis_PhotonFree', 'Def_RH_Thesis_Zeros'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit11.json (gen.py --units unit11).
-- Renaming: namespace `RiemannHypothesis` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Thesis_Zeros
import Theorems.Thm_RH_Thesis_PhotonFree_photonFree_iff_rh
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
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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

namespace RH.Thesis.PhotonFree

open MeasureTheory

/-- **The leaf from photon-free positivity alone** (`RH.zeta_ne_zero_of_half_lt_re`'s statement). -/
theorem _root_.P2MW.S_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree.solution (h : PhotonFreePositivity) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs hz
  rcases lt_or_ge s.re 1 with h1 | h1
  · have := RH.Thesis.PhotonFree.photonFree_iff_rh.mp h s ⟨hz, by linarith, h1⟩; linarith
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz

end RH.Thesis.PhotonFree

end
