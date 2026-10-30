-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §3 :: RH.WalkAngle.tree_real_iff
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S3_Mechanism.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S3_Mechanism = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_tree_real_iff.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_WalkAngle_tree_im']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_WalkAngle_tree_im
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

open Real
namespace RH.WalkAngle

theorem _root_.P2MW.S_RH_WalkAngle_tree_real_iff.solution (q : ℝ) (hq : 1 < q) (s : ℂ) :
    ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0 ↔ s.re = 1 / 2 ∨ Real.sin (s.im * Real.log q) = 0 := by
  have hq0 : 0 < q := by linarith
  rw [RH.WalkAngle.tree_im q hq0, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro (h | h)
    · left; have := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 h; linarith
    · right; exact h
  · rintro (h | h)
    · left; rw [h]; norm_num
    · right; exact h

end RH.WalkAngle

end
