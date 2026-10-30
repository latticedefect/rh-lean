-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §2 :: RH.WalkAngle.tree_eq_two_sqrt_iff
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S2_WalkAngle.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S2_WalkAngle = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_tree_eq_two_sqrt_iff.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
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

theorem _root_.P2MW.S_RH_WalkAngle_tree_eq_two_sqrt_iff.solution (q : ℝ) (hq : 1 < q) (σ : ℝ) :
    q ^ σ + q ^ (1 - σ) = 2 * √q ↔ σ = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  set a := q ^ σ with ha
  set b := q ^ (1 - σ) with hb
  have h1 : 0 < a := rpow_pos_of_pos hq0 σ
  have h2 : 0 < b := rpow_pos_of_pos hq0 _
  have hprod : a * b = q := by rw [ha, hb, ← rpow_add hq0]; simp
  have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
  have key : a + b - 2 * √q = (√a - √b) ^ 2 := by
    have := sq_sqrt h1.le; have := sq_sqrt h2.le
    nlinarith [hsq]
  constructor
  · intro h
    have h0 : (√a - √b) ^ 2 = 0 := by linarith
    have hab : √a = √b := by nlinarith [sq_nonneg (√a - √b)]
    have hab' : a = b := by
      have := congrArg (· ^ 2) hab; simpa [sq_sqrt h1.le, sq_sqrt h2.le] using this
    have : σ = 1 - σ := (Real.rpow_right_inj hq0 (ne_of_gt hq)).1 hab'
    linarith
  · intro h
    subst h
    norm_num [ha, hb]
    rw [sqrt_eq_rpow]; ring

end RH.WalkAngle

end
