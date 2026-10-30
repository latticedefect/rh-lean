-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §2 :: RH.WalkAngle.magic_angle
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S2_WalkAngle.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S2_WalkAngle = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_magic_angle.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Order.Interval.Set.Defs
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

theorem _root_.P2MW.S_RH_WalkAngle_magic_angle.solution : Real.tan (Real.arccos (1 / √3) - π / 4) = (√2 - 1) ^ 2 := by
  have h3p : 0 < √3 := by positivity
  have h2p : 0 < √2 := by positivity
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = 2 := sq_sqrt (by norm_num)
  have hx : (1 / √3) ∈ Set.Icc (-1:ℝ) 1 := by
    constructor
    · have : 0 < 1 / √3 := by positivity
      linarith
    · rw [div_le_one h3p]; nlinarith
  have hcos : Real.cos (Real.arccos (1 / √3)) = 1 / √3 := Real.cos_arccos hx.1 hx.2
  have hsin : Real.sin (Real.arccos (1 / √3)) = √2 / √3 := by
    rw [Real.sin_arccos]
    rw [show (1:ℝ) - (1 / √3) ^ 2 = 2 / 3 by field_simp; nlinarith]
    rw [Real.sqrt_div (by norm_num)]
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub, hcos, hsin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hden : 1 / √3 * (√2 / 2) + √2 / √3 * (√2 / 2) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  field_simp
  nlinarith [h2, h3, mul_pos h2p h3p]

end RH.WalkAngle

end
