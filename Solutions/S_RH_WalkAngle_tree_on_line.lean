-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §2 :: RH.WalkAngle.tree_on_line
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S2_WalkAngle.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S2_WalkAngle = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_tree_on_line.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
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

open Real
namespace RH.WalkAngle

theorem _root_.P2MW.S_RH_WalkAngle_tree_on_line.solution (q : ℝ) (hq : 0 < q) (t : ℝ) :
    (q : ℂ) ^ ((1 / 2 : ℂ) + t * Complex.I) + (q : ℂ) ^ (1 - ((1 / 2 : ℂ) + t * Complex.I))
      = ((2 * √q * Real.cos (t * Real.log q) : ℝ) : ℂ) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have e1 : (1 : ℂ) - ((1 / 2 : ℂ) + t * Complex.I) = (1 / 2 : ℂ) + (-t) * Complex.I := by ring
  rw [e1, Complex.cpow_def_of_ne_zero hq', Complex.cpow_def_of_ne_zero hq']
  rw [← Complex.ofReal_log hq.le]
  push_cast
  rw [show (Real.log q : ℂ) * (1 / 2 + t * Complex.I) = (Real.log q * (1/2) : ℂ) + (t * Real.log q) * Complex.I by ring,
      show (Real.log q : ℂ) * (1 / 2 + -t * Complex.I) = (Real.log q * (1/2) : ℂ) + (-(t * Real.log q)) * Complex.I by ring,
      Complex.exp_add, Complex.exp_add]
  have hs' : (√q : ℂ) = Complex.exp (Real.log q * (1/2)) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hq]; push_cast; ring_nf
  rw [← hs', Complex.cos.eq_1]
  rw [show (-(↑t * ↑(Real.log q)) * Complex.I) = -((↑t * ↑(Real.log q)) * Complex.I) by ring]
  ring_nf

end RH.WalkAngle

end
