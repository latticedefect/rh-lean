-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §3 :: RH.WalkAngle.re_eq_half_of_real_of_lt
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S3_Mechanism.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S3_Mechanism = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_re_eq_half_of_real_of_lt.solution`;
-- 1 inline helper(s) kept `private` in their source namespaces: ['cpow_re_im'];
-- node dependencies imported as their Theorems/ stubs: ['RH_WalkAngle_tree_real_iff']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit9.json (gen.py --units unit9).
-- Renaming: namespace `RH.ShotScratch` -> `RH.Shot`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_WalkAngle_tree_real_iff
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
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

private lemma cpow_re_im (q : ℝ) (hq : 0 < q) (s : ℂ) :
    ((q : ℂ) ^ s).re = q ^ s.re * Real.cos (s.im * Real.log q) ∧
    ((q : ℂ) ^ s).im = q ^ s.re * Real.sin (s.im * Real.log q) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq', ← Complex.ofReal_log hq.le]
  have hre : ((Real.log q : ℂ) * s).re = Real.log q * s.re := by simp
  have him : ((Real.log q : ℂ) * s).im = Real.log q * s.im := by simp
  rw [Complex.exp_re, Complex.exp_im, hre, him, rpow_def_of_pos hq]
  constructor <;> ring_nf

theorem _root_.P2MW.S_RH_WalkAngle_re_eq_half_of_real_of_lt.solution (q : ℝ) (hq : 1 < q) (s : ℂ)
    (hreal : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).im = 0)
    (hlt : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ < 2 * √q) : s.re = 1 / 2 := by
  have hq0 : 0 < q := by linarith
  rcases (RH.WalkAngle.tree_real_iff q hq s).1 hreal with h | h
  · exact h
  · exfalso
    have hc : Real.cos (s.im * Real.log q) ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq (s.im * Real.log q); rw [h] at this; linarith
    have hre : ((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re
        = (q ^ s.re + q ^ (1 - s.re)) * Real.cos (s.im * Real.log q) := by
      rw [Complex.add_re, (cpow_re_im q hq0 s).1, (cpow_re_im q hq0 (1 - s)).1]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
      rw [show (0 - s.im) * Real.log q = -(s.im * Real.log q) by ring, Real.cos_neg]
      ring
    have hnorm : ‖(q : ℂ) ^ s + (q : ℂ) ^ (1 - s)‖ = |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| := by
      rw [← Complex.abs_re_eq_norm.mpr hreal]
    have hge : 2 * √q ≤ q ^ s.re + q ^ (1 - s.re) := by
      set a := q ^ s.re
      set b := q ^ (1 - s.re)
      have h1 : 0 < a := rpow_pos_of_pos hq0 _
      have h2 : 0 < b := rpow_pos_of_pos hq0 _
      have hprod : a * b = q := by simp only [a, b]; rw [← rpow_add hq0]; simp
      have hsq : √a * √b = √q := by rw [← sqrt_mul h1.le, hprod]
      have := sq_sqrt h1.le; have := sq_sqrt h2.le
      nlinarith [sq_nonneg (√a - √b), hsq]
    have hpos : 0 < q ^ s.re + q ^ (1 - s.re) := by positivity
    have habs : |((q : ℂ) ^ s + (q : ℂ) ^ (1 - s)).re| = q ^ s.re + q ^ (1 - s.re) := by
      rw [hre, abs_mul, abs_of_pos hpos]
      have : |Real.cos (s.im * Real.log q)| = 1 := by
        have := sq_abs (Real.cos (s.im * Real.log q)); nlinarith [abs_nonneg (Real.cos (s.im * Real.log q))]
      rw [this, mul_one]
    rw [hnorm, habs] at hlt
    linarith

end RH.WalkAngle

end
