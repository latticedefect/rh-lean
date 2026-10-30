-- GENERATED from dag/plans/2026-10-29_walk_angle.md@80edec2 §2 :: RH.WalkAngle.gap_eq_angle
-- (intake copy intake/raw/plans_2026-10-29/walk_angle/S2_WalkAngle.lean: the plan's code block verbatim; compiled at the pin as module Plans.WalkAngle.S2_WalkAngle = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_WalkAngle_gap_eq_angle.solution`;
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

theorem _root_.P2MW.S_RH_WalkAngle_gap_eq_angle.solution (q : ℝ) (hq : 0 < q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2)
    (hθ : Real.cos θ ^ 2 = 1 / (q + 1)) :
    (√q - 1) ^ 2 = 2 * (q + 1) * Real.sin (θ - π / 4) ^ 2 := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hq1 : 0 < q + 1 := by linarith
  have hs2 : Real.sin θ ^ 2 = q / (q + 1) := by
    have := Real.sin_sq_add_cos_sq θ; field_simp at hθ ⊢; nlinarith
  have hcs : Real.sin θ * Real.cos θ = √q / (q + 1) := by
    have hpos : 0 ≤ Real.sin θ * Real.cos θ := mul_nonneg hs hc
    have hsq : (Real.sin θ * Real.cos θ) ^ 2 = (√q / (q + 1)) ^ 2 := by
      rw [mul_pow, hs2, hθ, div_pow, sq_sqrt hq.le]; field_simp
    have hr : 0 ≤ √q / (q + 1) := div_nonneg (sqrt_nonneg _) hq1.le
    nlinarith [sq_nonneg (Real.sin θ * Real.cos θ - √q / (q + 1)),
      sq_nonneg (Real.sin θ * Real.cos θ + √q / (q + 1))]
  have hsub : Real.sin (θ - π / 4) = (Real.sin θ - Real.cos θ) * (√2 / 2) := by
    rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]; ring
  rw [hsub, mul_pow, div_pow, sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hexp : (Real.sin θ - Real.cos θ) ^ 2 = 1 - 2 * (√q / (q + 1)) := by
    have := Real.sin_sq_add_cos_sq θ; nlinarith [hcs]
  rw [hexp]
  have hsq : √q ^ 2 = q := sq_sqrt hq.le
  field_simp
  nlinarith [hsq]

end RH.WalkAngle

end
