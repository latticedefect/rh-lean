-- GENERATED from intake/raw/plans_2026-10-31/base/BaseCase.lean@71ec505 (namespace RH.Thesis.Base) :: RH.Thesis.Base.sq_integral_abs_le
-- (intake copy intake/raw/plans_2026-10-31/base/BaseCase.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.BaseCase = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Base_sq_integral_abs_le.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_Base_window_hasCompactSupport']; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_Base_window_hasCompactSupport
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Notation.Indicator
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.ConjExponents
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real

section

/-!

Photon-free positivity holds at every level `1 < x ≤ x₀` for some `x₀ > 1` (`photonFree_base`).
Route: Plancherel in the window normalisation `∫₀^∞ ĝ² = π ∫ g²` (`plancherel_window`, from Mathlib's
`HasCompactSupport.toSchwartzMap` + `SchwartzMap.integral_norm_sq_fourier`); the photon-free squeeze
`ĝ(τ) = ∫ g (cos τw − cosh(w/2))` (`cosTransform_photonFree`) with `|cos τw − cosh(w/2)| ≤ (T²/2 + ¼) a²`
(`cos_sub_cosh_le`) and Cauchy–Schwarz `(∫|g|)² ≤ log x ∫ g²` (`sq_integral_abs_le`) make the low band `[0, T]`
carry `O(a⁵)` of the mass; `k` is increasing (`archKernel_mono`, sealed) and `k(T) > 0` for some `T`
(`exists_archKernel_pos`, from the sealed `sharp_digamma_strip`); below `x = 2` the prime comb is empty.
Intake (not built).
-/

open RH.Thesis MeasureTheory Real

namespace RH.Thesis.Base

/-- Cauchy–Schwarz on the support: `(∫|g|)² ≤ log x · ∫ g²`. -/
lemma _root_.P2MW.S_RH_Thesis_Base_sq_integral_abs_le.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x) :
    (∫ w, |g w|) ^ 2 ≤ Real.log x * ∫ w, g w ^ 2 := by
  set a := Real.log x / 2 with ha
  have ha0 : 0 ≤ a := by have := Real.log_pos hx; positivity
  set S := Set.Icc (-a) a
  set h : ℝ → ℝ := S.indicator (fun _ => (1 : ℝ))
  have hcont : Continuous (fun w => |g w|) := hg.smooth.continuous.abs
  have hcs : HasCompactSupport (fun w => |g w|) := by
    show HasCompactSupport ((fun t : ℝ => |t|) ∘ g)
    exact (RH.Thesis.Base.window_hasCompactSupport hg).comp_left abs_zero
  have hgm : MemLp (fun w => |g w|) (ENNReal.ofReal 2) volume := hcont.memLp_of_hasCompactSupport hcs
  have hhm : MemLp h (ENNReal.ofReal 2) volume :=
    memLp_indicator_const _ measurableSet_Icc (1 : ℝ) (Or.inr (by simp))
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall (fun w => abs_nonneg (g w)))
    (Filter.Eventually.of_forall (fun w => Set.indicator_nonneg (fun _ _ => zero_le_one) w)) hgm hhm
  have e1 : (fun w => |g w| * h w) = fun w => |g w| := by
    funext w
    by_cases hw : w ∈ S
    · simp [h, hw]
    · have : a < |w| := by
        simp only [S, Set.mem_Icc, not_and_or, not_le] at hw
        rcases hw with h1 | h1
        · linarith [neg_abs_le w]
        · linarith [le_abs_self w]
      simp [h, hw, hg.support w this]
  have e2 : (fun w => |g w| ^ (2 : ℝ)) = fun w => g w ^ 2 := by
    funext w; rw [Real.rpow_two, sq_abs]
  have e3 : ∫ w, h w ^ (2 : ℝ) = Real.log x := by
    have : (fun w => h w ^ (2 : ℝ)) = h := by
      funext w; by_cases hw : w ∈ S <;> simp [h, hw]
    rw [this, integral_indicator_const _ measurableSet_Icc]
    simp
    rw [max_eq_left (by linarith), ha]
    ring
  rw [e1, e2, e3] at hH
  have hG : 0 ≤ ∫ w, g w ^ 2 := integral_nonneg (fun w => sq_nonneg _)
  have hL : 0 ≤ Real.log x := (Real.log_pos hx).le
  have hI : 0 ≤ ∫ w, |g w| := integral_nonneg (fun w => abs_nonneg _)
  calc (∫ w, |g w|) ^ 2 ≤ ((∫ w, g w ^ 2) ^ (1 / (2:ℝ)) * Real.log x ^ (1 / (2:ℝ))) ^ 2 :=
        pow_le_pow_left₀ hI hH 2
    _ = Real.log x * ∫ w, g w ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (Real.log x ^ _), ← Real.rpow_mul hG,
          ← Real.rpow_mul hL]
        norm_num
        ring

end RH.Thesis.Base

end
