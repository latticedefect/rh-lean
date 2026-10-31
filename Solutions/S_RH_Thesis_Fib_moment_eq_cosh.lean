-- GENERATED from intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean@f404361 (namespace RH.Thesis.Fib) :: RH.Thesis.Fib.moment_eq_cosh
-- (intake copy intake/raw/plans_2026-10-31/golden_ladder/GoldenLadder.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenLadder = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_Fib_moment_eq_cosh.solution`;
-- 2 inline helper(s) kept `private` in their source namespaces: ['window_hasCompactSupport', 'integrable_mul_cont'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_Fib_Moment'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Fib_Moment
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.Defs
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid.Defs
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Bases
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Continuous
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.EMetricSpace.Defs
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Uniformizable

section

/-!

On the frozen `Def_RH_Thesis_WeilForm` / `Def_RH_Thesis_PhotonFree`, checked through the Lean LSP at the pin (pure trio):
* `zeta_ne_zero_of_golden_induction`: photon-free positivity at a base `x₀ > 1` plus the golden step
  `PFLevel x → PFLevel (x^φ)` give the leaf (the ladder `x₀^(φⁿ)` is unbounded; positivity carries down).
* `isWindow_shrink`, `moment_shrink` (`M_c(g(φ·)) = φ⁻¹ M_{c/φ}(g)`), `doubly_golden_not_closed`,
  `golden_orbit_of_closed`: a photon condition closed under the step contains the whole orbit `φ^{-k}`.
* `autocorr_dilate`, `primeComb_dilate`, `poleMoment_dilate` and `golden_step_of_comb`: positivity of `h` at level `x`
  and the comb comparison `M₁² − φM_φ² + (1/2π)(∫ĥ²k − ∫ĥ²k(·/φ)) ≤ combAt 1 x h − combAt φ (x^φ) h` give positivity
  of `h(·/φ)` at level `x^φ`.
* `moment_eq_cosh`, `moment_bounds`, `photon_term_le`: on nonnegative windows `M₁² − φM_φ² ≤ (cosh²(log x/4) − φ)(∫g)²`.
* `autocorr_bounds`, `combAt_bounds`: `0 ≤ A_g ≤ M∫g`, `0 ≤ combAt ≤ M (∫g) S(y)` for `0 ≤ g ≤ M`.
Intake (not built).
-/

open RH.Thesis MeasureTheory Filter

namespace RH.Thesis.Fib

private lemma window_hasCompactSupport {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) : HasCompactSupport g := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
  intro w hw
  apply hg.support
  simp only [Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with h | h
  · linarith [neg_le_abs w]
  · linarith [le_abs_self w]

private lemma integrable_mul_cont {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun w => g w * f w) :=
  (hg.smooth.continuous.mul hf).integrable_of_hasCompactSupport ((window_hasCompactSupport hg).mul_right)

/-- **Every photon moment of an even window is a cosh-average.** -/
theorem _root_.P2MW.S_RH_Thesis_Fib_moment_eq_cosh.solution {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (c : ℝ) :
    moment c g = ∫ w, g w * Real.cosh (c * w / 2) := by
  have h1 : moment c g = ∫ w, g w * Real.exp (c * w / 2) := by
    unfold moment
    rw [← integral_neg_eq_self]
    congr 1; funext w
    rw [hg.even]; congr 1; congr 1; ring
  have hsum : 2 * moment c g = ∫ w, g w * (2 * Real.cosh (c * w / 2)) := by
    have hA := integrable_mul_cont hg (f := fun w => Real.exp (-(c * w) / 2)) (by fun_prop)
    have hB := integrable_mul_cont hg (f := fun w => Real.exp (c * w / 2)) (by fun_prop)
    have : 2 * moment c g = (∫ w, g w * Real.exp (-(c * w) / 2)) + ∫ w, g w * Real.exp (c * w / 2) := by
      rw [two_mul]; nth_rewrite 2 [h1]; rfl
    rw [this, ← integral_add hA hB]
    congr 1; funext w
    rw [Real.cosh_eq]; ring_nf
  have : ∫ w, g w * (2 * Real.cosh (c * w / 2)) = 2 * ∫ w, g w * Real.cosh (c * w / 2) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  linarith

end RH.Thesis.Fib

end
