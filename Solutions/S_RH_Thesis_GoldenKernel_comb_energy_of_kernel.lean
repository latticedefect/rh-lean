-- GENERATED from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.comb_energy_of_kernel
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.GoldenKernel = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_GoldenKernel_comb_energy_of_kernel.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_GoldenKernel_combAt_eq_integral']; bundles: ['Def_RH_Thesis_GoldenKernel'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit14.json (gen.py --units unit14).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_GoldenKernel
import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_Thesis_GoldenKernel_combAt_eq_integral
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Analysis.Complex.Trigonometric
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Real.GoldenRatio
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

/-!

On the frozen `Def_RH_Thesis_WeilForm`, LSP-checked at the pin (pure trio):
* `combAt_eq_integral`: given the cosine representation of the autocorrelation, the comb at `log n / λ` is
  `(1/π) ∫₀^∞ ĝ² P_{λ,y}` with the prime cosine sum `P_{λ,y}(τ) = Σ_{n≤y} Λ(n) n^{−1/2} cos(τ log n / λ)`.
* `comb_energy_of_kernel`: the comb-and-energy part of the golden step follows from the pointwise kernel inequality
  `(k(τ) − k(τ/φ))/2 ≤ P_{1,x}(τ) − P_{φ,x^φ}(τ)` on `τ > 0`.
* `primeCos_zero_le`: at `τ = 0` the comparison goes the wrong way (`P_{1,x}(0) ≤ P_{φ,x^φ}(0)`).
Intake (not built).
-/

open RH.Thesis MeasureTheory

namespace RH.Thesis.GoldenKernel

theorem _root_.P2MW.S_RH_Thesis_GoldenKernel_comb_energy_of_kernel.solution (g : ℝ → ℝ) (x : ℝ)
    (hinv : ∀ t, autocorr g t = (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t))
    (hint : ∀ t, IntegrableOn (fun τ => cosTransform g τ ^ 2 * Real.cos (τ * t)) (Set.Ioi 0))
    (hA : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel u) (Set.Ioi 0))
    (hB : IntegrableOn (fun u => cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) (Set.Ioi 0))
    (hP1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * primeCos 1 x τ) (Set.Ioi 0))
    (hPφ : IntegrableOn (fun τ => cosTransform g τ ^ 2 * primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ)
      (Set.Ioi 0))
    (hker : ∀ τ, 0 < τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
        ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ) :
    (1 / (2 * Real.pi)) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u)
        - ∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio))
      ≤ combAt 1 x g - combAt Real.goldenRatio (x ^ Real.goldenRatio) g := by
  rw [RH.Thesis.GoldenKernel.combAt_eq_integral g 1 x hinv hint, RH.Thesis.GoldenKernel.combAt_eq_integral g _ _ hinv hint, ← mul_sub, ← integral_sub hP1 hPφ,
    ← integral_sub hA hB]
  have hpi := Real.pi_pos
  have hmono : (∫ u in Set.Ioi (0 : ℝ), (cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) / 2)
      ≤ ∫ τ in Set.Ioi (0 : ℝ), (cosTransform g τ ^ 2 * primeCos 1 x τ
        - cosTransform g τ ^ 2 * primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ) := by
    apply setIntegral_mono_on ((hA.sub hB).div_const 2) (hP1.sub hPφ) measurableSet_Ioi
    intro τ hτ
    simp only [Pi.sub_apply]
    have := hker τ hτ
    have hsq : 0 ≤ cosTransform g τ ^ 2 := sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left this hsq]
  rw [integral_div] at hmono
  have : (1 / (2 * Real.pi)) * (∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio))
      = (1 / Real.pi) * ((∫ u in Set.Ioi (0 : ℝ), cosTransform g u ^ 2 * archKernel u
        - cosTransform g u ^ 2 * archKernel (u / Real.goldenRatio)) / 2) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

end RH.Thesis.GoldenKernel

end
