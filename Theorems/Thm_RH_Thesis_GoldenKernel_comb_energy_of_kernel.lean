-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.comb_energy_of_kernel
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean; laid out at the pin as module Plans.Oct31.GoldenKernel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenKernel_comb_energy_of_kernel
import Definitions.Def_RH_Thesis_GoldenKernel
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.GoldenKernel

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-goldenkernel-comb-energy-of-kernel"]
theorem comb_energy_of_kernel (g : ℝ → ℝ) (x : ℝ)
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
      ≤ combAt 1 x g - combAt Real.goldenRatio (x ^ Real.goldenRatio) g := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenKernel_comb_energy_of_kernel.solution

end RH.Thesis.GoldenKernel
