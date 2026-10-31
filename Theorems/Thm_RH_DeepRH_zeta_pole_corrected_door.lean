-- GENERATED statement from intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean@138fc3b (namespace ZetaPoleDoor, renamed RH.DeepRH, and namespace RH.DeepRH) :: ZetaPoleDoor.zeta_pole_corrected_door
-- (intake copy intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean; laid out at the pin as module Plans.Oct31.DeepRHPrime = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit12 (Stage 2 spans; namespaces `EulerProbe` -> `RH.Euler`, `ZetaPoleDoor` -> `RH.DeepRH`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DeepRH_zeta_pole_corrected_door
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

namespace RH.DeepRH

open Complex Filter Topology MeasureTheory Set

@[blueprint "thm:rh-deeprh-zeta-pole-corrected-door"]
theorem zeta_pole_corrected_door (g : ℂ → ℂ)
    (hg : TendstoLocallyUniformlyOn
      (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
        Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
      g Filter.atTop {s : ℂ | 1 / 2 < s.re}) :
    ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_DeepRH_zeta_pole_corrected_door.solution

end RH.DeepRH
