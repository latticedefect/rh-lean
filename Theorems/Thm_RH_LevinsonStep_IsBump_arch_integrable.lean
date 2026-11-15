-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.IsBump.arch_integrable
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_IsBump_arch_integrable
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_U63_OddPrimeTwo
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory RH.OddPrimeTwo
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- The archimedean integrand of the stationary form is integrable. -/
@[blueprint "thm:rh-levinsonstep-isbump-arch-integrable"]
theorem IsBump.arch_integrable (h : IsBump a b u) :
    IntegrableOn (fun τ => (cosTransform u τ ^ 2 + sinTransform u τ ^ 2) * archKernel τ) (Set.Ioi 0) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_IsBump_arch_integrable.solution

end

end RH.LevinsonStep
