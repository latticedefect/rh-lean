-- GENERATED statement from intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean@aed017b (namespace RH.Thesis.GoldenKernel) :: RH.Thesis.GoldenKernel.primeCos_zero_le
-- (intake copy intake/raw/plans_2026-10-31/golden_kernel/GoldenKernel.lean; laid out at the pin as module Plans.Oct31.GoldenKernel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit14 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_GoldenKernel_primeCos_zero_le
import Definitions.Def_RH_Thesis_GoldenKernel
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.Thesis.GoldenKernel

open RH.Thesis MeasureTheory

@[blueprint "thm:thesis-goldenkernel-primecos-zero-le"]
theorem primeCos_zero_le {x : ℝ} (hx : 1 < x) :
    primeCos 1 x 0 ≤ primeCos Real.goldenRatio (x ^ Real.goldenRatio) 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_GoldenKernel_primeCos_zero_le.solution

end RH.Thesis.GoldenKernel
