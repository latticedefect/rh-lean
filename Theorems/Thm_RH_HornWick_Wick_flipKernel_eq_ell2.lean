-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.Wick.flipKernel_eq_ell2
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_Wick_flipKernel_eq_ell2
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.HornWick.Wick

section
open scoped Real
open MeasureTheory Set Arch

/-- flipKernel τ = 2π · ellipticKernel 2 τ for every real τ. -/
@[blueprint "thm:rh-hornwick-wick-flipkernel-eq-ell2"]
theorem flipKernel_eq_ell2 (τ : ℝ) : flipKernel τ = 2 * π * ellipticKernel 2 τ := by p2m_exact_reverting @P2MW.S_RH_HornWick_Wick_flipKernel_eq_ell2.solution

end

end RH.HornWick.Wick
