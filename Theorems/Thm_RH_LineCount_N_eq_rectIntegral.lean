-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.LineCount.N_eq_rectIntegral
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LineCount_N_eq_rectIntegral
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- When no zero of xi lies on the boundary of the box, N(T) equals (2 pi i)^-1 times the contour integral of xi'/xi around it. -/
@[blueprint "thm:rh-linecount-n-eq-rectintegral"]
theorem N_eq_rectIntegral (T : ℝ) (hT : 0 ≤ T) (hbd : ∀ s ∈ bdry (boxLo T) (boxHi T), xi s ≠ 0) :
    (N T : ℂ) = (2 * π * I)⁻¹ * rectIntegral (fun s => 1 * logDeriv xi s) (boxLo T) (boxHi T) := by p2m_exact_reverting @P2MW.S_RH_LineCount_N_eq_rectIntegral.solution

end

end RH.LineCount
