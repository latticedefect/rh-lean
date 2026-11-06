-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.LineCount.analyticOrderNatAt_xi_pos
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LineCount_analyticOrderNatAt_xi_pos
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.Thesis.Xi

/-- At a zero of xi, its analytic order is a positive natural number. -/
@[blueprint "thm:rh-linecount-analyticordernatat-xi-pos"]
theorem analyticOrderNatAt_xi_pos {ρ : ℂ} (h : xi ρ = 0) : 0 < analyticOrderNatAt xi ρ := by p2m_exact_reverting @P2MW.S_RH_LineCount_analyticOrderNatAt_xi_pos.solution

end

end RH.LineCount
