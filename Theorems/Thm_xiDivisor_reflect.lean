-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: xiDivisor_reflect
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_xiDivisor_reflect
import Definitions.Def_RH_Thesis_Hadamard
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- The multiplicity of the zero 1 - conj u equals that of u. -/
@[blueprint "thm:xidivisor-reflect"]
theorem xiDivisor_reflect (u : ℂ) : xiDivisor (1 - starRingEnd ℂ u) = xiDivisor u := by p2m_exact_reverting @P2MW.S_xiDivisor_reflect.solution

end
