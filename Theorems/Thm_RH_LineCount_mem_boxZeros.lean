-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.LineCount.mem_boxZeros
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LineCount_mem_boxZeros
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- `mem_boxZeros` states `ρ ∈ boxZeros T ↔ ρ ∈ rect (boxLo T) (boxHi T) ∧ xi ρ = 0`. -/
@[blueprint "thm:rh-linecount-mem-boxzeros"]
theorem mem_boxZeros {T : ℝ} {ρ : ℂ} : ρ ∈ boxZeros T ↔ ρ ∈ rect (boxLo T) (boxHi T) ∧ xi ρ = 0 := by p2m_exact_reverting @P2MW.S_RH_LineCount_mem_boxZeros.solution

end

end RH.LineCount
