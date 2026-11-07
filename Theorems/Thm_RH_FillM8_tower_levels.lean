-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.tower_levels
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_tower_levels
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- For every `q` in `levelPrimes`, `LevelBundle q` holds: Brandt certificate data passing `Good q`, an LDLᵀ certificate passing its check, `n = ssCount q`, and a `CascadeLevel` of level `q`, primes `{2}` and dimension `n` with `HodgeHyp` and positive photon norm. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — a tower level at every prime level q among the 58 primes from 11 to 293. -/
@[blueprint "thm:rh-fillm8-tower-levels"]
theorem tower_levels : ∀ q ∈ levelPrimes, LevelBundle q := by p2m_exact_reverting @P2MW.S_RH_FillM8_tower_levels.solution

end

end RH.FillM8
