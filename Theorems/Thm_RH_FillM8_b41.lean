-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.b41
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_b41
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `LevelBundle 41` holds, obtained from `c41.bundle` with `good41`, `r41` and `ram41`: certificate data passing `Good 41` and an LDLᵀ certificate, `n = ssCount 41`, and a `CascadeLevel` of level `41`, Hecke primes `{2}` and dimension `n` with `HodgeHyp` and positive photon norm. Proof path: rh_of_cascadeBridge (a cascade bridge, a directed system of cascade levels each with a Hodge hypothesis, implies RH) — the level-41 cascade level, with its Hodge hypothesis and dimension equal to the supersingular count. -/
@[blueprint "thm:rh-fillm8-b41"]
theorem b41 : LevelBundle 41 := by p2m_exact_reverting @P2MW.S_RH_FillM8_b41.solution

end

end RH.FillM8
