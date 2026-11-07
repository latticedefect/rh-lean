-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.b19
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_b19
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `LevelBundle 19` holds, obtained from `c19.bundle` with `good19`, `r19` and `ram19`: certificate data passing `Good 19` and an LDLᵀ certificate, `n = ssCount 19`, and a `CascadeLevel` of level `19`, Hecke primes `{2}` and dimension `n` with `HodgeHyp` and positive photon norm. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — LevelBundle 19: a cascade level at q = 19 with the Hodge hypothesis and dimension ssCount. -/
@[blueprint "thm:rh-fillm8-b19"]
theorem b19 : LevelBundle 19 := by p2m_exact_reverting @P2MW.S_RH_FillM8_b19.solution

end

end RH.FillM8
