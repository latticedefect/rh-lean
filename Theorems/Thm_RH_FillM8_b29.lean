-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.b29
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_b29
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `LevelBundle 29` holds, obtained from `c29.bundle` with `good29`, `r29` and `ram29`: certificate data passing `Good 29` and an LDLᵀ certificate, `n = ssCount 29`, and a `CascadeLevel` of level `29`, Hecke primes `{2}` and dimension `n` with `HodgeHyp` and positive photon norm. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — LevelBundle 29: a cascade level at q = 29 with the Hodge hypothesis and dimension ssCount. -/
@[blueprint "thm:rh-fillm8-b29"]
theorem b29 : LevelBundle 29 := by p2m_exact_reverting @P2MW.S_RH_FillM8_b29.solution

end

end RH.FillM8
