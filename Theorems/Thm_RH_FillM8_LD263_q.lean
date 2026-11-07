-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.LD263_q
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_LD263_q
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- `LD263.q = 263` and `Fintype.card (Fin 23) = ssCount 263`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the level-263 data has level 263 and dimension 23, equal to the supersingular count. -/
@[blueprint "thm:rh-fillm8-ld263-q"]
theorem LD263_q : LD263.q = 263 ∧ Fintype.card (Fin 23) = ssCount 263 := by p2m_exact_reverting @P2MW.S_RH_FillM8_LD263_q.solution

end

end RH.FillM8
