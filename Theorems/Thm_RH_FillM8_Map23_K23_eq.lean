-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Map23.K23_eq
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Map23_K23_eq
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Map23

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The kernel `K` of `c23.toLevelData` equals the explicit matrix `K23`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the transition map from level 23 to level 67: the kernel matrix of the level-23 data equals the explicit matrix. -/
@[blueprint "thm:rh-fillm8-map23-k23-eq"]
theorem K23_eq : (c23.toLevelData (by norm_num) (by norm_num) good23).K = K23 := by p2m_exact_reverting @P2MW.S_RH_FillM8_Map23_K23_eq.solution

end

end RH.FillM8.Map23
