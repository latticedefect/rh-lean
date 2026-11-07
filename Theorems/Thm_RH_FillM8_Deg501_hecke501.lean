-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.hecke501
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_hecke501
import Definitions.Def_RH_Tower_FillM8
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- For all `c : Fin 56` and `j : Fin 15`, the sum of `c501.B c c'` over `c'` with `deg501 c' = j` equals `c167.B (deg501 c) j`; checked by `decide +kernel`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — Hecke compatibility of the degeneracy map from level 167. -/
@[blueprint "thm:rh-fillm8-deg501-hecke501"]
theorem hecke501 : ∀ (c : Fin 56) (j : Fin 15),
    ∑ c' ∈ Finset.univ.filter (fun c' => deg501 c' = j), c501.B c c' = c167.B (deg501 c) j := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_hecke501.solution

end

end RH.FillM8.Deg501
