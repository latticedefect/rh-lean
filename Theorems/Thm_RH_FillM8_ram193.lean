-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.ram193
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_ram193
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The rational certificate `r193` satisfies `RamCert.Good c193`: `c193.Ncert = r193.L * diagonal r193.D * r193.Lᵀ` over `ℚ` and every entry of `r193.D` is nonnegative; checked by `decide +kernel`. Proof path: rh_of_cascadeBridge (a cascade bridge, a directed system of cascade levels each with a Hodge hypothesis, implies RH) — the exact rational LDL^T certificate of the Ramanujan bound at l=2 for level 193, entering the level-193 cascade level. -/
@[blueprint "thm:rh-fillm8-ram193"]
theorem ram193 : r193.Good c193 := by p2m_exact_reverting @P2MW.S_RH_FillM8_ram193.solution

end

end RH.FillM8
