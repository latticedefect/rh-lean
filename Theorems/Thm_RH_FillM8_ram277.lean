-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.ram277
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_ram277
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The rational certificate `r277` satisfies `RamCert.Good c277`: `c277.Ncert = r277.L * diagonal r277.D * r277.Lᵀ` over `ℚ` and every entry of `r277.D` is nonnegative; checked by `decide +kernel`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — a rational LDL^T factorisation with nonnegative diagonal certifying the Ramanujan bound at the prime 2 for the level q=277. -/
@[blueprint "thm:rh-fillm8-ram277"]
theorem ram277 : r277.Good c277 := by p2m_exact_reverting @P2MW.S_RH_FillM8_ram277.solution

end

end RH.FillM8
