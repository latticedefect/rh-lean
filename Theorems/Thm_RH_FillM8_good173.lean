-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.good173
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_good173
import Definitions.Def_RH_Tower_FillM8
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8

section
open scoped RealInnerProductSpace
open Matrix RH.EsTower RH.CascadeBridge RH.WeilCS

/-- The integer data `c173` satisfies `BrandtCert.Good 173`: `n = ssCount 173`, `2 * sum mass = 173 - 1`, positive masses, nonnegative entries, every row of `B` sums to 3, `mass i * B i j = mass j * B j i`, and `fr` is an involution preserving `mass` and `B`; checked by `decide +kernel`. Proof path: rh_of_cascadeBridge (a cascade bridge, a directed system of cascade levels each with a Hodge hypothesis, implies RH) — the level-173 Brandt data (dimension equal to the supersingular count, Eichler mass formula, nonnegativity, row sums 3, mass-self-adjointness, Fricke involution and isometry) entering the level-173 cascade level. -/
@[blueprint "thm:rh-fillm8-good173"]
theorem good173 : c173.Good 173 := by p2m_exact_reverting @P2MW.S_RH_FillM8_good173.solution

end

end RH.FillM8
