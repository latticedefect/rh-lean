-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.L167data_level
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_L167data_level
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.Thesis.Ramanujan167

/-- `L167data.toCascadeLevel.level = 167` and `Module.finrank ℝ L167data.toCascadeLevel.V = 15`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — builds a cascade level of dimension equal to the number of classes from generic level data (the level builder). -/
@[blueprint "thm:rh-estower-l167data-level"]
theorem L167data_level : L167data.toCascadeLevel.level = 167 ∧ Module.finrank ℝ L167data.toCascadeLevel.V = 15 := by p2m_exact_reverting @P2MW.S_RH_EsTower_L167data_level.solution

end

end RH.EsTower
