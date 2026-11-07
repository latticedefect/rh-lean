-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.cascadeLevel_dim
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_cascadeLevel_dim
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- For `L : LevelData ι` with `Nonempty ι`, `L.toCascadeLevel.level = L.q` and `Module.finrank ℝ L.toCascadeLevel.V = Fintype.card ι`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — builds a cascade level of dimension equal to the number of classes from generic level data (the level builder). -/
@[blueprint "thm:rh-estower-cascadelevel-dim"]
theorem cascadeLevel_dim [Nonempty ι] (L : LevelData ι) :
    L.toCascadeLevel.level = L.q ∧ Module.finrank ℝ L.toCascadeLevel.V = Fintype.card ι := by p2m_exact_reverting @P2MW.S_RH_EsTower_cascadeLevel_dim.solution

end

end RH.EsTower
