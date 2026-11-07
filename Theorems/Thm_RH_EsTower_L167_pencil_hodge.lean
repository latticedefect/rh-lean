-- GENERATED statement from intake/raw/plans_2026-11-02/es_tower/EsTower.lean@37fa95b3 (whole file; commit 37fa95b3, the Eichler-Shimura tower data and its Ramanujan, Hodge and pencil lemmas) :: RH.EsTower.L167_pencil_hodge
-- (intake copy intake/raw/plans_2026-11-02/es_tower/EsTower.lean; laid out at the pin as module Plans.Nov02.EsTower = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EsTower_L167_pencil_hodge
import Definitions.Def_RH_Tower_EsTower
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.EsTower

section
open scoped RealInnerProductSpace
open Matrix RH.Thesis.Ramanujan167

/-- `HodgeHyp (pencilForm L167data.m (2 * √2) (L167data.B 2)) (fun _ => 1)`. Proof path: rh_of_cascadeBridge (a cascade bridge, a family of finite levels satisfying the Hodge hypothesis with exhausting linear maps, implies RH) — the level builder specialised to the level-167 data. -/
@[blueprint "thm:rh-estower-l167-pencil-hodge"]
theorem L167_pencil_hodge :
    RH.WeilCS.HodgeHyp (pencilForm L167data.m (2 * Real.sqrt 2) (L167data.B 2)) (fun _ => 1) := by p2m_exact_reverting @P2MW.S_RH_EsTower_L167_pencil_hodge.solution

end

end RH.EsTower
