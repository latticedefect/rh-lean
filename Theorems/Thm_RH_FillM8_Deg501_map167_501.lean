-- GENERATED statement from intake/raw/plans_2026-11-03/fill/FillM8.lean@b1c6344f (lines 1-21, 967-2762; commit b1c6344f, FillM8 Parts 1-6 (Part 0, lines 22-966, is a verbatim copy of es_tower/EsTower.lean, imported instead)) :: RH.Plans.FillM8.Deg501.map167_501
-- (intake copy intake/raw/plans_2026-11-03/fill/FillM8.lean; laid out at the pin as module Plans.Nov03.FillM8 = config preamble + lines 1-21, 967-2762 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FillM8_Deg501_map167_501
import Definitions.Def_RH_Tower_FillM8
import Definitions.Def_RH_CascadeBridge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.FillM8.Deg501

section
open scoped RealInnerProductSpace
open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.FillM8

/-- The linear map `e501` satisfies, for the Hodge form `B`, `N501.B (e501 a) (e501 b) = C167.B a b`, `e501 C167.H = N501.H`, `e501 (C167.F v) = N501.F (e501 v)`, and `e501 (C167.T 2 v) = N501.T 2 (e501 v)`, where `C167`, `N501` are built from the integer data `c167`, `c501`. Proof path: rh_of_cascadeBridge (a CascadeBridge, a directed system of levels with compatible transition maps, implies RH) — the degeneracy from level 167 to 167*3 is a transition map: an isometry preserving the photon, the Fricke involution and the Hecke operator at 2. -/
@[blueprint "thm:rh-fillm8-deg501-map167-501"]
theorem map167_501 :
    (∀ a b, N501.B (e501 a) (e501 b) = C167.B a b) ∧ e501 C167.H = N501.H ∧
    (∀ v, e501 (C167.F v) = N501.F (e501 v)) ∧ ∀ v, e501 (C167.T 2 v) = N501.T 2 (e501 v) := by p2m_exact_reverting @P2MW.S_RH_FillM8_Deg501_map167_501.solution

end

end RH.FillM8.Deg501
