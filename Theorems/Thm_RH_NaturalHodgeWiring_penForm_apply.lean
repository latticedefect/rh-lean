-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.penForm_apply
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_penForm_apply
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The value of `penForm`. Proof path: the natural Hodge route; unfolding lemma for the pencil form of a Brandt level. -/
@[blueprint "thm:rh-naturalhodgewiring-penform-apply"]
lemma penForm_apply (ℓ : ℕ) (u v : Fin B.H → ℝ) :
    penForm B ℓ u v = -(B.pen ℓ (toC B u) (toC B v)).re := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_penForm_apply.solution

end

end RH.NaturalHodgeWiring
