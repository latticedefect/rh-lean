-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.brandtForm_mulVec_left
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_brandtForm_mulVec_left
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A matrix that is self-adjoint for the Eichler inner product and has real photon eigenvalue is self-adjoint for `brandtForm`. Proof path: the natural Hodge route; the `T_selfAdj` field of the natural Hodge level. -/
@[blueprint "thm:rh-naturalhodgewiring-brandtform-mulvec-left"]
lemma brandtForm_mulVec_left (M : Matrix (Fin B.H) (Fin B.H) ℂ) (lam : ℝ)
    (hsa : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v))
    (hph : M *ᵥ photon B.H = (lam : ℂ) • photon B.H) (u v : Fin B.H → ℂ) :
    brandtForm B (M *ᵥ u) v = brandtForm B u (M *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_brandtForm_mulVec_left.solution

end

end RH.NaturalHodgeWiring
