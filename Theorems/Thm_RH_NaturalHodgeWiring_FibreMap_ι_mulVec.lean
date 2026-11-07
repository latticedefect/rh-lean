-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.FibreMap.ι_mulVec
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_FibreMap_ι_mulVec
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Group.Pi.Basic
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
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring.FibreMap

section
open RH.BrandtTower Matrix
variable {p : ℕ}
variable {B' B : BrandtTower p} (F : FibreMap B' B)

/-- `ι` commutes with the Brandt matrix `T ℓ` at every prime `ℓ`. Proof path: the natural Hodge route; the `ι_T` field of the natural Hodge level, from the Hecke law of the forgetful map of class sets. -/
@[blueprint "thm:rh-naturalhodgewiring-fibremap-mulvec"]
lemma ι_mulVec (ℓ : ℕ) (hℓ : ℓ.Prime) (u : Fin B.H → ℂ) :
    F.ι (B.T ℓ *ᵥ u) = B'.T ℓ *ᵥ F.ι u := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_FibreMap_ι_mulVec.solution

end

end RH.NaturalHodgeWiring.FibreMap
