-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.photonProj_eq
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_photonProj_eq
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon projection is `u ↦ B(u, H) • H` for the unit photon `H`. Proof path: the natural Hodge route; shows the scaling maps between levels commute with the photon projection. -/
@[blueprint "thm:rh-naturalhodgewiring-photonproj-eq"]
lemma photonProj_eq (hH : 0 < B.H) (u : Fin B.H → ℂ) :
    photonProj B u = brandtForm B u (unitPhoton B) • unitPhoton B := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_photonProj_eq.solution

end

end RH.NaturalHodgeWiring
