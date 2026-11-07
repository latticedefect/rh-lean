-- GENERATED statement from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.WindowRealisationTower.photonProj_v
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalHodgeWiring_WindowRealisationTower_photonProj_v
import Definitions.Def_RH_NaturalHodgeWiring
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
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
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.NaturalHodgeWiring.WindowRealisationTower

section
open RH.BrandtTower Matrix
open RH.Thesis RH.NaturalHodge
variable (R : WindowRealisationTower)

/-- The photon projection of `v x g` vanishes on photon-free windows. Proof path: the natural Hodge route; identifies `heckeHat` with `T ℓ` on the window vectors, for the Hecke field of the natural Hodge level. -/
@[blueprint "thm:rh-naturalhodgewiring-windowrealisationtower-photonproj-v"]
lemma photonProj_v (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (hM : poleMoment g = 0) :
    photonProj (R.B x) (R.v x g) = 0 := by p2m_exact_reverting @P2MW.S_RH_NaturalHodgeWiring_WindowRealisationTower_photonProj_v.solution

end

end RH.NaturalHodgeWiring.WindowRealisationTower
