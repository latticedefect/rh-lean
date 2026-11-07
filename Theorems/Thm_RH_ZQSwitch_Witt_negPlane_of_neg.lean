-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean@9413496b (whole file; commit 9413496b, the hyperbolic Witt plane and its negative planes) :: RH.ZQSwitch.Witt.negPlane_of_neg
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean; laid out at the pin as module Plans.Nov07.HyperbolicKappa = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_Witt_negPlane_of_neg
import Definitions.Def_RH_ZQSwitch_HyperbolicKappa
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic

namespace RH.ZQSwitch.Witt

section
open RH.BrandtTower Complex
variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- For a sesquilinear `fW` with a vector `w` of negative real value, `((1, -1), 0)` and `((0, 0), w)` span a negative plane of the hyperbolic plane added to `fW`. A second negative square anywhere breaks "no negative plane". -/
@[blueprint "thm:rh-zqswitch-witt-negplane-of-neg"]
theorem negPlane_of_neg (fW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (w : W) (hw : (fW w w).re < 0) :
    NegPlaneG (plusHyp (fun x y => fW x y)) ((1, -1), 0) ((0, 0), w) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_Witt_negPlane_of_neg.solution

end

end RH.ZQSwitch.Witt
