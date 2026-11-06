-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.photon_is_ample_class
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_photon_is_ample_class
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If A0 x0 = c and c.x0 < 0 then negForm A0 x0 x0 is positive. -/
@[blueprint "thm:rh-hodge-photon-is-ample-class"]
theorem photon_is_ample_class (A₀ : Matrix n n ℝ) (c x₀ : n → ℝ) (hx : A₀ *ᵥ x₀ = c)
    (hR : c ⬝ᵥ x₀ < 0) : 0 < negForm A₀ x₀ x₀ := by p2m_exact_reverting @P2MW.S_RH_Hodge_photon_is_ample_class.solution

end

end RH.Hodge
