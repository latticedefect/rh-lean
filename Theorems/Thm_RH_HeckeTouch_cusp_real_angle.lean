-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean@7bb6abe26 (whole file; commit 7bb6abe26, plans 2026-11-22/hecke touch: HeckeTouch) :: RH.HeckeTouch.cusp_real_angle
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean; laid out at the pin as module Plans.Nov22.HeckeTouch = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HeckeTouch_cusp_real_angle
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.HeckeTouch

section
open YangMills RH.TouchStep
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **A photon-free Hecke frequency is a real angle**: `λ = 2√q cos θ` for a real `θ`. On the proof path it is the
cusp side of the touch: at real angles the ergosurfaces never meet. -/
@[blueprint "thm:rh-hecketouch-cusp-real-angle"]
theorem cusp_real_angle (hq : 0 < F.q) (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    ∃ θ : ℝ, lam = 2 * Real.sqrt F.q * Real.cos θ := by p2m_exact_reverting @P2MW.S_RH_HeckeTouch_cusp_real_angle.solution

end

end RH.HeckeTouch
