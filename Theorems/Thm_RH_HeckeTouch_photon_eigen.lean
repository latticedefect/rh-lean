-- GENERATED statement from intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean@7bb6abe26 (whole file; commit 7bb6abe26, plans 2026-11-22/hecke touch: HeckeTouch) :: RH.HeckeTouch.photon_eigen
-- (intake copy intake/raw/plans_2026-11-22/hecke_touch/HeckeTouch.lean; laid out at the pin as module Plans.Nov22.HeckeTouch = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HeckeTouch_photon_eigen
import Definitions.Def_U64_LatticeClasses
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace RH.HeckeTouch

section
open YangMills RH.TouchStep
variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- **The photon's Hecke value**: the constant vector has value `q + 1` (`ward`). -/
@[blueprint "thm:rh-hecketouch-photon-eigen"]
theorem photon_eigen (i : ι) : ∑ j, (F.count i j : ℝ) * 1 = (F.q : ℝ) + 1 := by p2m_exact_reverting @P2MW.S_RH_HeckeTouch_photon_eigen.solution

end

end RH.HeckeTouch
