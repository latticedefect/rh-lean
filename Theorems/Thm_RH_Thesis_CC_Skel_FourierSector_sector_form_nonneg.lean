-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean@38600b3c (whole file; commit 38600b3c, the Fourier-sector split of a projection commuting with a self-adjoint involution) :: RH.Thesis.CC.Skel.FourierSector.sector_form_nonneg
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean; laid out at the pin as module Plans.Nov07.SectorSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_FourierSector_sector_form_nonneg
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Order.Defs.PartialOrder

namespace RH.Thesis.CC.Skel.FourierSector

section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- In a star-ordered ring, for a self-adjoint idempotent `P`, `U * P * star U` is nonnegative. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — applied to the two Fourier sectors, both sector forms of the semilocal Sonin double are nonnegative. -/
@[blueprint "thm:thesis-cc-skel-fouriersector-sector-form-nonneg"]
theorem sector_form_nonneg [PartialOrder A] [StarOrderedRing A] (P U : A) (hP : IsStarProjection P) :
    0 ≤ U * P * star U := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_FourierSector_sector_form_nonneg.solution

end

end RH.Thesis.CC.Skel.FourierSector
