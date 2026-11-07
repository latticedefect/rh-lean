-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean@38600b3c (whole file; commit 38600b3c, the Fourier-sector split of a projection commuting with a self-adjoint involution) :: RH.Thesis.CC.Skel.FourierSector.sector_form_add
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean; laid out at the pin as module Plans.Nov07.SectorSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_FourierSector_sector_form_add
import Definitions.Def_RH_Sonin_SectorSplit
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic

namespace RH.Thesis.CC.Skel.FourierSector

section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarRing A] [StarModule ℂ A] in
/-- The sector forms add up: `U * sectorPlus S F * V + U * sectorMinus S F * V = U * S * V`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the window form of the semilocal Sonin double is the sum of its two Fourier-sector forms. -/
@[blueprint "thm:thesis-cc-skel-fouriersector-sector-form-add"]
theorem sector_form_add (S F U V : A) :
    U * sectorPlus S F * V + U * sectorMinus S F * V = U * S * V := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_FourierSector_sector_form_add.solution

end

end RH.Thesis.CC.Skel.FourierSector
