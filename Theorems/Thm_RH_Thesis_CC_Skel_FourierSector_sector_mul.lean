-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean@38600b3c (whole file; commit 38600b3c, the Fourier-sector split of a projection commuting with a self-adjoint involution) :: RH.Thesis.CC.Skel.FourierSector.sector_mul
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean; laid out at the pin as module Plans.Nov07.SectorSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_FourierSector_sector_mul
import Definitions.Def_RH_Sonin_SectorSplit
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs

namespace RH.Thesis.CC.Skel.FourierSector

section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
/-- For a self-adjoint idempotent `S` and `F` with `F * F = 1` commuting with `S`, the two sectors are orthogonal: `sectorPlus S F * sectorMinus S F = 0`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the two Fourier sectors of the Sonin projection are orthogonal. -/
@[blueprint "thm:thesis-cc-skel-fouriersector-sector-mul"]
theorem sector_mul (S F : A) (hS : IsStarProjection S) (hFF : F * F = 1) (hc : F * S = S * F) :
    sectorPlus S F * sectorMinus S F = 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_FourierSector_sector_mul.solution

end

end RH.Thesis.CC.Skel.FourierSector
