-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean@38600b3c (whole file; commit 38600b3c, the Fourier-sector split of a projection commuting with a self-adjoint involution) :: RH.Thesis.CC.Skel.FourierSector.sector_isStarProjection_aux
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean; laid out at the pin as module Plans.Nov07.SectorSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_FourierSector_sector_isStarProjection_aux
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH.Thesis.CC.Skel.FourierSector

section
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- For `ε = ±1`, a self-adjoint idempotent `S` and a self-adjoint involution `F` commuting with it, `(1/2) • (S * (1 + ε • F))` is a self-adjoint idempotent. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — applied to the Sonin projection and the Fourier transform, both Fourier sectors are projections. -/
@[blueprint "thm:thesis-cc-skel-fouriersector-sector-isstarprojection-aux"]
theorem sector_isStarProjection_aux (S F : A) (ε : ℂ) (hε : ε = 1 ∨ ε = -1)
    (hS : IsStarProjection S) (hF : IsSelfAdjoint F) (hFF : F * F = 1) (hc : F * S = S * F) :
    IsStarProjection ((1 / 2 : ℂ) • (S * (1 + ε • F))) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_FourierSector_sector_isStarProjection_aux.solution

end

end RH.Thesis.CC.Skel.FourierSector
