-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean@fd8c500b (whole file; commit fd8c500b, the Fourier transform splits Sonin space into its +1 and -1 parts) :: RH.Thesis.CC.Skel.Fourier.isSonin_add
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean; laid out at the pin as module Plans.Nov07.SoninFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_isSonin_add
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace RH.Thesis.CC.Skel.Fourier

section
open RH.Thesis.CC.Skel
open scoped FourierTransform

/-- Sonin's space at cutoff `l` is closed under addition. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — Sonin's space is a linear subspace. -/
@[blueprint "thm:thesis-cc-skel-fourier-issonin-add"]
theorem isSonin_add {l : ℝ} {ξ η : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (hη : IsSonin l η) :
    IsSonin l (ξ + η) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_isSonin_add.solution

end

end RH.Thesis.CC.Skel.Fourier
