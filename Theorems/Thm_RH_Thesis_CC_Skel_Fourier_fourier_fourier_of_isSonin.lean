-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean@fd8c500b (whole file; commit fd8c500b, the Fourier transform splits Sonin space into its +1 and -1 parts) :: RH.Thesis.CC.Skel.Fourier.fourier_fourier_of_isSonin
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean; laid out at the pin as module Plans.Nov07.SoninFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_fourier_fourier_of_isSonin
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace RH.Thesis.CC.Skel.Fourier

section
open RH.Thesis.CC.Skel
open scoped FourierTransform

/-- On Sonin's space the Fourier transform is an involution: `𝓕 (𝓕 ξ) = ξ`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the Fourier transform is an involution of Sonin's space, so the space splits by Fourier sign. -/
@[blueprint "thm:thesis-cc-skel-fourier-fourier-fourier-of-issonin"]
theorem fourier_fourier_of_isSonin {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (h : IsSonin l ξ) :
    𝓕 (𝓕 ξ) = ξ := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_fourier_fourier_of_isSonin.solution

end

end RH.Thesis.CC.Skel.Fourier
