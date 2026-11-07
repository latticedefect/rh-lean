-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean@fd8c500b (whole file; commit fd8c500b, the Fourier transform splits Sonin space into its +1 and -1 parts) :: RH.Thesis.CC.Skel.Fourier.fourier_fourier_of_even
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean; laid out at the pin as module Plans.Nov07.SoninFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_fourier_fourier_of_even
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

namespace RH.Thesis.CC.Skel.Fourier

section
open scoped FourierTransform

/-- On an even Schwartz function the Fourier transform is an involution: `𝓕 (𝓕 f) = f`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the Fourier transform is an involution on the even functions that make up Sonin's space. -/
@[blueprint "thm:thesis-cc-skel-fourier-fourier-fourier-of-even"]
theorem fourier_fourier_of_even (f : SchwartzMap ℝ ℂ) (hf : ∀ x, f (-x) = f x) :
    𝓕 (𝓕 (f : ℝ → ℂ)) = (f : ℝ → ℂ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_fourier_fourier_of_even.solution

end

end RH.Thesis.CC.Skel.Fourier
