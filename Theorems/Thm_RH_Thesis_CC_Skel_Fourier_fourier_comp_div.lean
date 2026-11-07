-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean@b34eb824 (whole file; commit b34eb824, the Fourier transform of a dilation; even windows commute with the Fourier transform) :: RH.Thesis.CC.Skel.Fourier.fourier_comp_div
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean; laid out at the pin as module Plans.Nov07.ThetaFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_fourier_comp_div
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Thesis.CC.Skel.Fourier

section
open MeasureTheory
open scoped FourierTransform

/-- The Fourier transform of a dilation: for `ρ > 0`, `𝓕 (x ↦ f (x / ρ)) y = ρ • 𝓕 f (ρ y)`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the dilation identity behind the commutation of windows with the Fourier transform. -/
@[blueprint "thm:thesis-cc-skel-fourier-fourier-comp-div"]
theorem fourier_comp_div (f : ℝ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (y : ℝ) :
    𝓕 (fun x => f (x / ρ)) y = (ρ : ℂ) • 𝓕 f (ρ * y) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_fourier_comp_div.solution

end

end RH.Thesis.CC.Skel.Fourier
