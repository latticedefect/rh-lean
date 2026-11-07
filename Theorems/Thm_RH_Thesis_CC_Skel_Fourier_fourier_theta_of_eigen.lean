-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean@b34eb824 (whole file; commit b34eb824, the Fourier transform of a dilation; even windows commute with the Fourier transform) :: RH.Thesis.CC.Skel.Fourier.fourier_theta_of_eigen
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean; laid out at the pin as module Plans.Nov07.ThetaFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_fourier_theta_of_eigen
import Definitions.Def_RH_Thesis_CC_Skel
import Mathlib.Algebra.Group.Action.Pi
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
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC.Skel.Fourier

section
open RH.Thesis.CC.Skel MeasureTheory
open scoped FourierTransform

/-- An even, continuous, compactly supported window keeps each Fourier sign: if `𝓕 ξ = ε • ξ` then `𝓕 (theta g ξ) = ε • theta g ξ`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the windows keep each Fourier sector of Sonin's space. -/
@[blueprint "thm:thesis-cc-skel-fourier-fourier-theta-of-eigen"]
theorem fourier_theta_of_eigen (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (heven : ∀ w, g (-w) = g w) (ξ : SchwartzMap ℝ ℂ) (ε : ℂ)
    (hξ : 𝓕 (ξ : ℝ → ℂ) = ε • (ξ : ℝ → ℂ)) :
    𝓕 (theta g (ξ : ℝ → ℂ)) = ε • theta g (ξ : ℝ → ℂ) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_fourier_theta_of_eigen.solution

end

end RH.Thesis.CC.Skel.Fourier
