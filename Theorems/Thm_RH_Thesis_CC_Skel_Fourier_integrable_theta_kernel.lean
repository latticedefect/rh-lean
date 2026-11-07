-- GENERATED statement from intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean@b34eb824 (whole file; commit b34eb824, the Fourier transform of a dilation; even windows commute with the Fourier transform) :: RH.Thesis.CC.Skel.Fourier.integrable_theta_kernel
-- (intake copy intake/raw/plans_2026-11-07/sonin_fourier/ThetaFourier.lean; laid out at the pin as module Plans.Nov07.ThetaFourier = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit47 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_Skel_Fourier_integrable_theta_kernel
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.CC.Skel.Fourier

section
open MeasureTheory
open scoped FourierTransform

/-- For a continuous compactly supported `g` and a Schwartz `ξ`, the function `(w, v) ↦ 𝐞(-v y) • (g(w) e^{-w/2} ξ(v e^{-w}))` is integrable on `ℝ × ℝ`. Proof path: photonFree_le_two_of_dominates (SoninDominatesEval implies photon-free positivity for 1 < x ≤ 2) — the integrability for the exchange of integrals in the commutation of windows with the Fourier transform. -/
@[blueprint "thm:thesis-cc-skel-fourier-integrable-theta-kernel"]
theorem integrable_theta_kernel (g : ℝ → ℝ) (hg : Continuous g) (hgc : HasCompactSupport g)
    (ξ : SchwartzMap ℝ ℂ) (y : ℝ) :
    Integrable (fun p : ℝ × ℝ => 𝐞 (-(p.2 * y)) •
      (((g p.1 * Real.exp (-p.1 / 2) : ℝ) : ℂ) * ξ (p.2 * Real.exp (-p.1)))) (volume.prod volume) := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_Skel_Fourier_integrable_theta_kernel.solution

end

end RH.Thesis.CC.Skel.Fourier
