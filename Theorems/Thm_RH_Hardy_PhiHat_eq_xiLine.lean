-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.PhiHat_eq_xiLine
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_PhiHat_eq_xiLine
import Definitions.Def_RH_Hardy
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

open RH.Thesis.Polya in
/-- **Φ̂ is Riemann's Ξ**: `Φ̂(ξ) = ∫ Φ(u) cos(2πξu) du = 2 H(0, 2πξ) = ½ Ξ(2πξ)`. -/
@[blueprint "thm:rh-hardy-phihat-eq-xiline"]
theorem PhiHat_eq_xiLine (ξ : ℝ) :
    PhiHat ξ = ((∫ u : ℝ, Phi u * Real.cos (2 * π * ξ * u) : ℝ) : ℂ) ∧
      PhiHat ξ = 1 / 2 * xiLine ((2 * π * ξ : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_Hardy_PhiHat_eq_xiLine.solution

end

end RH.Hardy
