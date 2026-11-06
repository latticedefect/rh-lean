-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.iteratedDeriv_PhiC_eq_integral
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_iteratedDeriv_PhiC_eq_integral
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- **Φ's derivatives as Fourier moments**: `Φ^{(m)}(w) = ∫ (2πiξ)^m e^{2πiξw} Φ̂(ξ) dξ` on the strip. -/
@[blueprint "thm:rh-hardy-iteratedderiv-phic-eq-integral"]
theorem iteratedDeriv_PhiC_eq_integral (m : ℕ) {w : ℂ} (hw : w ∈ PhiStrip) :
    iteratedDeriv m PhiC w = ∫ ξ : ℝ, (2 * π * I * ξ) ^ m * cexp (2 * π * I * ξ * w) * PhiHat ξ := by p2m_exact_reverting @P2MW.S_RH_Hardy_iteratedDeriv_PhiC_eq_integral.solution

end

end RH.Hardy
