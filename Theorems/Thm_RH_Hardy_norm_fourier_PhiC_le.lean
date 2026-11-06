-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_fourier_PhiC_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_fourier_PhiC_le
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- **Φ̂ decays exponentially**: for `0 ≤ y₂ < π/4`, `‖Φ̂(ξ)‖ ≤ M e^{−2π y₂ |ξ|}`. -/
@[blueprint "thm:rh-hardy-norm-fourier-phic-le"]
theorem norm_fourier_PhiC_le {y₂ : ℝ} (hy0 : 0 ≤ y₂) (hy1 : y₂ < π / 4) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, ‖𝓕 (fun u : ℝ => PhiC u) ξ‖ ≤ M * Real.exp (-2 * π * y₂ * |ξ|) := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_fourier_PhiC_le.solution

end

end RH.Hardy
