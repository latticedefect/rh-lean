-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.fourier_PhiC_shift
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_fourier_PhiC_shift
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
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

/-- **Shifting Φ's Fourier integral to the line `Im w = y`**: `𝓕[Φ(· + iy)](ξ) = e^{−2πξy} 𝓕[Φ](ξ)`. -/
@[blueprint "thm:rh-hardy-fourier-phic-shift"]
theorem fourier_PhiC_shift {y : ℝ} (hy : |y| < π / 4) (ξ : ℝ) :
    𝓕 (fun u : ℝ => PhiC (u + y * I)) ξ = Real.exp (-2 * π * ξ * y) * 𝓕 (fun u : ℝ => PhiC u) ξ := by p2m_exact_reverting @P2MW.S_RH_Hardy_fourier_PhiC_shift.solution

end

end RH.Hardy
