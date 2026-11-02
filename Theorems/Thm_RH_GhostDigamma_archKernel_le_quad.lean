-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.archKernel_le_quad
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_archKernel_le_quad
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis
open scoped FourierTransform

/-- **`k(τ) ≤ -0.62 + 0.0182 τ²` for all `τ`** (8 tangent terms at `s₀ = 7`, telescoped tail, `k(0) ≤ -5.3175`). -/
@[blueprint "thm:rh-ghostdigamma-archkernel-le-quad"]
lemma archKernel_le_quad (τ : ℝ) : archKernel τ ≤ -0.62 + 0.0182 * τ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_archKernel_le_quad.solution

end

end RH.GhostDigamma
