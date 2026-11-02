-- GENERATED statement from intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean@7bd1141c (whole file; commit 7bd1141c, ghost chase closed) :: RH.GhostDigamma.archKernel_zero_le
-- (intake copy intake/raw/plans_2026-11-02/ghost_digamma/GhostDigamma.lean; laid out at the pin as module Plans.Nov02.GhostDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GhostDigamma_archKernel_zero_le
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.GhostDigamma

section
open MeasureTheory Real
open RH.Thesis
open scoped FourierTransform

/-- **`k(0) ≤ -5.3175`** (true value `-5.3722`): `k(0) = Σ t0 - log π - γ` with the (nonpositive) series
cut at 31 terms, `γ > H₃₁ - log 32` (Mathlib), `log π > 1.13`, `log 2 < 0.6931471808`. -/
@[blueprint "thm:rh-ghostdigamma-archkernel-zero-le"]
lemma archKernel_zero_le : archKernel 0 ≤ -5.3175 := by p2m_exact_reverting @P2MW.S_RH_GhostDigamma_archKernel_zero_le.solution

end

end RH.GhostDigamma
