-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.levy_ge
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_levy_ge
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_U63_Fourier
import Definitions.Def_U63_LevelTwoForm
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory RH.ConnesVS RH.ConnesVSQuad Matrix
open scoped ArithmeticFunction

/-- **The Lévy energy is at least the diagonal one.** For `ω_k ≤ W_k` (bounded),
`Σ_k 4L ‖f̂_k‖² ω_k ≤ ∫₀ᴸ w(y)(Φ(0) − Φ(y)) dy`. -/
@[blueprint "thm:rh-doorh3-levy-ge"]
theorem levy_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) (ω : ℤ → ℝ) {B : ℝ} (hB : ∀ k, |ω k| ≤ B)
    (hω : ∀ k, ω k ≤ levyCos L k) :
    ∑' k, 4 * L * coef L v k * ω k ≤ ∫ y in (0:ℝ)..L, levyW y * (phiV L v 0 - phiV L v y) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_levy_ge.solution

end

end RH.DoorH3
