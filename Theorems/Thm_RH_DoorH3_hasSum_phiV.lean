-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: Fourier) :: RH.DoorH3.hasSum_phiV
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/Fourier.lean; laid out at the pin as module Plans.Nov12.Fourier = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_hasSum_phiV
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_U63_Fourier
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorH3

noncomputable section
open MeasureTheory Complex RH.ConnesVS RH.ConnesVSQuad
open scoped ComplexConjugate

/-- **`Φ` as a cosine series.** For `L > 0`, real `v` and `0 ≤ y ≤ L`:
`phiV L v y = Σ_k 4L ‖f̂_k‖² cos(πky/L)`, `f = Σ_j v_j U_j`, `f̂_k` its Fourier coefficients on `(0, 2L]`. On the path: every
part of the Weil pairing is a linear functional of `Φ`, so the door's form is diagonal in `k` with weights `‖f̂_k‖² ≥ 0`. -/
@[blueprint "thm:rh-doorh3-hassum-phiv"]
theorem hasSum_phiV {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => 4 * L * coef L v k * Real.cos (Real.pi * k * y / L)) (phiV L v y) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_hasSum_phiV.solution

end

end RH.DoorH3
