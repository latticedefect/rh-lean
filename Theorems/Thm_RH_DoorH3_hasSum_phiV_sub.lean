-- GENERATED statement from intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean@18a87634 (whole file; commit 18a87634, plans 2026-11-12/door h3 level two: LevelTwoForm) :: RH.DoorH3.hasSum_phiV_sub
-- (intake copy intake/raw/plans_2026-11-12/door_h3_level_two/LevelTwoForm.lean; laid out at the pin as module Plans.Nov12.LevelTwoForm = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorH3_hasSum_phiV_sub
import Definitions.Def_U63_ConnesQuadProp41
import Definitions.Def_U63_Fourier
import Definitions.Def_RH_DoorsMisc_ConnesVSFull
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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

/-- `Φ(0) − Φ(y) = Σ_k 4L ‖f̂_k‖² (1 − cos(πky/L))` on `[0, L]`. -/
@[blueprint "thm:rh-doorh3-hassum-phiv-sub"]
lemma hasSum_phiV_sub {L y : ℝ} (hL : 0 < L) (hy0 : 0 ≤ y) (hyL : y ≤ L) {N : ℕ} (v : Idx N → ℝ) :
    HasSum (fun k : ℤ => 4 * L * coef L v k * (1 - Real.cos (Real.pi * k * y / L)))
      (phiV L v 0 - phiV L v y) := by p2m_exact_reverting @P2MW.S_RH_DoorH3_hasSum_phiV_sub.solution

end

end RH.DoorH3
