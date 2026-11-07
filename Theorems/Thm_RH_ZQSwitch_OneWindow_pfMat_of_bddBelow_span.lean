-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.pfMat_of_bddBelow_span
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_pfMat_of_bddBelow_span
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- On a span of windows with nonzero pole vector, a lower bound for `weilForm x` on the combinations with `M₀ = 1` gives `PFMat x`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — the span step of the lower-bound criterion for widen_core. -/
@[blueprint "thm:rh-zqswitch-onewindow-pfmat-of-bddbelow-span"]
theorem pfMat_of_bddBelow_span {κ : Type*} [Fintype κ] {y : ℝ} {φ : κ → ℝ → ℝ}
    (hφ : ∀ i, RH.Thesis.IsWindow y (φ i)) (x : ℝ) (hc : RH.ConnectWeil.poleVec φ ≠ 0)
    (m : ℝ) (hm : ∀ v, RH.Thesis.poleMoment (RH.ConnectWeil.combo φ v) = 1 →
      m ≤ RH.Thesis.weilForm x (RH.ConnectWeil.combo φ v)) :
    RH.ConnectWeil.PFMat x φ := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_pfMat_of_bddBelow_span.solution

end

end RH.ZQSwitch.OneWindow
