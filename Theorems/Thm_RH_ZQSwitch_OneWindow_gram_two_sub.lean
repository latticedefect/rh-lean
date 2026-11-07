-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.gram_two_sub
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_gram_two_sub
import Definitions.Def_RH_ZQSwitch_OneWindow
import Definitions.Def_RH_ConnectWeil
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- Passing from `weilForm (3/2)` (no prime) to `weilForm 2` adds exactly the prime-2 term: `gram 2 φ - gram (3/2) φ = -2 (log 2/√2) · prime2Mat φ`. Proof path: stability_iff_rh with RH.Hub.hub (StabilityHypothesis, positivity of weilForm x on every level-x window, is the thesis RH, which is Mathlib's RH) — the prime-2 term of the Weil Gram matrix at level 2, for the photon energy in the base case of the margin chain. -/
@[blueprint "thm:rh-zqswitch-onewindow-gram-two-sub"]
theorem gram_two_sub (φ : ι → ℝ → ℝ) :
    RH.ConnectWeil.gram 2 φ - RH.ConnectWeil.gram (3 / 2) φ =
      (-2 * (Real.log 2 / Real.sqrt 2)) • prime2Mat φ := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_gram_two_sub.solution

end

end RH.ZQSwitch.OneWindow
