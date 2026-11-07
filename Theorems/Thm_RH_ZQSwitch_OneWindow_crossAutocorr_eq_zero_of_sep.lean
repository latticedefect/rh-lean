-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean@90fc8f95 (whole file; commit 90fc8f95, widening by one window as one Schur-complement test; photon-free positivity, widen_core and RH by photon energy; widen_core from a lower bound on the pole hyperplane) :: RH.ZQSwitch.OneWindow.crossAutocorr_eq_zero_of_sep
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/OneWindow.lean; laid out at the pin as module Plans.Nov07.OneWindow = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit46 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_OneWindow_crossAutocorr_eq_zero_of_sep
import Definitions.Def_RH_ConnectWeil
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.ZQSwitch.OneWindow

section
open Matrix MeasureTheory
variable {ι : Type*} [Fintype ι]

/-- If `g` vanishes outside `|w| ≤ a`, `h` outside `|w| ≤ b`, and `a + b < t`, then `crossAutocorr g h t = 0`. Proof path: riemannHypothesis_of_widen_core (through widen_core) — for level-3 windows, the windows of the n = 2 rung, the prime-2 term only sees the collars |w| ≥ log 2 - log 3 / 2. -/
@[blueprint "thm:rh-zqswitch-onewindow-crossautocorr-eq-zero-of-sep"]
theorem crossAutocorr_eq_zero_of_sep {g h : ℝ → ℝ} {a b t : ℝ} (hg : ∀ w, a < |w| → g w = 0)
    (hh : ∀ w, b < |w| → h w = 0) (hab : a + b < t) : RH.ConnectWeil.crossAutocorr g h t = 0 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_OneWindow_crossAutocorr_eq_zero_of_sep.solution

end

end RH.ZQSwitch.OneWindow
