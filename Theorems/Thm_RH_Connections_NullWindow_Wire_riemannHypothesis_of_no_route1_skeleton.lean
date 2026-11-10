-- GENERATED statement from intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean@9e6d9f73 (whole file; commit 9e6d9f73, the doors of the null-window, rung, photon and band results) :: RH.Connections.NullWindow.Wire.riemannHypothesis_of_no_route1_skeleton
-- (intake copy intake/raw/plans_2026-11-10/route_doors/RouteDoors.lean; laid out at the pin as module Plans.Nov10.RouteDoors = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit60 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_route1_skeleton
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.NullWindow.Wire

section
open RH.Thesis RH.Connections.NullWindow

/-- Mathlib's `RiemannHypothesis` follows if no `n ≥ 2` has a critical level `y*` in `[n, n + 1]` (`PosAt n y` for `n ≤ y < y*`, `¬ PosAt n y` for `y > y*`) at which every level `y` with `PosAt n y` makes each pole-free window `g*` of level `y` with `weilForm n g* = 0` satisfy `weilB n g* h = 0` for every pole-free window `h` of level `y`. Proof path: the null-window route — route1_skeleton, the critical level with the orthogonality of null windows, from a failure of RH. -/
@[blueprint "thm:rh-connections-nullwindow-wire-riemannhypothesis-of-no-route1-skeleton"]
theorem riemannHypothesis_of_no_route1_skeleton
    (h : ¬ ∃ n : ℕ, 2 ≤ n ∧ ∃ ystar : ℝ, (n : ℝ) ≤ ystar ∧ ystar ≤ (n : ℝ) + 1 ∧
      (∀ y : ℝ, (n : ℝ) ≤ y → y < ystar → PosAt n y) ∧ (∀ y : ℝ, ystar < y → ¬ PosAt n y) ∧
      ∀ y : ℝ, PosAt n y → ∀ gs : ℝ → ℝ, IsWindow y gs → poleMoment gs = 0 → weilForm (n : ℝ) gs = 0 →
        ∀ h : ℝ → ℝ, IsWindow y h → poleMoment h = 0 → weilB (n : ℝ) gs h = 0) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_route1_skeleton.solution

end

end RH.Connections.NullWindow.Wire
