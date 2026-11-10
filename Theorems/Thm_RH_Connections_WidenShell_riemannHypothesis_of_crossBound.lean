-- GENERATED statement from intake/raw/plans_2026-11-09/shell_door/ShellDoor.lean@a475a979 (whole file; commit a475a979, the shell door: RH from the step below 10^10 and the cross-term inequality from 10^10) :: RH.Connections.WidenShell.riemannHypothesis_of_crossBound
-- (intake copy intake/raw/plans_2026-11-09/shell_door/ShellDoor.lean; laid out at the pin as module Plans.Nov09.ShellDoor = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit57 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_riemannHypothesis_of_crossBound
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.WidenShell

section
open RH.Thesis

/-- RH from the shell route: if the widening step holds at every natural number `n` with `3 ≤ n < 10 ^ 10` (given `PFLevel n`, `0 ≤ weilForm n g` for every window `g` of level `n + 1` with zero pole moment), and `CrossBound n` holds at every `n ≥ 10 ^ 10` with `PFLevel n`, then Mathlib's `RiemannHypothesis` holds. Proof path: the shell route, a door of its own — riemannHypothesis_of_widen_core (the widening step at every `n ≥ 2` implies RH) applied to widen_core_of_ge_three and, from `10 ^ 10` on, to widen_core_of_crossBound; its two hypotheses are what the route leaves. -/
@[blueprint "thm:rh-connections-widenshell-riemannhypothesis-of-crossbound"]
theorem riemannHypothesis_of_crossBound
    (hlow : ∀ n : ℕ, 3 ≤ n → n < 10 ^ 10 → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
    (hC : ∀ n : ℕ, 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → CrossBound n) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_riemannHypothesis_of_crossBound.solution

end

end RH.Connections.WidenShell
