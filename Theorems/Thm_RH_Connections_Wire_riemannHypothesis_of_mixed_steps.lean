-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.Connections.Wire.riemannHypothesis_of_mixed_steps
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_riemannHypothesis_of_mixed_steps
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_U63_LevinsonStep
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Connections.Wire

section
open RH.Thesis RH.Thesis.Transfer RH.Connections.WidenShell RH.LevinsonStep

/-- Suppose that for every `n ≥ 3` with `PFLevel n`, one of the following holds: `CrossBound n` with nonnegativity
on the shell windows at `n`; stationary positivity at length `log (n + 1)`; a completion of the loop sum at level
`n + 1` by far frequencies and the photon kernel; a certificate `WeilMagicP (n + 1)`. Then the Riemann hypothesis holds.
Proof path: the live path with each step taken in whichever coordinate has it: shell, Levinson, loops or certificate. -/
@[blueprint "thm:rh-connections-wire-riemannhypothesis-of-mixed-steps"]
theorem riemannHypothesis_of_mixed_steps
    (H : ∀ n : ℕ, 3 ≤ n → PFLevel (n : ℝ) →
      (CrossBound n ∧ ∀ e : ℝ → ℝ, ShellWindow n e → 0 ≤ weilForm (n : ℝ) e) ∨
      StatPos (Real.log ((n : ℝ) + 1)) ∨
      (∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log ((n : ℝ) + 1) < s j) ∧
        ∀ τ : ℝ, 0 < τ → 0 ≤ RH.Thesis.archKernel τ - 2 * RH.Sections.loopKernel ((n : ℝ) + 1) τ
          + ∑ j, d j * Real.cos (τ * s j) + c * RH.Hammer.WeilCohnElkies.photonK (Real.log ((n : ℝ) + 1)) τ) ∨
      Nonempty (RH.Hammer.WeilCohnElkies.WeilMagicP ((n : ℝ) + 1))) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_riemannHypothesis_of_mixed_steps.solution

end

end RH.Connections.Wire
