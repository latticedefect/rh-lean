-- GENERATED statement from intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean@88041e87 (whole file; commit 88041e87, plans 2026-11-15/level joins: LevelJoins) :: RH.Connections.Wire.crossBound_of_loop_completion
-- (intake copy intake/raw/plans_2026-11-15/level_joins/LevelJoins.lean; laid out at the pin as module Plans.Nov15.LevelJoins = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_Wire_crossBound_of_loop_completion
import Definitions.Def_U63_GrassmannLoops
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Connections.Wire

section
open RH.Thesis RH.Connections.WidenShell

/-- For `n ≥ 2`: far frequencies `s j > log (n + 1)` with weights `d j` and a multiple `c` of the photon kernel that
make `archKernel τ − 2 · loopKernel (n + 1) τ + Σ_j d_j cos(τ s_j) + c · photonK (log (n + 1)) τ` nonnegative for
every `τ > 0` give `CrossBound n`.
Proof path: a completion of the loop sum at level `n + 1` implies the shell route's inequality at step `n`. -/
@[blueprint "thm:rh-connections-wire-crossbound-of-loop-completion"]
theorem crossBound_of_loop_completion {n : ℕ} (hn : 2 ≤ n) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log ((n : ℝ) + 1) < s j) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ RH.Thesis.archKernel τ - 2 * RH.Sections.loopKernel ((n : ℝ) + 1) τ
      + ∑ j, d j * Real.cos (τ * s j) + c * RH.Hammer.WeilCohnElkies.photonK (Real.log ((n : ℝ) + 1)) τ) :
    CrossBound n := by p2m_exact_reverting @P2MW.S_RH_Connections_Wire_crossBound_of_loop_completion.solution

end

end RH.Connections.Wire
