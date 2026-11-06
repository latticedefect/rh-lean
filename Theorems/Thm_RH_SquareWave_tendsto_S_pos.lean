-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.tendsto_S_pos
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_tendsto_S_pos
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.SquareWave

section
open Complex Filter Topology

/-- For `0 < φ < π`, the partial sums `Σ_{k<M} sin((2k+1)φ)/(2k+1)` tend to `π/4`. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — Abel limit value pi/4 for 0<phi<pi -/
@[blueprint "thm:rh-squarewave-tendsto-s-pos"]
lemma tendsto_S_pos (φ : ℝ) (h0 : 0 < φ) (hπ : φ < Real.pi) :
    Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M,
      Real.sin ((2 * (k : ℝ) + 1) * φ) / (2 * (k : ℝ) + 1)) atTop (𝓝 (Real.pi / 4)) := by p2m_exact_reverting @P2MW.S_RH_SquareWave_tendsto_S_pos.solution

end

end RH.SquareWave
