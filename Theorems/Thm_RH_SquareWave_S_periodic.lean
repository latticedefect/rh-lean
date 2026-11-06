-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.S_periodic
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_S_periodic
import Definitions.Def_RH_Widen_SquareWave
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.SquareWave

section
open Complex Filter Topology

/-- `S N` is `2π`-periodic: `S N (φ - m * 2π) = S N φ` for integer `m`. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — S 2pi-periodic -/
@[blueprint "thm:rh-squarewave-s-periodic"]
lemma S_periodic (N : ℕ) (φ : ℝ) (m : ℤ) : S N (φ - m * (2 * Real.pi)) = S N φ := by p2m_exact_reverting @P2MW.S_RH_SquareWave_S_periodic.solution

end

end RH.SquareWave
