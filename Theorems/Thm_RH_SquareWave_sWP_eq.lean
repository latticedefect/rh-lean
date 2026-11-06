-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.sWP_eq
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_sWP_eq
import Definitions.Def_RH_Widen_SquareWave
import Mathlib.Algebra.Group.Defs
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

/-- The square-wave partial sum satisfies `squareWavePartialSum N θ = (4/π) * S N (π/2 - θ)`. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — partial sums rewritten via S -/
@[blueprint "thm:rh-squarewave-swp-eq"]
lemma sWP_eq (N : ℕ) (θ : ℝ) :
    squareWavePartialSum N θ = (4 / Real.pi) * S N (Real.pi / 2 - θ) := by p2m_exact_reverting @P2MW.S_RH_SquareWave_sWP_eq.solution

end

end RH.SquareWave
