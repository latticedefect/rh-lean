-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.cos_odd_eq
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_cos_odd_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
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

/-- `cos((2k+1)θ) = (-1)^k sin((2k+1)(π/2 - θ))`. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — cos((2k+1)th) = (-1)^k sin((2k+1)(pi/2-th)) -/
@[blueprint "thm:rh-squarewave-cos-odd-eq"]
lemma cos_odd_eq (k : ℕ) (θ : ℝ) :
    Real.cos ((2 * (k : ℝ) + 1) * θ)
      = (-1 : ℝ) ^ k * Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 - θ)) := by p2m_exact_reverting @P2MW.S_RH_SquareWave_cos_odd_eq.solution

end

end RH.SquareWave
