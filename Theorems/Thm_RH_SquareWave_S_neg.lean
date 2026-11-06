-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.S_neg
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_S_neg
import Definitions.Def_RH_Widen_SquareWave
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.SquareWave

section
open Complex Filter Topology

/-- The partial sum `S N` is odd: `S N (-φ) = - S N φ`. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — S odd -/
@[blueprint "thm:rh-squarewave-s-neg"]
lemma S_neg (N : ℕ) (φ : ℝ) : S N (-φ) = - S N φ := by p2m_exact_reverting @P2MW.S_RH_SquareWave_S_neg.solution

end

end RH.SquareWave
