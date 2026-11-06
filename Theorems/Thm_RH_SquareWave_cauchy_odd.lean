-- GENERATED statement from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.cauchy_odd
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_SquareWave_cauchy_odd
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

namespace RH.SquareWave

section
open Complex Filter Topology

/-- If `sin φ ≠ 0`, the partial sums of `Σ e^{i(2k+1)φ}/(2k+1)` form a Cauchy sequence. Proof path: none (thesis scaffold LeibnizChebyshev.scaffold_squareWaveConverges; nothing in the DAG uses it) — Dirichlet-test Cauchy for sum e^{i(2k+1)phi}/(2k+1) -/
@[blueprint "thm:rh-squarewave-cauchy-odd"]
lemma cauchy_odd (φ : ℝ) (hs : Real.sin φ ≠ 0) :
    CauchySeq (fun M : ℕ => ∑ k ∈ Finset.range M,
      (1 / (2 * (k : ℝ) + 1)) • Complex.exp (((2 * (k : ℝ) + 1) * φ : ℝ) * I)) := by p2m_exact_reverting @P2MW.S_RH_SquareWave_cauchy_odd.solution

end

end RH.SquareWave
