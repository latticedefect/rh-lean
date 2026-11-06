-- GENERATED definitions from intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean@a0af13f0 (whole file; commit a0af13f0, square-wave window facts) :: SonnetGrind.SquareWave.S, SonnetGrind.SquareWave.squareWavePartialSum
-- (intake copy intake/raw/plans_2026-10-31/sonnet_grind/SquareWave.lean; laid out at the pin as module Plans.Oct31.SquareWave = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Defs.Filter

namespace RH.SquareWave

section
open Complex Filter Topology

/-- The scalar partial sum, normalised so that the limit is `π/4 · sgn (sin φ)`. -/
noncomputable def S (N : ℕ) (φ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, Real.sin ((2 * (k : ℝ) + 1) * φ) / (2 * (k : ℝ) + 1)

end

end RH.SquareWave

namespace RH.SquareWave

section
open Complex Filter Topology

/-- verbatim from LeibnizChebyshev.lean -/
noncomputable def squareWavePartialSum (N : ℕ) (θ : ℝ) : ℝ :=
  (4 / Real.pi) * ∑ k ∈ Finset.range N, ((-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) *
    Real.cos ((2 * (k : ℝ) + 1) * θ)

end

end RH.SquareWave
