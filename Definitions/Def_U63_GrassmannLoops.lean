-- GENERATED definitions from intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-15/wilson cycles: GrassmannLoops) :: RH.Sections.primeDiag, RH.Sections.loopKernel
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/GrassmannLoops.lean; laid out at the pin as module Plans.Nov15.GrassmannLoops = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U63_SectionsLevel
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- The diagonal matrix of a finite set `S` of primes at `s`: one entry `p^{−s}` per prime. -/
def primeDiag (S : Finset ℕ) (s : ℂ) : Matrix S S ℂ := diagonal fun p : S => ((p : ℕ) : ℂ) ^ (-s)

end

end RH.Sections

namespace RH.Sections

noncomputable section
open Matrix Finset Polynomial

/-- The loop kernel of level `x`: the sum over the loops `(p, k)`, `p ≤ x` prime and `k ≥ 1` turns, of
`log p · p^{−k/2} cos(k τ log p)`. -/
def loopKernel (x τ : ℝ) : ℝ :=
  ∑' k : ℕ, ∑ p ∈ primesLe x,
    Real.log p * ((1 / Real.sqrt p) ^ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * (τ * Real.log p)))

end

end RH.Sections
