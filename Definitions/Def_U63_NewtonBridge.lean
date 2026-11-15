-- GENERATED definitions from intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean@8959c17e (whole file; commit 8959c17e, plans 2026-11-15/wilson cycles: NewtonBridge) :: RH.WalkCounts.esym, RH.WalkCounts.newtonStep, RH.WalkCounts.elemList, RH.WalkCounts.traces, RH.WalkCounts.esymList, RH.WalkCounts.walkCounts167
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/NewtonBridge.lean; laid out at the pin as module Plans.Nov15.NewtonBridge = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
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

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `k`-th elementary symmetric function of the eigenvalues of `M`, defined without eigenvalues as `(−1)^k` times
the coefficient of `X^k` in `det(1 − X M)`. The quantities the Faddeev–LeVerrier recursion computes. -/
def esym (M : Matrix ι ι R) (k : ℕ) : R := (-1) ^ k * M.charpolyRev.coeff k

end

end RH.WalkCounts

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial

/-- One step of the recursion, verbatim from the thesis's `Framework.Brandt.newtonStep`: from the power sums
`p = [p₁, …, pₙ]` and `acc = [e₀, …, e_{k−1}]`, append `e_k = (1/k) Σ_{i < k} (−1)^i e_{k−1−i} p_{i+1}`. -/
def newtonStep (p : List ℚ) (acc : List ℚ) (kIdx : ℕ) : List ℚ :=
  let k := kIdx + 1
  let terms := (List.range k).map (fun i => (-1 : ℚ) ^ i * acc.getD (k - 1 - i) 0 * p.getD i 0)
  acc ++ [terms.sum / (k : ℚ)]

end

end RH.WalkCounts

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial

/-- The recursion end to end, verbatim from the thesis's `Framework.Brandt.elemList`: from `[p₁, …, pₙ]` to
`[e₀, …, eₙ]`. -/
def elemList (p : List ℚ) : List ℚ :=
  (List.range p.length).foldl (newtonStep p) [1]

end

end RH.WalkCounts

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- The walk counts of a matrix: the traces of its first `n` powers. -/
def traces (M : Matrix (Fin n) (Fin n) ℚ) : List ℚ := (List.range n).map fun i => trace (M ^ (i + 1))

end

end RH.WalkCounts

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- The list `[e_0, …, e_m]` of the matrix. -/
def esymList (M : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) : List ℚ := (List.range (m + 1)).map fun k => esym M k

end

end RH.WalkCounts

namespace RH.WalkCounts

noncomputable section
open Matrix Finset Polynomial
variable {n : ℕ}

/-- The thesis's walk counts `p_k = Tr(B₂(167)^k)`, `k = 1, …, 15` (`Framework.Brandt.walkCounts167`). -/
def walkCounts167 : List ℚ :=
  [4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994]

end

end RH.WalkCounts
