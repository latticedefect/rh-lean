-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.trace_pow_succ
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_trace_pow_succ
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of the power `M ^ (n+1)` is the sum over the closed walks `g` of length `n + 1` of the products of the
entries `M (g i) (g (i+1))`. -/
@[blueprint "thm:rh-iharakm-trace-pow-succ"]
theorem trace_pow_succ (M : Matrix ι ι R) (n : ℕ) :
    trace (M ^ (n + 1)) = ∑ g : Fin (n + 1) → ι, ∏ i : Fin (n + 1), M (g i) (g (i + 1)) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_trace_pow_succ.solution

end

end RH.IharaKM
