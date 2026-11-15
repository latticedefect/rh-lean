-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.trace_prod_ofFn
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_trace_prod_ofFn
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Trace

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The trace of an ordered product `A 0 * ⋯ * A n` of matrices is the sum over the closed chains `c` of indices of the
products `∏ i, A i (c i) (c (i+1))`, the successor taken cyclically. Used twice in `trace_W_pow`: for the powers of the
edge matrix and for the trace of a Wilson loop. -/
@[blueprint "thm:rh-iharakm-trace-prod-offn"]
theorem trace_prod_ofFn (n : ℕ) (A : Fin (n + 1) → Matrix ι ι R) :
    trace (List.ofFn A).prod = ∑ c : Fin (n + 1) → ι, ∏ i : Fin (n + 1), A i (c i) (c (i + 1)) := by p2m_exact_reverting @P2MW.S_RH_IharaKM_trace_prod_ofFn.solution

end

end RH.IharaKM
