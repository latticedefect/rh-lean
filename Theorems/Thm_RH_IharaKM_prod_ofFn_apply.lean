-- GENERATED statement from intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean@75a7bd91 (whole file; commit 75a7bd91, plans 2026-11-15/wilson cycles: WilsonCycles) :: RH.IharaKM.prod_ofFn_apply
-- (intake copy intake/raw/plans_2026-11-15/wilson_cycles/WilsonCycles.lean; laid out at the pin as module Plans.Nov15.WilsonCycles = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_IharaKM_prod_ofFn_apply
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

namespace RH.IharaKM

noncomputable section
open Matrix Finset Polynomial
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An entry of an ordered product `A 0 * A 1 * ⋯ * A n` of matrices is the sum, over the chains `c` of indices from the
row index to the column index, of the products of the entries `A i (c i) (c (i+1))`. It gives `trace_prod_ofFn`. -/
@[blueprint "thm:rh-iharakm-prod-offn-apply"]
theorem prod_ofFn_apply (n : ℕ) (A : Fin (n + 1) → Matrix ι ι R) (a b : ι) :
    (List.ofFn A).prod a b =
      ∑ c : Fin (n + 2) → ι, if c 0 = a ∧ c (Fin.last (n + 1)) = b then
        ∏ i : Fin (n + 1), A i (c i.castSucc) (c i.succ) else 0 := by p2m_exact_reverting @P2MW.S_RH_IharaKM_prod_ofFn_apply.solution

end

end RH.IharaKM
