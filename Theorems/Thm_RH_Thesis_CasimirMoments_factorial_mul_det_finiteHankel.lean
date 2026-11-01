-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean@01dd1d1 (whole file, lines 1-254: the closing #print axioms lines left out; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/CasimirMoments.lean @ new-physics d2df593fa; namespaces renamed) :: RHClose.CasimirMoments.factorial_mul_det_finiteHankel
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/CasimirMoments.lean; laid out at the pin as module Plans.Nov01.CasimirMoments = config preamble + lines 1-254 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CasimirMoments_factorial_mul_det_finiteHankel
import Definitions.Def_RH_Thesis_CasimirMoments
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Fin

namespace RH.Thesis.CasimirMoments

noncomputable section
open RH.Thesis RH.Thesis.Xi

/-- **Andréief for the truncated Casimir moments.** `h!` times the Hankel determinant is a sum over
`h`-tuples of zeros of the weights times a squared Vandermonde of the atoms. -/
@[blueprint "thm:thesis-casimirmoments-factorial-mul-det-finitehankel"]
theorem factorial_mul_det_finiteHankel (C₀ : ℝ) (S : Finset XiZeros) (h : ℕ) :
    (h.factorial : ℂ) * (hankel (finiteMoment C₀ S) h).det =
      ∑ x : Fin h → S, (∏ i, ((1 / 2 : ℂ) * (xiDivisor (x i).1.val : ℂ) * atom C₀ (x i).1)) *
        (∏ i : Fin h, ∏ j ∈ Finset.Ioi i, (atom C₀ (x j).1 - atom C₀ (x i).1)) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_CasimirMoments_factorial_mul_det_finiteHankel.solution

end

end RH.Thesis.CasimirMoments
