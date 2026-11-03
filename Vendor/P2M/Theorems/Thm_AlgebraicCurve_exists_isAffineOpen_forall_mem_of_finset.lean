import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) : ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset.solution
