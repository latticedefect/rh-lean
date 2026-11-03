import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_infinite_setOf_isClosed_singleton

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory AlgebraicGeometry Polynomial

theorem AlgebraicCurve.infinite_setOf_isClosed_singleton
    {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] :
    {x : C | IsClosed ({x} : Set C)}.Infinite := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_infinite_setOf_isClosed_singleton.solution
