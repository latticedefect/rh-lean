import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_projectiveSpace
import Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction
import P2M.Util
import Vendor.P2M.Sol.S_WeilConjectures_hasse_elliptic_curve

open AlgebraicGeometry CategoryTheory Polynomial

namespace WeilConjectures

theorem hasse_elliptic_curve (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic] :
    ∃ α β : ℂ, β = (starRingEnd ℂ) α ∧ ‖α‖ = Real.sqrt (Nat.card k) ∧ ‖β‖ = Real.sqrt (Nat.card k) ∧
      ∀ (m : ℕ) [NeZero m],
        (Nat.card (E.baseChange (FiniteField.Extension k p m)).toAffine.Point : ℂ) =
          1 - α ^ m - β ^ m + (Nat.card k : ℂ) ^ m := by p2m_exact_reverting @_root_.P2MW.S_WeilConjectures_hasse_elliptic_curve.solution

end WeilConjectures

