import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_projectiveSpace
import Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction
import P2M.Util
import Vendor.P2M.Sol.S_WeilConjectures_rationality

open AlgebraicGeometry CategoryTheory Polynomial

namespace WeilConjectures

theorem rationality (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (n : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f) :
    ∃ P Q : ℚ[X], Q ≠ 0 ∧ zetaFunction p f * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by p2m_exact_reverting @_root_.P2MW.S_WeilConjectures_rationality.solution

end WeilConjectures

