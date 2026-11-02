import Mathlib
import Definitions.Def_WeilConjectures_projectiveSpace
import Definitions.Def_WeilConjectures_zetaFunction

open AlgebraicGeometry CategoryTheory Polynomial

namespace WeilConjectures

theorem rationality (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (n : ℕ) (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f) :
    ∃ P Q : ℚ[X], Q ≠ 0 ∧ zetaFunction p f * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by sorry

end WeilConjectures

