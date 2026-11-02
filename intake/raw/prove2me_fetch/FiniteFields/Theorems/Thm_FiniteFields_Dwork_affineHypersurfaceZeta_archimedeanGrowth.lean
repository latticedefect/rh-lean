import Mathlib
import Definitions.Def_FiniteFields_Dwork_Foundations

open FiniteFields.Dwork
open CategoryTheory AlgebraicGeometry PowerSeries
variable (k : Type) [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable {d : ℕ}

theorem FiniteFields.Dwork.affineHypersurfaceZeta_archimedeanGrowth (f : MvPolynomial (Fin d) k) (m : ℕ) :
    0 ≤ PowerSeries.coeff m (affineHypersurfaceZetaSeries k p f) ∧
      PowerSeries.coeff m (affineHypersurfaceZetaSeries k p f)
        ≤ ((Nat.card k ^ d : ℕ) : ℚ) ^ m := by sorry
