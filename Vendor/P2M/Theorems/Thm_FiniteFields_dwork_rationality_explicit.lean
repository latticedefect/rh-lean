import Mathlib
import Vendor.P2M.Definitions.Def_FiniteFields_Dwork_Devissage
import P2M.Util
import Vendor.P2M.Sol.S_FiniteFields_dwork_rationality_explicit

open FiniteFields
open CategoryTheory AlgebraicGeometry PowerSeries
variable (k : Type) [Field k] [Finite k]
variable (p : ℕ) [Fact p.Prime] [CharP k p]
variable {X : Scheme} (π : X ⟶ Spec (.of k))

theorem FiniteFields.dwork_rationality_explicit (hπ : Schemes.FiniteType π) (hsep : IsSeparated π) :
    ∃ P Q : Polynomial ℚ,
      Q.eval 0 = 1 ∧ IsCoprime P Q ∧
      IsZetaSeries (fun n ↦ pointCount_of_finiteType k p X π hπ n)
        (Dwork.separatedFiniteTypeZetaSeries k p π hπ) ∧
      (Q : PowerSeries ℚ) * Dwork.separatedFiniteTypeZetaSeries k p π hπ = (P : PowerSeries ℚ) := by p2m_exact_reverting @_root_.P2MW.S_FiniteFields_dwork_rationality_explicit.solution
