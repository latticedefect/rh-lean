-- MOVED from intake/raw/plans_2026-11-07/weil_positivity/WeilStatement.lean@b75b7a677 (whole file, raw).
import Mathlib
open CategoryTheory AlgebraicGeometry
universe u
/-- The LeanEval `weil_conjectures` statement (verbatim body), as a Prop at rh-lean's pin. -/
def WeilConjecturesStatement : Prop :=
  ∀ (F : Type) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom],
    ∃ A : ℕ → Multiset ℂ, A 0 = {1} ∧
      (∀ i ≤ 2 * d, A (2 * d - i) = (A i).map (Nat.card F ^ d / · : ℂ → ℂ) ∧
        (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
        ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
        ∑ i ∈ Finset.Iic (2 * d), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum
