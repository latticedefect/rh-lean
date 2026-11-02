import Mathlib
import Definitions.Def_AlgebraicCurve_RegularProlongation
import Definitions.Def_AlgebraicCurve_AdelicIndex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u v

theorem AlgebraicCurve.RegularProlongation.exists_finset_forall_valuation_eq_one_forall_lSpace_le_span_and_linearIndependent_residue
    {L : Type u} [Field L] [IsAlgClosed L]
    {F : Type v} [Field F] [Algebra L F]
    (f : F)
    [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin L ({f} : Set F)) F]
    (D : AlgebraicCurve.Divisor L F) (hD : ∀ v : AlgebraicCurve.Place L F, D v = max 0 (-v.ord f))
    {d' : ℕ} (y : Fin d' → F) (e : Fin d' → ℕ)
    (hcard : d' = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F)
    (hspan : ∀ M : ℕ, (AlgebraicCurve.LSpace (M • D) : Submodule L F)
      ≤ Submodule.span L {z | ∃ σ j, j + e σ ≤ M ∧ z = f ^ j * y σ})
    (hli : LinearIndependent L (fun p : Fin d' × ℕ => f ^ p.2 * y p.1))
    (hyL : ∀ σ, y σ ∈ AlgebraicCurve.LSpace ((e σ) • D)) :
    ∃ S : Finset L, (∀ s ∈ S, s ≠ 0) ∧
      ∀ A : ValuationSubring L, (∀ s ∈ S, A.valuation s = 1) →
        ∀ (Fb : Type v) [Field Fb] [Algebra (IsLocalRing.ResidueField A) Fb]
          (R : AlgebraicCurve.RegularProlongation A F Fb) (hfR : f ∈ R.integers),
          Transcendental (IsLocalRing.ResidueField A) (R.residue ⟨f, hfR⟩) →
          Module.finrank
              (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue ⟨f, hfR⟩} : Set Fb)) Fb
            = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F →
          ∃ hyO : ∀ σ, y σ ∈ R.integers,
            ∀ Db : AlgebraicCurve.Divisor (IsLocalRing.ResidueField A) Fb,
              (∀ w : AlgebraicCurve.Place (IsLocalRing.ResidueField A) Fb,
                Db w = max 0 (-w.ord (R.residue ⟨f, hfR⟩))) →
              (∀ M : ℕ, (AlgebraicCurve.LSpace (M • Db) : Submodule (IsLocalRing.ResidueField A) Fb)
                ≤ Submodule.span (IsLocalRing.ResidueField A)
                    {z | ∃ σ j, j + e σ ≤ M ∧
                      z = R.residue ⟨f, hfR⟩ ^ j * R.residue ⟨y σ, hyO σ⟩}) ∧
              LinearIndependent (IsLocalRing.ResidueField A)
                (fun p : Fin d' × ℕ => R.residue ⟨f, hfR⟩ ^ p.2 * R.residue ⟨y p.1, hyO p.1⟩) ∧
              (∀ σ, R.residue ⟨y σ, hyO σ⟩ ∈ AlgebraicCurve.LSpace ((e σ) • Db)) := by sorry
