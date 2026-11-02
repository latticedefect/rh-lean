import Mathlib
import Definitions.Def_AlgebraicCurve_RegularProlongation
import Definitions.Def_AlgebraicCurve_AdelicIndex

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

universe u v

theorem AlgebraicCurve.RegularProlongation.exists_finset_forall_valuation_eq_one_forall_eq_sum_aeval_residue_mul_residue_of_forall_ord_nonneg
    {L : Type u} [Field L] [IsAlgClosed L]
    {F : Type v} [Field F] [Algebra L F]
    (f : F)
    [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin L ({f} : Set F)) F]
    {ι : Type*} [Fintype ι] (y : ι → F)
    (hcard : Fintype.card ι = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F)
    (hyint : ∀ i, ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → y i ∈ V)
    (hyli : ∀ c : ι → Polynomial L,
      ∑ i, Polynomial.aeval f (c i) * y i = 0 → ∀ i, c i = 0)
    (hysp : ∀ h : F,
      (∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → h ∈ V) →
      ∃ c : ι → Polynomial L, h = ∑ i, Polynomial.aeval f (c i) * y i) :
    ∃ S : Finset L, (∀ s ∈ S, s ≠ 0) ∧
      ∀ A : ValuationSubring L, (∀ s ∈ S, A.valuation s = 1) →
        ∀ (Fb : Type v) [Field Fb] [Algebra (IsLocalRing.ResidueField A) Fb]
          (R : AlgebraicCurve.RegularProlongation A F Fb) (hfR : f ∈ R.integers),
          Transcendental (IsLocalRing.ResidueField A) (R.residue ⟨f, hfR⟩) →
          Module.finrank
              (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue ⟨f, hfR⟩} : Set Fb)) Fb
            = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F →
          ∃ hyO : ∀ i, y i ∈ R.integers,
            ∀ h : Fb,
              (∀ w : AlgebraicCurve.Place (IsLocalRing.ResidueField A) Fb,
                0 ≤ w.ord (R.residue ⟨f, hfR⟩) → 0 ≤ w.ord h) →
              ∃ q : ι → Polynomial (IsLocalRing.ResidueField A),
                h = ∑ i, Polynomial.aeval (R.residue ⟨f, hfR⟩) (q i) * R.residue ⟨y i, hyO i⟩ := by sorry
