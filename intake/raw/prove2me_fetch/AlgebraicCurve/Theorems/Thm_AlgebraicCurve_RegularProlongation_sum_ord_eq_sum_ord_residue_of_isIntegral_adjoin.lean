import Mathlib
import Definitions.Def_AlgebraicCurve_RegularProlongation
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_Repartitions

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.RegularProlongation.sum_ord_eq_sum_ord_residue_of_isIntegral_adjoin
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    [IsCurveOver (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x))
    (hfin : 0 < Module.finrank
      (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (hdeg : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (hchart : ∀ h : Fbar, IsIntegral (Algebra.adjoin (IsLocalRing.ResidueField A) {R.residue x}) h →
        ∃ f : R.integers, IsIntegral (Algebra.adjoin L {(x : F)}) (f : F) ∧ R.residue f = h)
    (f : R.integers) (hfi : IsIntegral (Algebra.adjoin L {(x : F)}) (f : F))
    (hf : R.residue f ≠ 0)
    (D : Divisor L F) (hD : ∀ P, D P = P.ord (f : F))
    (Dbar : Divisor (IsLocalRing.ResidueField A) Fbar)
    (hDbar : ∀ Q, Dbar Q = Q.ord (R.residue f))
    (TP : Finset (Place L F))
    (hTP : ∀ P, P ∈ TP ↔ (D P ≠ 0 ∧
      ∃ a : A, (x : F) - algebraMap L F a ∈ P.toValuationSubring.nonunits))
    (TQ : Finset (Place (IsLocalRing.ResidueField A) Fbar))
    (hTQ : ∀ Q, Q ∈ TQ ↔ (Dbar Q ≠ 0 ∧ R.residue x ∈ Q.toValuationSubring)) :
    ∑ P ∈ TP, D P = ∑ Q ∈ TQ, Dbar Q := by sorry
