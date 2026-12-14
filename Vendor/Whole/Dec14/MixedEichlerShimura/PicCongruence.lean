import Vendor.FLT.Definitions.Def_ModularCurve_HeckeOperatorTotal
import Vendor.FLT.Definitions.Def_ModularCurve_QExpReductionModL
import Vendor.FLT.Definitions.Def_ModularCurve_CharLFrobeniusGeomLevel

/-!
# The Eichler–Shimura congruence on `J₀(N)` from the congruence on places

`T_ℓ` on `J₀(N)` is the FLT tree's correspondence through `X₀(Nℓ)` (`heckeOperatorAlong`, on divisors `heckeDivBar`). Its
reduction to `Pic⁰` of the curve mod `ℓ` is the FLT tree's `laurentReduction`, on divisors `mapDomain r` for a place
reduction `r`. `T_ℓ` on the curve mod `ℓ` is `Fr + Ver` (`heckeFibreGeomLevel`). On `Pic⁰` the congruence
`red ∘ T_ℓ = (Fr + Ver) ∘ red` follows from the same equation on one place at a time (`PlaceCongruence`).
-/

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

noncomputable section

namespace RH.MixedEichlerShimura

open ModularCurve AlgebraicCurve IsLocalRing

section PicCongruence

variable (N ℓ : ℕ) [NeZero N] [NeZero ℓ] [Fact ℓ.Prime]
variable (A : ValuationSubring (AlgebraicClosure ℚ)) [CharP (ResidueField A) ℓ]
variable (data : ModularPolynomialData ℓ) (hKr : KroneckerCongruence ℓ data)

/-- **Node: the Eichler–Shimura congruence on places.** For every place reduction `r` from `X₀(N)` over `ℚ̄` to the curve
`modularFunctionFieldC` over the residue field of `A`, and every place `P`, the reduction of `T_ℓ(P)` is
`Fr_*(r P) + Fr^*(r P)`. On the proof path it is the one statement per place from which the congruence on `J₀(N)`
follows (`heckeCongruence_pic0`); on the `j`-line its content is `roots_kroneckerFibre_residue`. -/
def PlaceCongruence (hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    (hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    [HasPrincipalDivisors (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (N * ℓ)))] : Prop :=
  ∀ r : Place (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull N)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) N),
    IsLaurentPlaceReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) r →
    ∀ P, Finsupp.mapDomain r (heckeDivBar hα hβ (Finsupp.single P 1)) =
      heckeFibreGeomLevel (ResidueField A) N data hKr (Finsupp.single (r P) 1)

/-- On divisors: if a place reduction `r` satisfies the congruence on each place, then
`r_* ∘ T_ℓ = (Fr_* + Fr^*) ∘ r_*` on every divisor. On the proof path it is the step from places to divisors. -/
theorem mapDomain_heckeDivBar_of_places (hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    (hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    [HasPrincipalDivisors (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (N * ℓ)))]
    (r : Place (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull N)) →
      Place (ResidueField A) (modularFunctionFieldC (ResidueField A) N))
    (hr : ∀ P, Finsupp.mapDomain r (heckeDivBar hα hβ (Finsupp.single P 1)) =
      heckeFibreGeomLevel (ResidueField A) N data hKr (Finsupp.single (r P) 1))
    (E : Divisor (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull N))) :
    laurentReductionDiv r (heckeDivBar hα hβ E) =
      heckeFibreGeomLevel (ResidueField A) N data hKr (laurentReductionDiv r E) := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single P n =>
    have h1 : Finsupp.single P n = n • Finsupp.single P (1 : ℤ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, map_zsmul, map_zsmul, laurentReductionDiv_apply, hr P, laurentReductionDiv_single, map_zsmul]

variable [IsAlgClosed (ResidueField A)] [IsCurveOver (ResidueField A) (modularFunctionFieldC (ResidueField A) N)]

/-- **The Eichler–Shimura congruence on `J₀(N)` from the congruence on places.** Given the FLT tree's inputs for `T_ℓ`
(integral degeneracy maps, principal divisors on `X₀(Nℓ)`, the fundamental identity, finiteness, the norm formula), a
reduction of `X₀(N)` to the curve mod `ℓ` (`LaurentReductionInputs`), and `PlaceCongruence`: for every `x ∈ J₀(N)`,
`red (T_ℓ x) = (Fr + Ver) (red x)`. On the proof path it is the Hecke clause of the reduction of `J₀(N)`
(`JZeroReduction`), reduced to one statement per place. -/
theorem heckeCongruence_pic0 (hα : HeckeAlphaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    (hβ : HeckeBetaBarIntegral (AlgebraicClosure ℚ) N ℓ)
    [HasPrincipalDivisors (AlgebraicClosure ℚ)
      (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull (N * ℓ)))]
    (hFI : FundamentalIdentityAlong (AlgebraicClosure ℚ) (heckeBetaBar (AlgebraicClosure ℚ) N ℓ) hβ)
    (hfin : FiniteAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ))
    (hN : NormFormulaAlong (AlgebraicClosure ℚ) (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ) hfin)
    (hIn : LaurentReductionInputs A (residue A) (modularFunctionFieldFull N)
      (modularFunctionFieldC (ResidueField A) N))
    (hP : PlaceCongruence N ℓ A data hKr hα hβ)
    (x : Pic0 (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull N))) :
    laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N)
        (heckeOperatorAlong (AlgebraicClosure ℚ) N ℓ x) =
      heckeFibreGeomLevelPic0OfIsCurveOver (ResidueField A) N data hKr
        (laurentReduction A (residue A) (modularFunctionFieldFull N) (modularFunctionFieldC (ResidueField A) N) x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [heckeOperatorAlong_eq hα hβ hFI hfin hN]
  rw [show heckePic0Bar hα hβ hFI hfin hN (Pic0.mk D) =
      Pic0.mk (Pic0.degZeroCorrespondence (heckeBetaBar (AlgebraicClosure ℚ) N ℓ)
        (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ) hβ hα hFI D) from
    Pic0.correspondence_mk _ _ hβ hα hFI hfin hN D]
  rw [laurentReduction_mk hIn, laurentReduction_mk hIn, heckeFibreGeomLevelPic0OfIsCurveOver_mk]
  congr 1
  apply Subtype.ext
  rw [coe_laurentReductionDegZero, coe_heckeFibreGeomLevelDegZero, coe_laurentReductionDegZero]
  have hc : ((Pic0.degZeroCorrespondence (heckeBetaBar (AlgebraicClosure ℚ) N ℓ)
      (heckeAlphaBar (AlgebraicClosure ℚ) N ℓ) hβ hα hFI D : Divisor _ _)) =
      heckeDivBar hα hβ (D : Divisor _ _) :=
    Pic0.coe_degZeroCorrespondence _ _ hβ hα hFI D
  rw [hc]
  have key := mapDomain_heckeDivBar_of_places N ℓ A data hKr hα hβ hIn.choose
    (hP hIn.choose hIn.choose_spec.1) (D : Divisor _ _)
  simpa only [laurentReductionDiv_apply] using key

end PicCongruence

end RH.MixedEichlerShimura
