import Plans.Nov19.FLTRamanujanLevels
import Plans.Nov19.FLTDefs.Def_ModularCurve_PlaceWidthChar
import Plans.Dec12.GluedGenus

/-!
# The supersingular genus: the glued genus on the supersingular places, with the shtuka as its gluing

The FLT tree's supersingular places `ssPlaces p N K` of the modular function field of level `N` over an algebraically closed
field `K` of characteristic `p`, with its family of correspondences `ssHeckeFamilyC` (the `ℓ`-correspondence `ssHeckeMatrixC`
at `ℓ ≠ p`, Frobenius `ssFrobMatrixC` at `ℓ = p`) and the place widths `placeWidthChar`, form a `GluedGenus`: `ssGenus`.
No quaternion class set and no Brandt matrix enter. Its gluing operator at `p` is Frobenius on the places
(`heckeAt_ssGenus_self`), at `ℓ ≠ p` the supersingular `ℓ`-correspondence (`heckeAt_ssGenus_of_ne`). At level one,
`plans_2026-11-19/flt_ramanujan` gives the rest, with the FLT tree's statements as hypotheses: reciprocity with the widths
(`balancedAt_ssGenus`) and the Ramanujan bound at every prime `p` and every `ℓ ≠ p` (`ramanujan_ssGenus`).
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld RHIntake.FLTInputs

namespace RH.GluedGenus

/-- **The supersingular genus.** Over an algebraically closed field `K` of characteristic `p`, at level `N`: the classes
are the supersingular places of the modular function field, the weight of a place is its width `placeWidthChar`, the
gluing count `nbr ℓ i j` at a prime `ℓ` is the `(j, i)` entry of the FLT tree's correspondence `ssHeckeFamilyC` at `ℓ`
(the supersingular `ℓ`-correspondence for `ℓ ≠ p`, Frobenius on the places for `ℓ = p`) and `0` at non-primes, and
`theta i n` is `1` at `n = 0` and `2 · width · nbr n i i` otherwise. The rank is 2. It takes the integrality of the two
degeneracy maps (`hlegs`) and positive widths (`hw`) as inputs. On the proof path it is the general genus on which the
record's shtuka is the gluing at `p`, with no Brandt dictionary. -/
noncomputable def ssGenus (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
    [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1) : GluedGenus where
  ι := ↥(ssPlaces p N K)
  instDecEq := Classical.decEq _
  rank := 2
  aut x := placeWidthChar p N x.1
  aut_pos := hw
  nbr ℓ i j := if hℓ : ℓ.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨ℓ, hℓ⟩ j i).toNat else 0
  theta i n := if n = 0 then 1 else
    2 * placeWidthChar p N i.1 *
      (if hn : n.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨n, hn⟩ i i).toNat else 0)

section Gluing

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [DecidableEq K] (N : ℕ) [NeZero N]
  [Fintype ↥(ssPlaces p N K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
  (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
    (heckeAlphaC K N ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K N ℓ).toRingHom.IsIntegral)
  (hw : ∀ x : ↥(ssPlaces p N K), 0 < placeWidthChar p N x.1)

/-- **The gluing at `p` is Frobenius.** The gluing operator of the supersingular genus at the characteristic `p` is the
FLT tree's Frobenius matrix on the supersingular places, transposed and read in `ℚ`. On the proof path it is the shtuka
(Frobenius on the places) as the genus's own operator at `p`. -/
theorem heckeAt_ssGenus_self (i j : ↥(ssPlaces p N K)) :
    heckeAt (ssGenus p K N data hKr hlegs hw) p i j = ((ssFrobMatrixC p K N data hKr j i : ℤ) : ℚ) := by
  have hp : p.Prime := Fact.out
  have h1 : ssHeckeFamilyC p K N data hKr hlegs ⟨p, hp⟩ j i = ssFrobMatrixC p K N data hKr j i := by
    simp [ssHeckeFamilyC]
  have h0 : 0 ≤ ssFrobMatrixC p K N data hKr j i := by
    simp only [ssFrobMatrixC, Matrix.of_apply]; split_ifs <;> norm_num
  show (((if hℓ : p.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨p, hℓ⟩ j i).toNat else 0 : ℕ)) : ℚ) = _
  rw [dif_pos hp, h1, ← Int.cast_natCast, Int.toNat_of_nonneg h0]

/-- **The gluing at `ℓ ≠ p` is the supersingular `ℓ`-correspondence.** For a prime `ℓ ≠ p`, the gluing operator of the
supersingular genus at `ℓ` is the FLT tree's matrix `ssHeckeMatrixC` of the `ℓ`-correspondence on the supersingular places,
transposed and read in `ℚ`. On the proof path it is the genus's operator at the good primes, with no Brandt matrix. -/
theorem heckeAt_ssGenus_of_ne (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p) (i j : ↥(ssPlaces p N K)) :
    heckeAt (ssGenus p K N data hKr hlegs hw) ℓ i j =
      ((ssHeckeMatrixC p K N ℓ (hlegs ℓ).1 (hlegs ℓ).2 j i : ℤ) : ℚ) := by
  show (((if hℓ' : ℓ.Prime then (ssHeckeFamilyC p K N data hKr hlegs ⟨ℓ, hℓ'⟩ j i).toNat else 0 : ℕ)) : ℚ) = _
  rw [dif_pos hℓ]
  simp only [ssHeckeFamilyC, if_neg hℓp]
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (RH.FLTRamanujan.Levels.ssHeckeMatrixC_nonneg p N ℓ _ _ j i)]

end Gluing

/-- **Reciprocity of the supersingular genus at level one.** For a prime `ℓ ≠ p`, over an algebraically closed `K`, the
gluing of `ssGenus` at `ℓ` is balanced for the widths, given the FLT tree's correspondence on a point (`hCorr`) and its
two width statements (`hWcomm`, `hWexch`), through `RH.FLTRamanujan.Levels.ssHeckeMatrixC_balance`. On the proof path it is
the genus's `BalancedAt` at the good primes, which `toHalfStepFamily` needs. -/
theorem balancedAt_ssGenus (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K]
    [Fintype ↥(ssPlaces p 1 K)] (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ],
      (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral ∧ (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p 1 K), 0 < placeWidthChar p 1 x.1)
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K 1 ℓ)] :
    BalancedAt (ssGenus p K 1 data hKr hlegs hw) ℓ := by
  intro i j
  have h := RH.FLTRamanujan.Levels.ssHeckeMatrixC_balance hCorr hWcomm hWexch p ℓ hℓ hℓp
    (hlegs ℓ).1 (hlegs ℓ).2 j i
  have hi : (((ssGenus p K 1 data hKr hlegs hw).nbr ℓ i j : ℕ) : ℚ) =
      ((ssHeckeMatrixC p K 1 ℓ (hlegs ℓ).1 (hlegs ℓ).2 j i : ℤ) : ℚ) :=
    heckeAt_ssGenus_of_ne p K 1 data hKr hlegs hw ℓ hℓ hℓp i j
  have hj : (((ssGenus p K 1 data hKr hlegs hw).nbr ℓ j i : ℕ) : ℚ) =
      ((ssHeckeMatrixC p K 1 ℓ (hlegs ℓ).1 (hlegs ℓ).2 i j : ℤ) : ℚ) :=
    heckeAt_ssGenus_of_ne p K 1 data hKr hlegs hw ℓ hℓ hℓp j i
  have hai : (((ssGenus p K 1 data hKr hlegs hw).aut i : ℕ) : ℚ) = ((placeWidthChar p 1 i.1 : ℕ) : ℚ) := rfl
  have haj : (((ssGenus p K 1 data hKr hlegs hw).aut j : ℕ) : ℚ) = ((placeWidthChar p 1 j.1 : ℕ) : ℚ) := rfl
  have h' : ((placeWidthChar p 1 j.1 : ℕ) : ℚ) * ((ssHeckeMatrixC p K 1 ℓ (hlegs ℓ).1 (hlegs ℓ).2 j i : ℤ) : ℚ) =
      ((placeWidthChar p 1 i.1 : ℕ) : ℚ) * ((ssHeckeMatrixC p K 1 ℓ (hlegs ℓ).1 (hlegs ℓ).2 i j : ℤ) : ℚ) := by
    exact_mod_cast h
  have key : (((ssGenus p K 1 data hKr hlegs hw).nbr ℓ i j : ℕ) : ℚ) * ((ssGenus p K 1 data hKr hlegs hw).aut j : ℕ) =
      (((ssGenus p K 1 data hKr hlegs hw).nbr ℓ j i : ℕ) : ℚ) * ((ssGenus p K 1 data hKr hlegs hw).aut i : ℕ) := by
    rw [hi, hj, hai, haj]
    linear_combination h'
  exact_mod_cast key

/-- **Ramanujan on the supersingular genus, at every prime level.** For a prime `p`, a valuation ring `A` of `ℚ̄` over `p`
(residue field `κ`), and a prime `ℓ ≠ p`: the gluing of `ssGenus` over `κ` at level one at `ℓ` is a half-step family
(count `nbr ℓ`, mass `1/width`, `q = ℓ`) satisfying `HalfStepFamily.Ramanujan`, given the FLT tree's statements that
`RH.FLTRamanujan.Levels.ramanujan_every_level` takes as hypotheses. On the proof path it is the Ramanujan bound for the
general genus whose gluing at `p` is the shtuka, at every `p` and `ℓ`. -/
theorem ramanujan_ssGenus
    (hToric : ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC)
    (hComm : ModularCurve_heckeOperatorsCommuteBar)
    (hES : ModularCurve_frobeniusQuadratic_JZero)
    (hSMul : ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar)
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hFrob : ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (hKrC : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) [Fact p.Prime] (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] [CharP (IsLocalRing.ResidueField A) p]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (data : ModularPolynomialData p) (hKr : KroneckerCongruence p data)
    (hlegs : ∀ (ℓ : ℕ) [NeZero ℓ], (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hw : ∀ x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar p 1 x.1)
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)] :
    ∃ F : YangMills.HalfStepFamily (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι,
      F.q = ℓ ∧ (∀ i j, F.count i j = (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j) ∧
      (∀ i, F.mass i = 1 / ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).aut i : ℝ)) ∧
      F.Ramanujan := by
  classical
  obtain ⟨F, hq, hc, hm, hR⟩ := RH.FLTRamanujan.Levels.ramanujan_every_level hToric hComm hES hSMul hWeil hRedSmul
    hRedInj hRedIn hField hFrob hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD p Fact.out A hA ℓ hℓp
    (hlegs ℓ).1 (hlegs ℓ).2
  refine ⟨F, hq, fun i j => ?_, hm, hR⟩
  have h := heckeAt_ssGenus_of_ne p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw ℓ ℓ.2 hℓp i j
  simp only [heckeAt, Matrix.of_apply] at h
  have h2 : ((F.count i j : ℤ) : ℚ) = ((ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ
      (hlegs ℓ).1 (hlegs ℓ).2 j i : ℤ) : ℚ) := by exact_mod_cast hc i j
  exact_mod_cast h2.trans h.symm

end RH.GluedGenus

#print axioms RH.GluedGenus.heckeAt_ssGenus_self
#print axioms RH.GluedGenus.heckeAt_ssGenus_of_ne
#print axioms RH.GluedGenus.balancedAt_ssGenus
#print axioms RH.GluedGenus.ramanujan_ssGenus
