import Mathlib
import Definitions.Def_U64_GluedGenus
import Definitions.Def_U64_SSGenus
import Definitions.Def_U64_MyersPerry
import Definitions.Def_U64_Ladder
import Definitions.Def_U64_LatticeClasses
import Definitions.Def_U64_Def_ModularCurve_PlaceWidthChar
import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Definitions.Def_U64_ModularCurve_kroneckerCongruence
import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import Theorems.Thm_RH_GluedGenus_heckeAt_ssGenus_self
import Theorems.Thm_RH_GluedGenus_ramanujan_ssGenus
import Theorems.Thm_RH_GluedGenus_rotationPlanes_two_mul
import Theorems.Thm_RH_GluedGenus_photon_centre_rotationPlanes
import Theorems.Thm_RH_GluedGenus_photon_centre_sqrt
import Theorems.Thm_RH_GluedGenus_photonEigen_four
import Theorems.Thm_RH_GluedGenus_globalHolonomy_rank8
import Theorems.Thm_RH_HeckeTouch_photon_eigen
import Theorems.Thm_RH_HeckeTouch_cusp_real_angle
import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import Vendor.Whole.Dec12.OpenaiErh.ConstructionE8
import Vendor.Whole.Dec12.OpenaiErh.FrobTorus
import Vendor.Whole.Dec12.OpenaiErh.Isometry32
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs

/-!
# The rungs on the shtuka

The record's shtuka is the supersingular genus `RH.GluedGenus.ssGenus`: the supersingular places of the modular function
field in characteristic `p`, glued at `p` by Frobenius on the places and at `ℓ ≠ p` by the supersingular
`ℓ`-correspondence, Ramanujan at every `ℓ ≠ p` (`ramanujan_ssGenus`, on the FLT tree's statements as hypotheses). At `ℓ`
its gluing is a half-step family with `q = ℓ`. The fold rung `D = q + 1` is the Kerr hole of mass `D/4` and spin
`√(D − 1)/2`, with horizons `½` and `(D − 1)/2`.


- `photon_hecke_poly`: the photon (constant vector) has Hecke value `4M = q + 1`, and its Hecke polynomial
  `X² − (q + 1)X + q` factors through the doubled horizons `{1, q}` of rung `q + 1`.
- `cusp_on_spin_circle`: under Ramanujan a photon-free Hecke value `λ` has Hecke polynomial `X² − λX + q` with roots
  `α, ᾱ` on the circle `|x| = 2a` (twice the rung's spin), exchanged by the inversion `x ↦ q/x`, and `α = q^s` with
  `Re s = ½`.
- `shtuka_rungs`: on `ssGenus` over the residue field of `ℚ̄` at `p`: the gluing at `p` is Frobenius on the places, and the
  Verschiebung undoes Frobenius on every place; at every prime `ℓ ≠ p` the photon is rung `ℓ + 1` and every photon-free
  eigenvalue has its roots on the spin circle of rung `ℓ + 1` at `Re s = ½`.
- `mersenne_rung`: at `q = 2^m − 1` prime the photon's Hecke value is the number of points of the `m`-bit code, the
  scalar of the code transform squared, and the order of the nonsplit torus of `PSL(2, F_q)` doubled by the Frobenius
  inversion.
- `photon_ladders_horizons`: the photon parameter `[2n − 1] ⊕ [1]` of an even unimodular genus of rank `2n` is
  `[2r₊] ⊕ [2r₋]` of rung `2n`, centred at `r₊ − r₋ = rotationPlanes (2n)`.
- `e8_rung_on_genus`, `rank32_rung_on_genus`: at rank 8 the genus's class is Construction A of the 3-bit code, its
  holonomy holds and its photon is `[7] ⊕ [1]`; at rank 32 the codes `RM(2, 5)` and `QR(31)` give two classes, not
  isometric, with photon `[31] ⊕ [1]`.
- `half_on_both_sides`: the inner horizon `½` of every rung is the real part of the shtuka's cusp roots and, under
  `CriticalLine`, of every strip zero of every Dedekind zeta function.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

noncomputable section

namespace RH.ShtukaRungs

open YangMills RH.GluedGenus RH.OpenAIERH.Tensor Finset ModularCurve CerednikDrinfeld RHIntake.FLTInputs
open scoped Matrix

/-! ## The photon is the rung's horizon pair -/

/-- The doubled horizons of rung `q + 1`, `q ≥ 1`, are `1` and `q`. -/
theorem rung_doubled (q : ℕ) (hq : 1 ≤ q) :
    2 * kerrRm (rungMass ((q : ℝ) + 1)) (rungSpin ((q : ℝ) + 1)) = 1 ∧
      2 * kerrRp (rungMass ((q : ℝ) + 1)) (rungSpin ((q : ℝ) + 1)) = q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨h1, h2, -, -⟩ := rung_frobenius (D := (q : ℝ) + 1) (by linarith)
  exact ⟨h1, by rw [h2]; ring⟩

/-- The spin of rung `q + 1` is `√q / 2`. -/
theorem rungSpin_succ (q : ℕ) : rungSpin ((q : ℝ) + 1) = Real.sqrt q / 2 := by
  simp [rungSpin]

variable {ι : Type*} [Fintype ι]

/-- **The photon's Hecke polynomial is the rung's horizon polynomial.** For a half-step family with `q ≥ 1`, the photon
(the constant vector) has Hecke value `4M` with `M = (q + 1)/4` the mass of rung `q + 1`, and `X² − (q + 1)X + q` is
`(X − 2r₋)(X − 2r₊)` for the horizons of that rung. On the proof path it reads the photon of the shtuka's gluing at `ℓ`
as the Kerr hole of rung `ℓ + 1`. -/
theorem photon_hecke_poly (F : HalfStepFamily ι) (hq : 1 ≤ F.q) (i : ι) :
    ∑ j, (F.count i j : ℝ) * 1 = 4 * rungMass ((F.q : ℝ) + 1) ∧
    ∀ x : ℝ, x ^ 2 - (∑ j, (F.count i j : ℝ) * 1) * x + F.q =
      (x - 2 * kerrRm (rungMass ((F.q : ℝ) + 1)) (rungSpin ((F.q : ℝ) + 1))) *
        (x - 2 * kerrRp (rungMass ((F.q : ℝ) + 1)) (rungSpin ((F.q : ℝ) + 1))) := by
  rw [RH.HeckeTouch.photon_eigen F i]
  obtain ⟨h1, h2⟩ := rung_doubled F.q hq
  refine ⟨by simp only [rungMass]; ring, fun x => ?_⟩
  rw [h1, h2]
  ring

/-! ## Ramanujan puts the cusp roots on the spin circle -/

/-- The point `√q e^{iθ}`. -/
def satake (q : ℕ) (θ : ℝ) : ℂ := ⟨Real.sqrt q * Real.cos θ, Real.sqrt q * Real.sin θ⟩

/-- For `q > 1`: `√q e^{iθ}` and its conjugate are the roots of `X² − 2√q cos θ · X + q`; its modulus is twice the spin of
rung `q + 1`; the conjugate is `q` divided by it; and it is `q^s` with `Re s = ½`. -/
theorem satake_facts (q : ℕ) (hq : 1 < q) (θ : ℝ) :
    (∀ x : ℂ, x ^ 2 - ((2 * Real.sqrt q * Real.cos θ : ℝ) : ℂ) * x + q =
      (x - satake q θ) * (x - (starRingEnd ℂ) (satake q θ))) ∧
    ‖satake q θ‖ = 2 * rungSpin ((q : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake q θ) = q / satake q θ ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake q θ = (q : ℂ) ^ s := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hs2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hcs := Real.sin_sq_add_cos_sq θ
  have hsum : satake q θ + (starRingEnd ℂ) (satake q θ) = ((2 * Real.sqrt q * Real.cos θ : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [satake, Complex.cos_ofReal_re]; ring
  have hprod : satake q θ * (starRingEnd ℂ) (satake q θ) = (q : ℂ) := by
    apply Complex.ext <;> simp [satake]
    · nlinarith
    · ring
  have hnorm2 : ‖satake q θ‖ ^ 2 = q := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [satake]
    nlinarith
  have hnorm : ‖satake q θ‖ = Real.sqrt q := by
    rw [← hnorm2, Real.sqrt_sq (norm_nonneg _)]
  have hne : satake q θ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hnorm
    exact (Real.sqrt_pos.2 hq0).ne' hnorm.symm
  refine ⟨fun x => ?_, ?_, ?_, ?_⟩
  · rw [show (x - satake q θ) * (x - (starRingEnd ℂ) (satake q θ)) =
      x ^ 2 - (satake q θ + (starRingEnd ℂ) (satake q θ)) * x + satake q θ * (starRingEnd ℂ) (satake q θ) by ring,
      hsum, hprod]
  · rw [hnorm, rungSpin_succ]
    ring
  · rw [eq_div_iff hne, mul_comm, hprod]
  · have hlog : Real.log q ≠ 0 := (Real.log_pos (by exact_mod_cast hq)).ne'
    refine ⟨((1 / 2 : ℝ) : ℂ) + ((θ / Real.log q : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hqc : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [Complex.cpow_def_of_ne_zero hqc, show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_log hq0.le]
    have harg : ((Real.log q : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) + ((θ / Real.log q : ℝ) : ℂ) * Complex.I) =
        ((Real.log q / 2 : ℝ) : ℂ) + (θ : ℂ) * Complex.I := by
      have e1 : Real.log q * (1 / 2) = Real.log q / 2 := by ring
      have e2 : Real.log q * (θ / Real.log q) = θ := by field_simp
      rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, e1, e2]
    rw [harg, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    have hsq : Real.exp (Real.log q / 2) = Real.sqrt q := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]
      ring_nf
    rw [hsq]
    apply Complex.ext <;> simp [satake, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- **Ramanujan puts the cusp roots on the spin circle.** In a half-step family with `q > 1` satisfying the Ramanujan
bound, a photon-free Hecke eigenvalue `λ` has Hecke polynomial `X² − λX + q = (X − α)(X − ᾱ)` with `|α|` twice the spin
of rung `q + 1`, `ᾱ = q/α` (the rung's inversion `r ↦ a²/r`, doubled), and `α = q^s` with `Re s = ½`. On the proof path
it is the shtuka's Ramanujan bound read as the cusp side of the rung: the photon's roots are the horizons, the cusp's
roots are on the spin circle. -/
theorem cusp_on_spin_circle (F : HalfStepFamily ι) (hq : 1 < F.q) (hram : F.Ramanujan) (v : ι → ℝ) (lam : ℝ)
    (hv : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) (hperp : ∑ i, F.mass i * v i = 0) (hne : v ≠ 0) :
    ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + F.q = (x - α) * (x - (starRingEnd ℂ) α)) ∧
      ‖α‖ = 2 * rungSpin ((F.q : ℝ) + 1) ∧ (starRingEnd ℂ) α = F.q / α ∧
      ∃ s : ℂ, s.re = 1 / 2 ∧ α = (F.q : ℂ) ^ s := by
  obtain ⟨θ, hθ⟩ := RH.HeckeTouch.cusp_real_angle F (by omega) hram v lam hv hperp hne
  obtain ⟨h1, h2, h3, h4⟩ := satake_facts F.q hq θ
  refine ⟨satake F.q θ, fun x => ?_, h2, h3, h4⟩
  rw [hθ]
  exact h1 x

/-! ## On the shtuka -/

/-- **The rungs on the shtuka.** On the supersingular genus at level one over the residue field `κ` of a valuation ring of
`ℚ̄` over `p`, given the FLT tree's statements that `ramanujan_ssGenus` takes:
- the gluing at `p` is Frobenius on the supersingular places (`heckeAt_ssGenus_self`), and the Verschiebung undoes
  Frobenius on every place of the modular function field (`verOnPlacesGeomLevel_frobOnPlacesGeomLevel`);
- at every prime `ℓ ≠ p`, every place has `4M` neighbours, `M` the mass of rung `ℓ + 1`, and `X² − (ℓ + 1)X + ℓ` factors
  through the doubled horizons of rung `ℓ + 1`;
- at every prime `ℓ ≠ p`, a gluing eigenvector `v` of eigenvalue `λ` orthogonal to the photon for the widths has Hecke
  polynomial `X² − λX + ℓ = (X − α)(X − ᾱ)` with `|α|` twice the spin of rung `ℓ + 1`, `ᾱ = ℓ/α`, `α = ℓ^s`, `Re s = ½`.
On the proof path it is the door that puts the fold rungs on the record's shtuka: Frobenius at `p`, the rung `ℓ + 1` at
`ℓ`. -/
theorem shtuka_rungs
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
    (hw : ∀ x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)), 0 < placeWidthChar p 1 x.1) :
    (∀ i j, heckeAt (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw) p i j =
        ((ssFrobMatrixC p (IsLocalRing.ResidueField A) 1 data hKr j i : ℤ) : ℚ)) ∧
    (∀ w, verOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr
        (frobOnPlacesGeomLevel (IsLocalRing.ResidueField A) 1 data hKr w) = w) ∧
    ∀ (ℓ : Nat.Primes), (ℓ : ℕ) ≠ p → [NeZero (ℓ : ℕ)] →
      (∀ i, ∑ j, ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j : ℝ) =
          4 * rungMass ((ℓ : ℝ) + 1)) ∧
      (∀ x : ℝ, x ^ 2 - ((ℓ : ℝ) + 1) * x + ℓ =
        (x - 2 * kerrRm (rungMass ((ℓ : ℝ) + 1)) (rungSpin ((ℓ : ℝ) + 1))) *
          (x - 2 * kerrRp (rungMass ((ℓ : ℝ) + 1)) (rungSpin ((ℓ : ℝ) + 1)))) ∧
      ∀ (v : (ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).ι → ℝ) (lam : ℝ),
        (∀ i, ∑ j, ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j : ℝ) * v j = lam * v i) →
        ∑ i, 1 / ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).aut i : ℝ) * v i = 0 → v ≠ 0 →
        ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + (ℓ : ℕ) = (x - α) * (x - (starRingEnd ℂ) α)) ∧
          ‖α‖ = 2 * rungSpin ((ℓ : ℝ) + 1) ∧ (starRingEnd ℂ) α = ((ℓ : ℕ) : ℂ) / α ∧
          ∃ s : ℂ, s.re = 1 / 2 ∧ α = ((ℓ : ℕ) : ℂ) ^ s := by
  refine ⟨heckeAt_ssGenus_self p _ 1 data hKr hlegs hw,
    verOnPlacesGeomLevel_frobOnPlacesGeomLevel _ 1 data hKr, fun ℓ hℓp _ => ?_⟩
  obtain ⟨F, hFq, hc, hm, hR⟩ := ramanujan_ssGenus hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob
    hAlgCl hKrC hα hβ hCorr hWcomm hWexch hWpos hPD p A hA data hKr hlegs hw ℓ hℓp
  have hq1 : 1 ≤ F.q := by rw [hFq]; exact ℓ.2.one_lt.le
  have hq2 : 1 < F.q := by rw [hFq]; exact ℓ.2.one_lt
  have hcount : ∀ i j, ((ssGenus p (IsLocalRing.ResidueField A) 1 data hKr hlegs hw).nbr ℓ i j : ℝ) =
      (F.count i j : ℝ) := fun i j => by rw [hc]
  obtain ⟨hd1, hd2⟩ := rung_doubled ℓ ℓ.2.one_lt.le
  refine ⟨fun i => ?_, fun x => by rw [hd1, hd2]; ring, fun v lam hv hperp hne => ?_⟩
  · have h := (photon_hecke_poly F hq1 i).1
    simp only [mul_one, ← hcount, hFq] at h
    exact h
  · have hv' : ∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i := fun i => by
      simp only [← hcount]; exact hv i
    have hperp' : ∑ i, F.mass i * v i = 0 := by simp only [hm]; exact hperp
    have h := cusp_on_spin_circle F hq2 hR v lam hv' hperp' hne
    rw [hFq] at h
    exact h

/-! ## The Mersenne rungs: the code and the Frobenius inversion -/

/-- **The Mersenne rungs on the shtuka.** In a half-step family with `q = 2^m − 1` prime, `m ≥ 2`, the photon's Hecke value
is the number of points of the `m`-bit code, the code transform applied twice is multiplication by it, and it is the order
of the nonsplit torus of `PSL(2, F_q)` doubled by an involution that inverts it (`frob_inversion_doubles`). On the proof
path it puts the doubling chain's code and Frobenius inversion on the shtuka's gluing at the Mersenne primes
`ℓ = 3, 7, 31`. -/
theorem mersenne_rung (F : HalfStepFamily ι) {m : ℕ} (hm : 2 ≤ m) (hq : F.q = 2 ^ m - 1) [Fact (2 ^ m - 1).Prime]
    (i : ι) :
    ∑ j, (F.count i j : ℝ) * 1 = Fintype.card (Cube m) ∧
    (∀ T : Cube m → ℝ, walsh ℝ (walsh ℝ T) = (∑ j, (F.count i j : ℝ) * 1) • T) ∧
    ∃ S : Subgroup (CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ m - 1))),
      ∃ w : CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ m - 1)),
      IsCyclic S ∧ Nat.card S = 2 ^ (m - 1) ∧ w ∉ S ∧ w * w = 1 ∧
      (∀ t : CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ m - 1)), t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w :
        Subgroup (CFSG.BenderSuzuki.MatrixGroups.PSL2MatrixGroup (ZMod (2 ^ m - 1)))) = ∑ j, F.count i j := by
  have hpow : (2 ^ m - 1 : ℕ) + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
  have hph : ∑ j, (F.count i j : ℝ) * 1 = 2 ^ m := by
    rw [RH.HeckeTouch.photon_eigen F i, hq]
    exact_mod_cast hpow
  have h2m : (2 : ℝ) ≤ 2 ^ m := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨S, w, h1, h2, h3, h4, h5, h6⟩ := frob_inversion_doubles hm
  refine ⟨by rw [hph, card_cube]; push_cast; ring, fun T => ?_, S, w, h1, h2, h3, h4, h5, ?_⟩
  · rw [walsh_walsh_frob (by omega) T, (rung_frobenius h2m).2.2.2, hph]
  · rw [h6, F.ward i, hq, hpow]

/-! ## The photon of a genus is the rung's horizon pair as ladders -/

/-- **The photon's ladders are the doubled horizons.** For `n ≥ 1`, rung `2n` has doubled horizons `2r₊ = 2n − 1` and
`2r₋ = 1`, and `r₊ − r₋ = rotationPlanes (2n)`; the photon parameter `[2n − 1] ⊕ [1]` of an even unimodular genus of rank
`2n`, centred at `rotationPlanes (2n)`, has eigenvalue `1 + p + ⋯ + p^{2n−2} + p^{rotationPlanes (2n)}`
(`photon_centre_rotationPlanes`). On the proof path it reads the genus photon `[2r₊] ⊕ [2r₋]` on the rung of its rank. -/
theorem photon_ladders_horizons (n : ℕ) (hn : 1 ≤ n) {s : ℝ} (hs : s ≠ 0) :
    2 * kerrRp (rungMass (2 * (n : ℝ))) (rungSpin (2 * (n : ℝ))) = ((2 * n - 1 : ℕ) : ℝ) ∧
    2 * kerrRm (rungMass (2 * (n : ℝ))) (rungSpin (2 * (n : ℝ))) = ((1 : ℕ) : ℝ) ∧
    kerrRp (rungMass (2 * (n : ℝ))) (rungSpin (2 * (n : ℝ))) -
        kerrRm (rungMass (2 * (n : ℝ))) (rungSpin (2 * (n : ℝ))) = (rotationPlanes (2 * n) : ℝ) ∧
    (s ^ 2) ^ rotationPlanes (2 * n) * (ladder (2 * n - 1) s + ladder 1 s) =
      ∑ j ∈ range (2 * n - 1), (s ^ 2) ^ j + (s ^ 2) ^ rotationPlanes (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h1, h2⟩ := rung_horizons (D := 2 * (n : ℝ)) (by linarith)
  have hc : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hr : (rotationPlanes (2 * n) : ℝ) = (n : ℝ) - 1 := by
    rw [rotationPlanes_two_mul n hn, Nat.cast_sub hn]
    simp
  refine ⟨by rw [h2, hc]; ring, by rw [h1]; norm_num, by rw [h1, h2, hr]; ring,
    photon_centre_rotationPlanes n hn hs⟩

/-- **The E8 rung on the genus.** The holonomy of the rank-8 genus holds (`globalHolonomy_rank8`); its one class is
Construction A of the 3-bit code, with half the dot product the Cartan form of E8, of determinant 1
(`constructionA_e8`); its rank is the number of points of the code and the code transform squared is multiplication by it;
rung 8 has doubled horizons `7` and `1`; and the photon eigenvalue `e8Neighbours p` is `p^{rotationPlanes 8}(tr[7] + tr[1])`
at `√p`. On the proof path it is the door that puts the code, E8, its holonomy and rung 8 on one genus. -/
theorem e8_rung_on_genus :
    GlobalHolonomy rank8 ∧
    (∃ e : (Fin 8 → ℤ) ≃+ cA,
      (∀ c c', (e c : Fin 8 → ℤ) ⬝ᵥ (e c' : Fin 8 → ℤ) = 2 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c'))) ∧
      CartanMatrix.E₈.det = 1) ∧
    rank8.rank = Fintype.card (Cube 3) ∧
    (∀ T : Cube 3 → ℝ, walsh ℝ (walsh ℝ T) = (rank8.rank : ℝ) • T) ∧
    2 * kerrRp (rungMass 8) (rungSpin 8) = 7 ∧ 2 * kerrRm (rungMass 8) (rungSpin 8) = 1 ∧
    ∀ p : ℕ, 0 < p →
      (p : ℝ) ^ rotationPlanes 8 * (ladder 7 (Real.sqrt p) + ladder 1 (Real.sqrt p)) = (e8Neighbours p : ℝ) := by
  obtain ⟨h1, h2⟩ := rung_horizons (D := 8) (by norm_num)
  refine ⟨globalHolonomy_rank8, constructionA_e8, by rw [card_cube]; rfl, fun T => ?_,
    by rw [h2]; norm_num, by rw [h1]; norm_num, fun p hp => ?_⟩
  · rw [walsh_walsh_frob (by norm_num) T, (rung_frobenius (by norm_num : (2 : ℝ) ≤ 2 ^ 3)).2.2.2]
    norm_num
  · have h := photon_centre_sqrt 4 (by norm_num) p hp
    rw [photonEigen_four] at h
    exact h

/-- **The rank-32 rung on the genus.** Construction A of `RM(2, 5)` and of the quadratic-residue code on `P¹(F₃₁)` are even
unimodular lattices of rank 32 (`rm_lattice`, `qr_lattice`) that are not isometric (`rank32_lattices_not_isometric`): two
classes of the genus of rank 32. Rung 32 has doubled horizons `31` and `1`, `rotationPlanes 32 = 15`, and the photon
`[31] ⊕ [1]` centred at 15 has eigenvalue `1 + p + ⋯ + p³⁰ + p¹⁵`. On the proof path it is the door that puts the rank-32
codes and rung 32 on one genus. -/
theorem rank32_rung_on_genus :
    ((∃ e : (Fin 32 → ℤ) ≃+ constrA rmGenF,
      ∀ c c', (e c : Fin 32 → ℤ) ⬝ᵥ (e c' : Fin 32 → ℤ) = 2 * (c ⬝ᵥ (rmG *ᵥ c'))) ∧
      (∀ c : Fin 32 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (rmG *ᵥ c)) ∧ IsUnit rmG.det) ∧
    ((∃ e : (Fin 32 → ℤ) ≃+ constrA qrGenF,
      ∀ c c', (e c : Fin 32 → ℤ) ⬝ᵥ (e c' : Fin 32 → ℤ) = 2 * (c ⬝ᵥ (qrG *ᵥ c'))) ∧
      (∀ c : Fin 32 → ℤ, (2 : ℤ) ∣ c ⬝ᵥ (qrG *ᵥ c)) ∧ IsUnit qrG.det) ∧
    (¬ ∃ e : constrA rmGenF ≃+ constrA qrGenF, ∀ y y' : constrA rmGenF,
      (e y : Fin 32 → ℤ) ⬝ᵥ (e y' : Fin 32 → ℤ) = (y : Fin 32 → ℤ) ⬝ᵥ (y' : Fin 32 → ℤ)) ∧
    2 * kerrRp (rungMass 32) (rungSpin 32) = 31 ∧ 2 * kerrRm (rungMass 32) (rungSpin 32) = 1 ∧
    rotationPlanes 32 = 15 ∧
    ∀ s : ℝ, s ≠ 0 → (s ^ 2) ^ 15 * (ladder 31 s + ladder 1 s) = ∑ j ∈ range 31, (s ^ 2) ^ j + (s ^ 2) ^ 15 := by
  obtain ⟨h1, h2⟩ := rung_horizons (D := 32) (by norm_num)
  exact ⟨rm_lattice, qr_lattice, rank32_lattices_not_isometric, by rw [h2]; norm_num, by rw [h1]; norm_num, rfl,
    fun s hs => photon_centre_rotationPlanes 16 (by norm_num) hs⟩

/-! ## The inner horizon on both sides -/

/-- **The inner horizon `½` on both sides.** For every rung `D ≥ 2`, with `r₋ = ½` its inner horizon: under `CriticalLine`,
every number field `K` has an entire `g = (s − 1) ζ_K` on `Re s > 1` whose zeros in the strip have real
part `r₋`; and in every half-step family with `q > 1` satisfying Ramanujan (the shtuka's gluing at `ℓ ≠ p`,
`shtuka_rungs`), every photon-free eigenvalue's Hecke roots are `q^s` with `Re s = r₋`. On the proof path it is the door
that reads the number-field critical line and the shtuka's cusp exponents as the same inner horizon. -/
theorem half_on_both_sides (hCL : RH.OpenAIERH.CriticalLine) {D : ℝ} (hD : 2 ≤ D) :
    (∀ (K : Type) [Field K] [NumberField K], ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = kerrRm (rungMass D) (rungSpin D)) ∧
    ∀ {κ : Type} [Fintype κ] (F : HalfStepFamily κ), 1 < F.q → F.Ramanujan → ∀ (v : κ → ℝ) (lam : ℝ),
      (∀ i, ∑ j, (F.count i j : ℝ) * v j = lam * v i) → ∑ i, F.mass i * v i = 0 → v ≠ 0 →
      ∃ α : ℂ, (∀ x : ℂ, x ^ 2 - (lam : ℂ) * x + F.q = (x - α) * (x - (starRingEnd ℂ) α)) ∧
        ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧ α = (F.q : ℂ) ^ s := by
  rw [(rung_horizons hD).1]
  refine ⟨fun K _ _ => ?_, fun F hq hram v lam hv hperp hne => ?_⟩
  · obtain ⟨g, hg, -, h1, h2⟩ := hCL K
    exact ⟨g, hg, h1, h2⟩
  · obtain ⟨α, h1, -, -, h4⟩ := cusp_on_spin_circle F hq hram v lam hv hperp hne
    exact ⟨α, h1, h4⟩

end RH.ShtukaRungs

#print axioms RH.ShtukaRungs.rung_doubled
#print axioms RH.ShtukaRungs.rungSpin_succ
#print axioms RH.ShtukaRungs.photon_hecke_poly
#print axioms RH.ShtukaRungs.satake_facts
#print axioms RH.ShtukaRungs.cusp_on_spin_circle
#print axioms RH.ShtukaRungs.shtuka_rungs
#print axioms RH.ShtukaRungs.mersenne_rung
#print axioms RH.ShtukaRungs.photon_ladders_horizons
#print axioms RH.ShtukaRungs.e8_rung_on_genus
#print axioms RH.ShtukaRungs.rank32_rung_on_genus
#print axioms RH.ShtukaRungs.half_on_both_sides
