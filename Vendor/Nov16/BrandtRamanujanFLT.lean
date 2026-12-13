-- VENDORED from intake/raw/plans_2026-11-16/brandt_ramanujan/BrandtRamanujanFLT.lean@41afb1ea7 (whole file; commit 41afb1ea7, plans 2026-11-16/brandt ramanujan: BrandtRamanujanFLT): the module laid out at Gate A as Plans.Nov16.BrandtRamanujanFLT, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov16.RamanujanOfToric
import Vendor.Nov16.FLTInputs.WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder
import Vendor.Nov16.FLTInputs.CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Vendor.Nov16.FLTInputs.ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Vendor.Nov16.FLTInputs.ModularCurve_heckeOperatorsCommuteBar
import Vendor.Nov16.FLTInputs.ModularCurve_frobeniusQuadratic_JZero
import Vendor.Nov16.FLTInputs.ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Vendor.Nov16.FLTInputs.ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Vendor.Nov16.FLTInputs.ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Vendor.Nov16.FLTInputs.ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Vendor.Nov16.FLTInputs.ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Vendor.Nov16.FLTInputs.ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Vendor.Nov16.FLTInputs.ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Vendor.Nov16.FLTInputs.ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Vendor.Nov16.FLTInputs.ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
import Vendor.Nov16.FLTInputs.ModularCurve_ssPlaces_finite
import Vendor.Nov16.FLTInputs.ModularCurve_kroneckerCongruence
import Vendor.Nov16.FLTInputs.ModularCurve_heckeAlphaCIntegral_unconditional
import Vendor.Nov16.FLTInputs.ModularCurve_heckeBetaCIntegral_unconditional
import Vendor.FLT.Definitions.Def_WeierstrassCurve_ReductionMap
import Vendor.FLT.Theorems.Thm_ModularCurve_nonempty_modularPolynomialData
import Definitions.Def_U64_CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring
import Definitions.Def_U64_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import Definitions.Def_U64_ModularCurve_exists_cartierAnchor_toricMonodromyPart_ssHeckeFamilyC
import Definitions.Def_U64_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import Definitions.Def_U64_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import Definitions.Def_U64_ModularCurve_frobeniusQuadratic_JZero
import Definitions.Def_U64_ModularCurve_heckeAlphaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeBetaCIntegral_unconditional
import Definitions.Def_U64_ModularCurve_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_kroneckerCongruence
import Definitions.Def_U64_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import Definitions.Def_U64_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Definitions.Def_U64_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import Definitions.Def_U64_ModularCurve_ssPlaces_finite
import Definitions.Def_U64_RamanujanOfToric
import Definitions.Def_U64_ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat
import Definitions.Def_U64_ValuationSubring_exists_liesOverPrime_isFrobeniusAt_ratAlgClosure
import Definitions.Def_U64_ValuationSubring_isAlgClosed_residueField_of_isAlgClosed
import Definitions.Def_U64_WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder

set_option maxHeartbeats 4000000

/-!
The Brandt Ramanujan bound from eighteen statements of the FLT tree, each a hypothesis: `ramanujan_of_toric` applied to
`J₀(q)`, its toric part at `q`, a Frobenius at `ℓ` and the supersingular Hecke matrix at level one.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra Matrix Polynomial ModularCurve CerednikDrinfeld

namespace RHIntake.BrandtRamanujan

/-- Reindexing an eigenvector along an equivalence: if `B (e i) (e j) = 𝔅 i j` and `𝔅 v = μ v` with `v ≠ 0`, then
`B (v ∘ e⁻¹) = μ (v ∘ e⁻¹)` with `v ∘ e⁻¹ ≠ 0`. On the proof path: it carries a Brandt eigenvector on the class set to
the supersingular places. -/
theorem eigen_reindex_vendored {ι S : Type*} [Fintype ι] [Fintype S] (e : ι ≃ S) (B : Matrix S S ℤ) (𝔅 : Matrix ι ι ℤ)
    (h : ∀ i j, B (e i) (e j) = 𝔅 i j) (v : ι → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : (𝔅.map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v) :
    (B.map (Int.cast : ℤ → ℂ)) *ᵥ (v ∘ e.symm) = μ • (v ∘ e.symm) ∧ v ∘ e.symm ≠ 0 := by
  have hsub : (B.map (Int.cast : ℤ → ℂ)).submatrix e e = 𝔅.map (Int.cast : ℤ → ℂ) := by
    ext i j
    simp [h]
  refine ⟨?_, fun h0 => hv (funext fun i => by simpa using congrFun h0 (e i))⟩
  have hm := Matrix.submatrix_mulVec_equiv (B.map (Int.cast : ℤ → ℂ)) v e e
  rw [hsub, hev] at hm
  funext s
  have hs := congrFun hm (e.symm s)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] at hs ⊢
  exact hs.symm

open RHIntake.FLTInputs in
/-- The Weil polynomial of `X₀(q)` mod `ℓ` on `J₀(q)`: from the FLT statements of Weil for the modular curve mod `ℓ`, the
reduction of `J_H(q, ⊤)` mod `ℓ` (Frobenius-compatible, injective on prime-to-`ℓ` torsion, with its inputs) and the field
of `X₀(q)`, there is `P ∈ ℤ[X]` whose complex roots have norm `√ℓ` and with `P(σ) = 0` on the `r^m`-torsion of `J₀(q)`,
`σ` a Frobenius at `ℓ`, `r ≠ ℓ` prime. On the proof path: the `hW` input of `ramanujan_of_toric`. -/
theorem weil_jZero_of_flt_vendored
    (hWeil : ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.{0})
    (hRedSmul : ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt)
    (hRedInj : ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero)
    (hRedIn : ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd)
    (hField : ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull)
    (hAlgCl : ValuationSubring_isAlgClosed_residueField_of_isAlgClosed.{0})
    (q : ℕ) [NeZero q] {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓq : ¬ ℓ ∣ q) {r : ℕ} (hr : r.Prime) (hrℓ : r ≠ ℓ)
    (A' : ValuationSubring (AlgebraicClosure ℚ)) (hA' : A'.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A'.IsFrobeniusAt σ ℓ) :
    ∃ P : ℤ[X], (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ) ∧
      ∀ (m : ℕ) (z : JZero q), (r ^ m) • z = 0 →
        aeval (DistribSMul.toAddMonoidHom (JZero q) σ).toIntLinearMap P z = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have : CharP (IsLocalRing.ResidueField A') ℓ := ValuationSubring.charP_residueField_of_liesOverPrime_def hℓ hA'
  have : IsAlgClosed (IsLocalRing.ResidueField A') := hAlgCl A'
  obtain ⟨hF, hIn⟩ := hRedIn q ⊤ hℓq A' hA'
  obtain ⟨P, -, -, -, hkill, hroots⟩ :=
    hWeil (IsLocalRing.ResidueField A') (p := ℓ) (CohCarrier.GammaH q ⊤) hF
  have hr0 : ((r : ℕ) : IsLocalRing.ResidueField A') ≠ 0 :=
    (CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A') ℓ r).not.mpr
      fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  have hJH : ∀ (m : ℕ) (z : JH q ⊤), (r ^ m) • z = 0 →
      aeval (DistribSMul.toAddMonoidHom (JH q ⊤) σ).toIntLinearMap P z = 0 := by
    intro m z hz
    let red : JH q ⊤ →+ AlgebraicCurve.Pic0 (IsLocalRing.ResidueField A')
        (qExpFunctionFieldC (IsLocalRing.ResidueField A') (CohCarrier.GammaH q ⊤)) :=
      reductionQExpModL A' (CohCarrier.GammaH q ⊤)
    have hint := aeval_intertwine_vendored red (DistribSMul.toAddMonoidHom (JH q ⊤) σ).toIntLinearMap
      (qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A') (CohCarrier.GammaH q ⊤) ℓ).toIntLinearMap
      (fun w => hRedSmul q ⊤ hℓq A' hA' hIn σ hσ w) P z
    have hmem : red z ∈ AlgebraicCurve.Pic0.torsion (IsLocalRing.ResidueField A')
        (qExpFunctionFieldC (IsLocalRing.ResidueField A') (CohCarrier.GammaH q ⊤)) (r ^ m) := by
      rw [AlgebraicCurve.Pic0.mem_torsion, natCast_zsmul, ← map_nsmul, hz, map_zero]
    have hred0 := hkill r hr0 m (red z) hmem
    rw [← hint] at hred0
    refine hRedInj q ⊤ hℓq A' hA' hIn (r ^ m)
      (fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp (hℓ.dvd_of_dvd_pow h)).symm) _ ?_ hred0
    rw [← map_nsmul, hz, map_zero]
  have hFeq : xHFunctionField q ⊤ = modularFunctionFieldFull q := by
    show qExpFunctionFieldC ℚ (CohCarrier.GammaH q ⊤) = _
    rw [CohCarrier.GammaH_top]
    exact hField q
  have key : ∀ F₀ : IntermediateField ℚ (LaurentSeries ℚ), xHFunctionField q ⊤ = F₀ →
      ∀ (m : ℕ) (z : AlgebraicCurve.Pic0 (AlgebraicClosure ℚ) (laurentBaseChange (AlgebraicClosure ℚ) F₀)),
        (r ^ m) • z = 0 → aeval (DistribSMul.toAddMonoidHom _ σ).toIntLinearMap P z = 0 := by
    rintro F₀ rfl m z hz
    exact hJH m z hz
  exact ⟨P, hroots, fun m z hz => key _ hFeq m z hz⟩

open RHIntake.FLTInputs in
/-- For a maximal order `Λ` of the definite quaternion algebra over `ℚ` ramified exactly at the prime `q`, every
eigenvalue `μ ≠ ℓ + 1` of the Brandt matrix `B(ℓ)` (`ℓ ≠ q` prime) has `‖μ‖ ≤ 2√ℓ`, given eighteen statements of the FLT
tree as hypotheses (Deuring; Brandt = supersingular Hecke at level one; the toric part of `J₀(q)` at `q`; Hecke
commutativity and Eichler–Shimura on `J₀(q)`; the Weil polynomial of `X₀(q)` mod `ℓ` with its reduction; the field of
`X₀(q)`; a Frobenius over each prime; algebraically closed residue fields, algebraic over `𝔽_p`; finitely many
supersingular places; Kronecker's congruence; the two degeneracy maps integral). On the proof path: it is
`brandt_ramanujan` with its open inputs named, the `ramanujan` field of a `RH.BrandtTower` built from `Λ`. -/
theorem brandt_ramanujan_of_flt_vendored
    (hDeuring : WeierstrassCurve_exists_supersingular_rationalEndSubring_range_eq_of_isMaximalOrder)
    (hClass : CerednikDrinfeld_exists_classSet_equiv_ssPlaces_one_kernelIdealSet_of_rationalEndSubring)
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
    (hAlgebraic : ValuationSubring_algebra_isAlgebraic_zmod_residueField_of_isAlgebraic_rat.{0})
    (hFin : ModularCurve_ssPlaces_finite.{0})
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    {a b : ℚ} (q : ℕ) [Fact q.Prime] (hdef : IsDefiniteRamifiedExactlyAt a b q)
    (Λ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ : IsMaximalOrder Λ)
    [Fintype (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    [DecidableEq (ClassSet (Submodule.finiteIdeleStabilizer Λ))]
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq : ℓ ≠ q)
    (v : ClassSet (Submodule.finiteIdeleStabilizer Λ) → ℂ) (hv : v ≠ 0) (μ : ℂ)
    (hev : ((CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ)
        (primeHeckeSet Λ ℓ)).map (Int.cast : ℤ → ℂ)) *ᵥ v = μ • v)
    (hne : μ ≠ ((ℓ : ℂ) + 1)) :
    ‖μ‖ ≤ 2 * Real.sqrt ℓ := by
  classical
  have hq : q.Prime := Fact.out
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hℓq' : ¬ ℓ ∣ q := fun h => hℓq ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp h)
  -- an auxiliary prime `r` outside `{q, ℓ}`
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (q + ℓ + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrℓ : r ≠ ℓ := by omega
  have hrq : r ≠ q := by omega
  -- the valuation ring over `q` and its residue field `κ`
  obtain ⟨A, -, hA, -⟩ := hFrob ⟨q, hq⟩
  have : CharP (IsLocalRing.ResidueField A) q := ValuationSubring.charP_residueField_of_liesOverPrime_def hq hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := hAlgCl A
  let : Algebra (ZMod q) (IsLocalRing.ResidueField A) := ZMod.algebra _ q
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic (ZMod q) (IsLocalRing.ResidueField A) := hAlgebraic (AlgebraicClosure ℚ) A q
  have : Fintype ↥(ssPlaces q 1 (IsLocalRing.ResidueField A)) :=
    (hFin q 1 (IsLocalRing.ResidueField A)).fintype
  -- Deuring and the class set at level one: the Brandt matrix is the supersingular Hecke matrix
  obtain ⟨X₀, hX₀, hss, θ, hθ, hθΛ⟩ := hDeuring (κ := IsLocalRing.ResidueField A) q a b hdef Λ hΛ
  have := hX₀
  obtain ⟨Φ₁, -, hΦ⟩ := hClass (κ := IsLocalRing.ResidueField A) q X₀ hss a b hdef Λ hΛ θ hθ hθΛ
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) 1 m, hβ (IsLocalRing.ResidueField A) 1 m⟩
  set B : Matrix ↥(ssPlaces q 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces q 1 (IsLocalRing.ResidueField A)) ℤ :=
    ssHeckeMatrixC q (IsLocalRing.ResidueField A) 1 ℓ (hlegs ℓ).1 (hlegs ℓ).2 with hBdef
  have hΦ' : ∀ i j, B (Φ₁ i) (Φ₁ j) =
      CerednikDrinfeld.classSetHeckeMatrix (Submodule.finiteIdeleStabilizer Λ) (primeHeckeSet Λ ℓ) i j :=
    hΦ ℓ hℓ hℓq (hlegs ℓ).1 (hlegs ℓ).2
  -- the toric part of `J₀(q)` at `q`
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData q
  have hKr' := hKr q data
  let := heckeModuleBar q
  have htor := hToric q 1 q (one_mul q).symm hq.not_dvd_one A hA data hKr' hlegs
  obtain ⟨n, hcol, ε, hε, hn⟩ := htor
  set ℓp : Nat.Primes := ⟨ℓ, hℓ⟩
  have hfam : ssHeckeFamilyC q (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓp = B := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hℓq]
  have hcol' : ∀ i, ∑ j, B j i = (ℓ : ℤ) + 1 := by
    intro i
    have h := hcol ℓp i
    rw [hn ℓp hℓq', hfam] at h
    simpa only [Matrix.transpose_apply] using h
  let Bx := heckeCharacterAction (ssHeckeFamilyC q (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓp).transpose
    (hcol ℓp)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x
    funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  -- `J₀(q)`, `T_ℓ`, the toric part inside it
  let T : JZero q →+ JZero q := (heckeOperatorBar q ℓp).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero q) q (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero q := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓp)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (hComm q) ℓp (y : JZero q)
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓp y x
  -- `κˣ` has elements of every order `r ^ n`
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) q r).not.mpr
        fun h => hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  -- a Frobenius at `ℓ`, and Eichler–Shimura on the `r`-power torsion
  obtain ⟨A', σ, hA', hσ⟩ := hFrob ℓp
  set σJ : JZero q ≃+ JZero q := DistribMulAction.toAddEquiv (JZero q) σ
  have hndvd : ¬ ℓ ∣ q * r := fun h => (hℓ.dvd_mul.mp h).elim hℓq'
    fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  have hESr : ∀ (m : ℕ) (z : JZero q), (r ^ m) • z = 0 → σJ (σJ z) - T (σJ z) + ℓ • z = 0 := by
    intro m z hz
    have h := hES q r (hComm q) (hSMul q (hComm q)) ℓ hℓ hndvd A' hA' σ hσ z ⟨m, hz⟩
    have e : (heckeOperatorBar q ℓp) (σ • z) = heckeGen ℓp • (σ • z) :=
      (heckeModuleBar_heckeGen_smul (hComm q) ℓp (σ • z)).symm
    show σ • σ • z - heckeOperatorBar q ℓp (σ • z) + ℓ • z = 0
    rw [e]
    exact h
  -- the Weil polynomial of `X₀(q)` mod `ℓ`, on the `r`-power torsion of `J₀(q)`
  obtain ⟨P, hroots, hW0⟩ := weil_jZero_of_flt_vendored hWeil hRedSmul hRedInj hRedIn hField hAlgCl q hℓ hℓq' hr hrℓ A' hA' σ hσ
  have hW : ∀ (m : ℕ) (z : JZero q), (r ^ m) • z = 0 →
      aeval (σJ : JZero q →+ JZero q).toIntLinearMap P z = 0 := hW0
  -- the eigenvector, carried to the supersingular places
  obtain ⟨hev', hw⟩ := eigen_reindex_vendored Φ₁ B _ hΦ' v hv μ hev
  exact ramanujan_of_toric_vendored B ℓ hℓ.pos hcol' P hroots r hr.two_le σJ T hESr hW ι hι Tℓ hTℓ hG ε Bx hBx hε'
    _ hw μ hev' hne

end RHIntake.BrandtRamanujan
