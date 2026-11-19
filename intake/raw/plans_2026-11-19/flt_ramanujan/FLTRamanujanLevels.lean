import FLTRam.Theorems.Thm_ModularCurve_pic0Congr_jH_top_jZero_galois_hecke_diamond_compat
import FLTRam.Theorems.Thm_ModularCurve_qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull
import FLTRam.Theorems.Thm_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
import FLTRam.Theorems.Thm_ModularCurve_exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd
import FLTRam.Theorems.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import FLTRam.Theorems.Thm_ModularCurve_eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero
import FLTRam.Theorems.Thm_ModularCurve_heckeDiamondInputsHAll
import FLTRam.Theorems.Thm_ModularCurve_heckeInputsAlong_of_prime
import FLTRam.Theorems.Thm_ValuationSubring_isAlgClosed_residueField
import FLTRam.Definitions.Def_WeierstrassCurve_ReductionMap
import FLTRam.Theorems.Thm_ModularCurve_frobeniusQuadratic_JZero
import FLTRam.Theorems.Thm_ModularCurve_smulCommClass_JZero_of_heckeOperatorsCommuteBar
import FLTRam.Theorems.Thm_ModularCurve_heckeOperatorsCommuteBar
import FLTRam.Theorems.Thm_CerednikDrinfeld_exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar
import FLTRam.Theorems.Thm_ModularCurve_ssPlaces_finite
import FLTRam.Theorems.Thm_ValuationSubring_exists_isFrobeniusAt_rat
import FLTRam.Theorems.Thm_ModularCurve_heckeAlphaCIntegral_unconditional
import FLTRam.Theorems.Thm_ModularCurve_heckeBetaCIntegral_unconditional
import FLTRam.Theorems.Thm_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import RamanujanFromWeil
import Theorems.Thm_RH_ConnectLeeYang_rh_of_siteProd_approximants
/-!
# Ramanujan at every prime level from the FLT tree, and the Brandt sites at every odd prime level (2026-11-19)

The FLT theorems enter as named statements (Prove2me, Proved at Mathlib `0df444a`, laid out by `scratch/layout.py` in
`stmt` mode and built by `scratch/build.py` into `.lake/fltram_build/`; `sh test_flt.sh FLTRamanujanLevels`). Each such
statement module carries exactly one `sorry`, which the full kernel check (their proofs compiled here) removes; this file
has none of its own. The algebra is `RamanujanFromWeil.lean`.

* `weil_jZero`: Weil for `X₀(N)` mod `ℓ` carried to the `r`-power torsion of `J₀(N)` (reduction mod `ℓ`, injective on
  prime-to-`ℓ` torsion, and the `JH ⊤ ≃ JZero` bridge with `hF_top`).
* `realPoly_kills_jZero`: with Eichler–Shimura (`frobeniusQuadratic_JZero`), `realPoly P ℓ` kills `T_ℓ` there.
* `lattice_kill_of_toric`: through the toric part `≃ Hom(X_Σ, κ̄ˣ)`, it kills the supersingular matrix on `X_Σ`.
* `correspondence_single_nonneg`: the correspondence of one place is effective.
* `ramanujan_every_level`: for every prime `p` and every prime `ℓ ≠ p`, the half-step family of the supersingular
  `α_*β^*` correspondence (count `(T ℓ)ᵀ`, mass `1/placeWidth`) satisfies `HalfStepFamily.Ramanujan`.
* `rh_of_flt_sites`: the Brandt-sites door at every odd prime level, its open input `hconv`.
-/

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open ModularCurve Polynomial

namespace RH.FLTRamanujan.Levels

theorem pow_intertwine {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (a : Module.End ℤ A) (b : Module.End ℤ B) (h : ∀ x, f (a x) = b (f x)) (n : ℕ) (x : A) :
    f ((a ^ n) x) = (b ^ n) (f x) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]

theorem aeval_intertwine {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (a : Module.End ℤ A) (b : Module.End ℤ B) (h : ∀ x, f (a x) = b (f x)) (Q : ℤ[X]) (x : A) :
    f (aeval a Q x) = aeval b Q (f x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n c =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul,
      pow_intertwine f a b h]

theorem gammaH_top (M : ℕ) [NeZero M] : CohCarrier.GammaH M ⊤ = CongruenceSubgroup.Gamma0 M := by
  ext A; simp [CohCarrier.mem_GammaH_iff]

theorem hF_top (M : ℕ) [NeZero M] : xHFunctionFieldBar M ⊤ = modularFunctionFieldBar M := by
  show laurentBaseChange (AlgebraicClosure ℚ) (qExpFunctionFieldC ℚ (CohCarrier.GammaH M ⊤)) =
    laurentBaseChange (AlgebraicClosure ℚ) (modularFunctionFieldFull M)
  rw [gammaH_top, qExpFunctionFieldC_rat_gamma0_eq_modularFunctionFieldFull]

/-- The action of a Galois element on an abelian group with a distributive action, as a `ℤ`-linear endomorphism. -/
noncomputable def galEnd {J : Type*} [AddCommGroup J]
    [DistribMulAction (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) J]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : Module.End ℤ J :=
  (DistribSMul.toAddMonoidHom J σ).toIntLinearMap

/-- **Weil on the `r`-power torsion of `J₀(N)`.** For a Frobenius `σ` at `ℓ ∤ N` and a prime `r ≠ ℓ` there is a monic
`P ∈ ℤ[X]` with every complex root of norm `√ℓ` that kills `σ` on the `r`-power torsion of `J₀(N)`. -/
theorem weil_jZero (N : ℕ) [NeZero N] {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime) (hℓN : ¬ ℓ ∣ N)
    (hrℓ : r ≠ ℓ) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) :
    ∃ P : ℤ[X], P.Monic ∧ (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt ℓ) ∧
      ∀ x : JZero N, (∃ n : ℕ, r ^ n • x = 0) → aeval (galEnd σ) P x = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact r.Prime := ⟨hr⟩
  have : CharP (IsLocalRing.ResidueField A) ℓ := ValuationSubring.charP_residueField_of_liesOverPrime_def hℓ hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  obtain ⟨hFtr, hred⟩ := exists_transcendental_and_reductionInputsQExpModL_gammaH_of_not_dvd N ⊤ hℓN A hA
  obtain ⟨P, hPm, -, -, hkill, hroots⟩ :=
    exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt
      (IsLocalRing.ResidueField A) (CohCarrier.GammaH N ⊤) hFtr
  refine ⟨P, hPm, hroots, ?_⟩
  set e : JH N ⊤ ≃+ JZero N := AlgebraicCurve.Pic0.congr (IntermediateField.equivOfEq (hF_top N)).toRingEquiv
    (fun a => (IntermediateField.equivOfEq (hF_top N)).commutes a) with he
  obtain ⟨hgal, -, -⟩ := pic0Congr_jH_top_jZero_galois_hecke_diamond_compat N (heckeDiamondInputsHAll N ⊤)
    (fun ℓ' hℓ' => by haveI : Fact ℓ'.Prime := ⟨hℓ'⟩; exact heckeInputsAlong_of_prime _ N ℓ') (hF_top N) e
    (fun x => rfl)
  let red : JH N ⊤ →+ AlgebraicCurve.Pic0 (IsLocalRing.ResidueField A)
      ↥(qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH N ⊤)) :=
    reductionQExpModL A (CohCarrier.GammaH N ⊤)
  set Fr : Module.End ℤ _ := (qExpFrobeniusPushforwardModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH N ⊤) ℓ).toIntLinearMap
  have hrK : ((r : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ ℓ] at h
    exact hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  rintro x ⟨n, hn⟩
  set z := e.symm x
  have hz : r ^ n • z = 0 := by rw [← map_nsmul, hn, map_zero]
  have hint : ∀ w : JH N ⊤, red (galEnd σ w) = Fr (red w) :=
    fun w => reductionQExpModL_gammaH_smul_of_isFrobeniusAt N ⊤ hℓN A hA hred σ hσ w
  have h1 : red (aeval (galEnd σ) P z) = 0 := by
    rw [aeval_intertwine red _ Fr hint]
    apply hkill r hrK n (red z)
    have hz2 : red (r ^ n • z) = red 0 := congrArg red hz
    rw [map_nsmul, map_zero] at hz2
    rw [AlgebraicCurve.Pic0.mem_torsion, natCast_zsmul]
    exact hz2
  have h2 : r ^ n • aeval (galEnd σ) P z = 0 := by
    rw [← LinearMap.map_smul_of_tower, hz, map_zero]
  have h3 : aeval (galEnd σ) P z = 0 :=
    eq_zero_of_reductionQExpModL_gammaH_eq_zero_of_nsmul_eq_zero N ⊤ hℓN A hA hred (r ^ n)
      (fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp (hℓ.dvd_of_dvd_pow h)).symm) _ h2 h1
  have hgalE : ∀ w : JH N ⊤, e (galEnd σ w) = galEnd σ (e w) := fun w => hgal σ w
  have := aeval_intertwine e.toAddMonoidHom (galEnd σ) (galEnd σ) hgalE P z
  simp only [AddEquiv.coe_toAddMonoidHom, h3, map_zero, z, AddEquiv.apply_symm_apply] at this
  exact this.symm


/-- The `r`-power torsion of an abelian group. -/
def rTors (J : Type*) [AddCommGroup J] (r : ℕ) : AddSubgroup J where
  carrier := {x | ∃ n : ℕ, r ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_comm, mul_smul, hm, smul_zero, zero_add, mul_comm, mul_smul, hn, smul_zero]
  neg_mem' := by
    rintro a ⟨n, hn⟩; exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

/-- An additive endomorphism that commutes with `ℕ`-scaling restricted to the `r`-power torsion. -/
def restrictTors {J : Type*} [AddCommGroup J] (r : ℕ) (f : Module.End ℤ J) : Module.End ℤ (rTors J r) where
  toFun x := ⟨f x.1, by obtain ⟨n, hn⟩ := x.2; exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩⟩
  map_add' a b := Subtype.ext (map_add f a.1 b.1)
  map_smul' c a := Subtype.ext (map_zsmul f c a.1)

theorem restrictTors_coe {J : Type*} [AddCommGroup J] (r : ℕ) (f : Module.End ℤ J) (x : rTors J r) :
    ((restrictTors r f x : rTors J r) : J) = f x.1 := rfl

/-- The Hecke operator `T_ℓ` on `J₀(N)` as a `ℤ`-linear endomorphism. -/
noncomputable def heckeEnd (N : ℕ) [NeZero N] (ℓ : Nat.Primes) : Module.End ℤ (JZero N) :=
  letI := heckeModuleBar N
  (DistribSMul.toAddMonoidHom (JZero N) (heckeGen ℓ)).toIntLinearMap

/-- **Eichler–Shimura and Weil kill `T_ℓ` by `realPoly P ℓ` on the `r`-power torsion of `J₀(N)`.** -/
theorem realPoly_kills_jZero (N : ℕ) [NeZero N] {ℓ r : ℕ} (hℓ : ℓ.Prime) (hr : r.Prime)
    (hℓNr : ¬ ℓ ∣ N * r) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime ℓ)
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ ℓ) (P : ℤ[X])
    (hP : ∀ x : JZero N, (∃ n : ℕ, r ^ n • x = 0) → aeval (galEnd σ) P x = 0) :
    ∀ x : JZero N, (∃ n : ℕ, r ^ n • x = 0) →
      aeval (heckeEnd N ⟨ℓ, hℓ⟩) (RH.FLTRamanujan.realPoly P ℓ) x = 0 := by
  letI := heckeModuleBar N
  haveI := smulCommClass_JZero_of_heckeOperatorsCommuteBar N (heckeOperatorsCommuteBar N)
  have hFQ := frobeniusQuadratic_JZero N r (heckeOperatorsCommuteBar N) inferInstance
  set σG := restrictTors r (galEnd (J := JZero N) σ)
  set TG := restrictTors r (heckeEnd N ⟨ℓ, hℓ⟩)
  have hsurj : Function.Surjective σG := by
    rintro ⟨y, n, hn⟩
    refine ⟨⟨σ⁻¹ • y, n, ?_⟩, Subtype.ext ?_⟩
    · rw [smul_comm, hn]; exact smul_zero (A := JZero N) σ⁻¹
    · show σ • σ⁻¹ • y = y; exact smul_inv_smul σ y
  have hES : ∀ x : rTors (JZero N) r, σG (σG x) - TG (σG x) + ℓ • x = 0 := by
    intro x; apply Subtype.ext
    have := hFQ ℓ hℓ hℓNr A hA σ hσ x x.2
    simpa [σG, TG, restrictTors_coe, galEnd, heckeEnd] using this
  have hPG : ∀ x : rTors (JZero N) r, aeval σG P x = 0 := by
    intro x; apply Subtype.ext
    rw [show ((aeval σG P x : rTors (JZero N) r) : JZero N) = aeval (galEnd σ) P (x : JZero N) from
      aeval_intertwine (rTors (JZero N) r).subtype σG (galEnd σ) (fun _ => rfl) P x]
    exact hP x x.2
  have key := RH.FLTRamanujan.realPoly_aeval_eq_zero P ℓ σG TG hsurj hES hPG
  intro x hx
  have := aeval_intertwine (rTors (JZero N) r).subtype TG (heckeEnd N ⟨ℓ, hℓ⟩) (fun _ => rfl)
    (RH.FLTRamanujan.realPoly P ℓ) ⟨x, hx⟩
  rw [key, map_zero] at this
  exact this.symm


theorem eps_pow {Y L M : Type*} [AddCommGroup Y] [AddCommGroup L] [AddCommGroup M]
    (ε : Y ≃+ (L →+ M)) (a : Module.End ℤ Y) (c : Module.End ℤ L)
    (h : ∀ y x, ε (a y) x = ε y (c x)) (n : ℕ) (y : Y) (x : L) :
    ε ((a ^ n) y) x = ε y ((c ^ n) x) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, ih, h, pow_succ', Module.End.mul_apply]

theorem eps_aeval {Y L M : Type*} [AddCommGroup Y] [AddCommGroup L] [AddCommGroup M]
    (ε : Y ≃+ (L →+ M)) (a : Module.End ℤ Y) (c : Module.End ℤ L)
    (h : ∀ y x, ε (a y) x = ε y (c x)) (Q : ℤ[X]) (y : Y) (x : L) :
    ε (aeval a Q y) x = ε y (aeval c Q x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, AddMonoidHom.add_apply, hp, hq]
  | monomial n c' =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul,
      AddMonoidHom.smul_apply, eps_pow ε a c h]

/-- **From the toric part to the lattice.** If `Y ≃+ Hom(X_Σ, Kˣ)` intertwines `a` with the action of a matrix `B` on
the degree-zero lattice `X_Σ` (`K` algebraically closed, `r ≠ char K`), every integer polynomial killing `a` on the
`r`-power torsion of `Y` kills `B` on `X_Σ`. -/
theorem lattice_kill_of_toric {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Type*) [Field K] [IsAlgClosed K]
    (r : ℕ) (hr : 1 < r) (hrK : (r : K) ≠ 0) {Y : Type*} [AddCommGroup Y]
    (ε : Y ≃+ (characterLattice ι →+ Additive Kˣ)) (a : Module.End ℤ Y) (B : Matrix ι ι ℤ) {n : ℤ}
    (hB : HeckeRowSums B.transpose n)
    (hε : ∀ y x, ε (a y) x = ε y (heckeCharacterAction B.transpose hB x)) (R : ℤ[X])
    (hR : ∀ y : Y, (∃ m : ℕ, r ^ m • y = 0) → aeval a R y = 0) :
    ∀ D : ι → ℤ, ∑ i, D i = 0 → (aeval B R).mulVec D = 0 := by
  set C : Module.End ℤ (characterLattice ι) := heckeCharacterAction B.transpose hB
  have h0 : ∀ y : Y, (∃ m : ℕ, r ^ m • y = 0) → ∀ x, ε y (aeval C R x) = 0 := by
    intro y hy x
    rw [← eps_aeval ε a C hε R y x, hR y hy, map_zero, AddMonoidHom.zero_apply]
  have hcoe : ∀ x : characterLattice ι, ((C x : characterLattice ι) : ι → ℤ) = B.mulVec (x : ι → ℤ) := by
    intro x; funext j
    simp [C, heckeCharacterAction_coe, heckeDivisorAction_apply, Matrix.mulVec, dotProduct, mul_comm]
  intro D hD
  have hDmem : D ∈ characterLattice ι := mem_characterLattice.mpr hD
  set x : characterLattice ι := ⟨D, hDmem⟩
  have hE : ((aeval C R x : characterLattice ι) : ι → ℤ) = (aeval B R).mulVec D := by
    have h1 := aeval_intertwine (characterLattice ι).subtype.toAddMonoidHom C
      (Matrix.toLinAlgEquiv' (R := ℤ) (n := ι) B) (fun x => by simpa [Matrix.toLinAlgEquiv'_apply] using hcoe x) R x
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply] at h1
    simpa [Matrix.toLinAlgEquiv'_apply] using h1
  rw [← hE]
  by_contra hne
  obtain ⟨m, φ, hφ, hφE⟩ := RH.FLTRamanujan.exists_hom_ne_zero K r hr hrK _ hne
  set ψ : characterLattice ι →+ Additive Kˣ := φ.comp (characterLattice ι).subtype.toAddMonoidHom
  have hy : r ^ m • ε.symm ψ = 0 := by
    apply ε.injective
    rw [map_nsmul, AddEquiv.apply_symm_apply, map_zero]
    refine AddMonoidHom.ext fun x' => ?_
    exact congrArg (fun f : (ι → ℤ) →+ Additive Kˣ => f (x' : ι → ℤ)) hφ
  have := h0 (ε.symm ψ) ⟨m, hy⟩ x
  rw [AddEquiv.apply_symm_apply] at this
  exact hφE this


/-- The correspondence of one place is effective: every coefficient of `ψ_* φ^* [x]` is `≥ 0`. -/
theorem correspondence_single_nonneg {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [AlgebraicCurve.HasPrincipalDivisors K F'] (φ ψ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral) (x y : AlgebraicCurve.Place K F) :
    0 ≤ AlgebraicCurve.Divisor.correspondence φ ψ hφ hψ (Finsupp.single x 1) y := by
  rw [AlgebraicCurve.Divisor.correspondence_apply]
  unfold AlgebraicCurve.Divisor.pushforwardAlong AlgebraicCurve.Divisor.pullbackAlong
  simp only [AlgebraicCurve.Divisor.pullback_single, map_sum, AlgebraicCurve.Divisor.pushforward_single,
    Finsupp.coe_finset_sum, Finset.sum_apply]
  apply Finset.sum_nonneg; intro w _
  classical
  rw [Finsupp.single_apply]
  split_ifs <;> positivity


theorem exists_prime_ne (a b : ℕ) : ∃ r : ℕ, r.Prime ∧ r ≠ a ∧ r ≠ b := by
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max a b + 1)
  exact ⟨r, hrp, by omega, by omega⟩

/-- **Ramanujan for the supersingular Hecke family at every prime level, from the FLT tree.** For a prime `p` and a
valuation ring `A` of `ℚ̄` over `p` (residue field `κ`, supersingular places `Σ` of `X₀(1)` over `κ`): there are
matrices `T ℓ` on `Σ`, the `α_*β^*` correspondence of the level-`ℓ` degeneracy roof for every prime `ℓ ≠ p`, and weights
`w` = the place widths, such that for every prime `ℓ ≠ p` the half-step family with count `(T ℓ)ᵀ` and mass `1/w`
satisfies `HalfStepFamily.Ramanujan`. On the proof path: the Brandt side of the Brandt routes (sites, tower, the
Brandt–Banach door) at every level, where the record has it at the certified levels only. -/
theorem ramanujan_every_level (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime p) [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))] :
    ∃ (T : Nat.Primes → Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))
        ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℤ)
      (w : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℕ+),
      (∀ v, (w v : ℕ) = placeWidthChar p 1 v.1) ∧
      (∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ p →
          (haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
            ∀ [AlgebraicCurve.HasPrincipalDivisors (IsLocalRing.ResidueField A)
                (ModularCurve.charLDegeneracyRoof (IsLocalRing.ResidueField A) 1 ℓ)]
              (hαc : ModularCurve.HeckeAlphaCIntegral (IsLocalRing.ResidueField A) 1 ℓ)
              (hβc : ModularCurve.HeckeBetaCIntegral (IsLocalRing.ResidueField A) 1 ℓ)
              (y x : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))),
              T ℓ y x = AlgebraicCurve.Divisor.correspondence
                (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ)
                (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ) hαc hβc
                (Finsupp.single x.1 1) y.1)) ∧
      ∀ ℓ : Nat.Primes, (ℓ : ℕ) ≠ p →
        ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
          F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = T ℓ j i) ∧ (∀ i, F.mass i = 1 / ((w i : ℕ) : ℝ)) ∧
            F.Ramanujan := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hκ : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have hch : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  obtain ⟨s, hs, hsp, -⟩ := exists_prime_ne p p
  have : NeZero s := ⟨hs.ne_zero⟩
  have hsM : ¬ s ∣ 1 := hs.not_dvd_one
  have hpM : ¬ p ∣ 1 := hp.not_dvd_one
  have : Fintype ↥(ssPlaces p (1 * s) (IsLocalRing.ResidueField A)) :=
    (ssPlaces_finite p (1 * s) (IsLocalRing.ResidueField A)).fintype
  have hin : ∀ (N : ℕ) [NeZero N], HeckeInputsAll N := fun N _ ℓ => by
    have : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
    exact heckeInputsAlong_of_prime _ N ℓ
  obtain ⟨T₁, n₁, hcol₁, ε₁, T₂, n₂, hcol₂, ε₂, ab, w, wV, padj, hres, hlat, -, hε₂, -, -, -, -, -, hsym₂, -,
      hn₂, -, -, -, -, -, hcorr₂, -, -, -, -, -, -, hwV⟩ :=
    CerednikDrinfeld.exists_cartierAnchors_degeneracyDuality_jZero_ssPlaces_correspondence_arithFrobC_restrictAlong_placeWidthChar
      1 s p hs hp hsp hpM hsM (hin _) (heckeOperatorsCommuteBar _) (hin _) (heckeOperatorsCommuteBar _) A hA
  refine ⟨T₂, wV, hwV, fun ℓ hℓ => hcorr₂ ℓ hℓ, ?_⟩
  intro ℓ hℓ
  have hℓpr : (ℓ : ℕ).Prime := ℓ.2
  have hℓN : ¬ (ℓ : ℕ) ∣ 1 * p := by
    rw [one_mul]; intro h; exact hℓ ((Nat.prime_dvd_prime_iff_eq hℓpr hp).mp h)
  obtain ⟨r, hr, hrp, hrℓ⟩ := exists_prime_ne p ℓ
  have hℓNr : ¬ (ℓ : ℕ) ∣ 1 * p * r := by
    intro h
    rcases (Nat.Prime.dvd_mul hℓpr).mp h with h | h
    · exact hℓN h
    · exact hrℓ ((Nat.prime_dvd_prime_iff_eq hℓpr hr).mp h).symm
  obtain ⟨Aℓ, hAℓ, σ, hσ⟩ := ValuationSubring.exists_isFrobeniusAt_rat ℓ hℓpr
  obtain ⟨P, hPm, hroots, hPk⟩ := weil_jZero (1 * p) hℓpr hr hℓN hrℓ Aℓ hAℓ σ hσ
  have hRk := realPoly_kills_jZero (1 * p) hℓpr hr hℓNr Aℓ hAℓ σ hσ P hPk
  letI := heckeModuleBar (1 * p)
  let a : Module.End ℤ ↥(toricMonodromyPart (J := JZero (1 * p)) p (A.inertiaSubgroupIn ℚ)) :=
    (DistribSMul.toAddMonoidHom _ (heckeGen ℓ)).toIntLinearMap
  have hrK : ((r : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h; rw [CharP.cast_eq_zero_iff _ p] at h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  have hkillT := lattice_kill_of_toric (IsLocalRing.ResidueField A) r hr.one_lt hrK ε₂ a (T₂ ℓ) (hcol₂ ℓ)
    (fun y x => hε₂ ℓ y x) (RH.FLTRamanujan.realPoly P ℓ) (by
      rintro y ⟨m, hm⟩
      apply Subtype.ext
      have h1 := aeval_intertwine
        (toricMonodromyPart (J := JZero (1 * p)) p (A.inertiaSubgroupIn ℚ)).subtype.toAddMonoidHom a
        (heckeEnd (1 * p) ℓ) (fun _ => rfl) (RH.FLTRamanujan.realPoly P ℓ) y
      simp only [LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply] at h1
      rw [h1]
      exact hRk y ⟨m, by simpa using congrArg Subtype.val hm⟩)
  have hℓK : ((ℓ : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h; rw [CharP.cast_eq_zero_iff _ p] at h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq hp hℓpr).mp h).symm
  have : NeZero (ℓ : ℕ) := ⟨hℓpr.ne_zero⟩
  have : Fact (ℓ : ℕ).Prime := ⟨hℓpr⟩
  have : AlgebraicCurve.HasPrincipalDivisors (IsLocalRing.ResidueField A)
      (ModularCurve.charLDegeneracyRoof (IsLocalRing.ResidueField A) 1 ℓ) :=
    hasPrincipalDivisors_charLDegeneracyRoof _ 1 ℓ (by simp) hℓK
  have hT : ∀ i j, 0 ≤ T₂ ℓ i j := by
    intro i j
    rw [hcorr₂ ℓ hℓ (heckeAlphaCIntegral_unconditional _ 1 ℓ) (heckeBetaCIntegral_unconditional _ 1 ℓ) i j]
    exact correspondence_single_nonneg _ _ _ _ _ _
  have hsymm := hsym₂ ℓ hℓN
  have hcol : ∀ i, ∑ j, T₂ ℓ j i = ((ℓ : ℕ) : ℤ) + 1 := by
    intro i; have := hcol₂ ℓ i; rw [hn₂ ℓ hℓN] at this; simpa [Matrix.transpose_apply] using this
  refine ⟨RH.FLTRamanujan.familyOf ℓ (T₂ ℓ) hT wV hsymm hcol, rfl, ?_, fun i => rfl, ?_⟩
  · intro i j; simp [RH.FLTRamanujan.familyOf, Int.toNat_of_nonneg (hT j i)]
  · exact RH.FLTRamanujan.familyOf_ramanujan ℓ (T₂ ℓ) hT wV hsymm hcol hℓpr.pos P hPm hroots hkillT


/-- An eigenvector of a half-step family's count on the mass-zero vectors has eigenvalue of square at most `4q` when the
family satisfies `Ramanujan`. -/
theorem lam_sq_le_of_ramanujan {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hram : F.Ramanujan)
    (v : ι → ℝ) (lam : ℝ) (hv : ∀ a, ∑ b, (F.count a b : ℝ) * v b = lam * v a)
    (hperp : ∑ a, F.mass a * v a = 0) (hne : v ≠ 0) : lam ^ 2 ≤ 4 * F.q := by
  have h := hram v hperp
  simp only [hv, mul_pow] at h
  have hpos : 0 < ∑ a, F.mass a * v a ^ 2 := by
    obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    exact Finset.sum_pos' (fun b _ => mul_nonneg (F.mass_pos b).le (sq_nonneg _))
      ⟨a, Finset.mem_univ _, mul_pos (F.mass_pos a) (by positivity)⟩
  have h2 : lam ^ 2 * ∑ a, F.mass a * v a ^ 2 ≤ 4 * F.q * ∑ a, F.mass a * v a ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ a, lam ^ 2 * (F.mass a * v a ^ 2) = ∑ a, F.mass a * (lam ^ 2 * v a ^ 2) :=
          Finset.sum_congr rfl fun a _ => by ring
      _ ≤ _ := h
  exact le_of_mul_le_mul_right h2 hpos

/-- The supersingular `ℓ`-correspondence matrix at level `p`: entry `(y, x)` is the coefficient of `y` in the
`α_*β^*` correspondence of the degeneracy roof applied to `[x]`, over the residue field `κ` of `A`. -/
noncomputable def ssCorr (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)] (ℓ : Nat.Primes) (hℓ : (ℓ : ℕ) ≠ p) :
    Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℤ :=
  haveI : NeZero (ℓ : ℕ) := ⟨ℓ.2.ne_zero⟩
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  haveI : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  haveI := hasPrincipalDivisors_charLDegeneracyRoof (IsLocalRing.ResidueField A) 1 ℓ (by simp) (by
    intro h; rw [CharP.cast_eq_zero_iff _ p] at h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq hp ℓ.2).mp h).symm)
  Matrix.of fun y x => AlgebraicCurve.Divisor.correspondence
    (ModularCurve.heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ) (ModularCurve.heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ)
    (heckeAlphaCIntegral_unconditional _ 1 ℓ) (heckeBetaCIntegral_unconditional _ 1 ℓ) (Finsupp.single x.1 1) y.1

/-- **Door: the Brandt sites at every odd prime level, Ramanujan from the FLT tree.** For odd primes `p k`, valuation
rings `A k` over them, eigenvectors `v k i` (mass-zero for the place widths) of the transposed supersingular
`2`-correspondence with eigenvalues `lam k i`, and the Lee–Yang site products of `lam k i / √2` converging to `Ξ` on
the line: RH. On the proof path: the Brandt-sites route (`RH.BrandtSites.rh_of_brandtCert_sites`) with its
certified levels replaced by every odd prime level; its open input is `hconv`, as there. -/
theorem rh_of_flt_sites (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp2 : ∀ k, p k ≠ 2)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ)
    (v : ∀ k, ℕ → ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k))) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, ∀ a, ∑ b, (ssCorr (p k) (hp k) (A k) (hA k) ⟨2, Nat.prime_two⟩ (hp2 k).symm b a : ℝ) *
      v k i b = lam k i * v k i a)
    (hperp : ∀ k, ∀ i ∈ F k, ∑ a, v k i a / (placeWidthChar (p k) 1 a.1 : ℝ) = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * RH.ConnectLeeYang.siteProd (F k) (fun i => lam k i / Real.sqrt 2)
        (Complex.exp (Complex.I * (σ k : ℂ) * t))) RH.ConnectLeeYang.xiLine Filter.atTop) :
    RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_of_siteProd_approximants F (fun k i => lam k i / Real.sqrt 2) ?_ σ hσ C hC hconv
  intro k i hi
  obtain ⟨T, w, hw, hcorr, hfam⟩ := ramanujan_every_level (p k) (hp k) (A k) (hA k)
  obtain ⟨Fm, hq, hcount, hmass, hram⟩ := hfam ⟨2, Nat.prime_two⟩ (hp2 k).symm
  have hT : ∀ y x, T ⟨2, Nat.prime_two⟩ y x = ssCorr (p k) (hp k) (A k) (hA k) ⟨2, Nat.prime_two⟩ (hp2 k).symm y x := by
    intro y x
    have : CharP (IsLocalRing.ResidueField (A k)) (p k) :=
      ValuationSubring.charP_residueField_of_liesOverPrime_def (hp k) (hA k)
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : ((2 : ℕ) : IsLocalRing.ResidueField (A k)) ≠ 0 := by
      intro h; rw [CharP.cast_eq_zero_iff _ (p k)] at h
      exact hp2 k ((Nat.prime_dvd_prime_iff_eq (hp k) Nat.prime_two).mp h)
    have := hasPrincipalDivisors_charLDegeneracyRoof (IsLocalRing.ResidueField (A k)) 1 2 (by simp) h2
    unfold ssCorr
    exact hcorr ⟨2, Nat.prime_two⟩ (hp2 k).symm (heckeAlphaCIntegral_unconditional _ 1 2)
      (heckeBetaCIntegral_unconditional _ 1 2) y x
  have hl := lam_sq_le_of_ramanujan Fm hram (v k i) (lam k i)
    (fun a => by
      rw [← hv k i hi a]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ((Fm.count a b : ℕ) : ℝ) = ((Fm.count a b : ℤ) : ℝ) by push_cast; rfl, hcount, hT])
    (by rw [← hperp k i hi]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmass, hw]; ring)
    (hne k i hi)
  rw [hq] at hl
  have h8 : lam k i ^ 2 ≤ 8 := by norm_num at hl; linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hs]; linarith

end RH.FLTRamanujan.Levels
