-- VENDORED from intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean@ef42afd33 (whole file; commit ef42afd33, plans 2026-11-19/flt ramanujan: FLTRamanujanLevels): the module laid out at Gate A as Plans.Nov19.FLTRamanujanLevels, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.Nov19.RamanujanFromWeil
import Vendor.Nov16.BrandtRamanujanFLT
import Vendor.Nov19.FLTWidthInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Vendor.Nov19.FLTWidthInputs.ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Vendor.Nov19.FLTWidthInputs.ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Vendor.Nov19.FLTWidthInputs.ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import Vendor.Nov19.FLTWidthInputs.AlgebraicCurve_Divisor_correspondence_single
import Theorems.Thm_RH_ConnectLeeYang_rh_of_siteProd_approximants
import Theorems.Thm_RH_VitaliLeeYang_rh_of_siteProd_approximants_vitali
import Definitions.Def_U64_AlgebraicCurve_Divisor_correspondence_single
import Definitions.Def_U64_ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof
import Definitions.Def_U64_ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime
import Definitions.Def_U64_ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime
import Definitions.Def_U64_RamanujanFromWeil

set_option maxHeartbeats 4000000

/-!
# Ramanujan at every prime level from the FLT tree, and the Brandt sites at every odd prime level (2026-11-19)

The FLT theorems enter as hypotheses, each a proposition `RHIntake.FLTInputs.<Stem>` stating one FLT theorem (Prove2me,
Proved at Mathlib `0df444a`): fifteen from `plans_2026-11-16/brandt_ramanujan/FLTInputs/` (its `mk_inputs.py`), five from
this folder's `FLTWidthInputs/` (`mk_width_inputs.py`), whose one definition not yet under `Vendor/FLT` is
`FLTDefs/Def_ModularCurve_PlaceWidthChar.lean`. Built by `build_inputs.sh`, then `sh test_inputs.sh FLTRamanujanLevels`.
The Weil polynomial on `J₀(p)`, Eichler–Shimura and the toric part come through `RHIntake.BrandtRamanujan`
(`weil_jZero_of_flt`, `aeval_normPoly_eq_zero_of_torsion`, `aeval_eq_zero_on_lattice`, `norm_le_of_aeval_normPoly_eq_zero`);
the half-step family through `RamanujanFromWeil.lean` (`familyOf`, `familyOf_kill`, `ramanujan_of_aeval`).

* `ssHeckeMatrixC_apply`: the supersingular Hecke matrix is the `β^*α_*` correspondence on points.
* `ssHeckeMatrixC_balance`: weighted by the place widths it is symmetric (FLT's two width statements).
* `ramanujan_every_level`: for every prime `p` and every prime `ℓ ≠ p`, the half-step family with count the transposed
  supersingular Hecke matrix and mass `1/placeWidthChar` satisfies `HalfStepFamily.Ramanujan`.
* `flt_site_sq_le_four`: the site bound `(λ/√2)² ≤ 4` at every odd prime level.
* `rh_of_flt_sites`: the Brandt-sites door at every odd prime level, its open input `hconv`.
* `rh_of_flt_sites_vitali`: the same by Vitali, its open inputs `hbd` and `hseg`.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1600000

open ModularCurve CerednikDrinfeld Polynomial
open scoped Matrix

namespace RH.FLTRamanujan.Levels

/-- If `Bx` acts on the character lattice as `B` does on its vectors, then so does every integer polynomial in it. On the
proof path: it reads the toric kill `R(Bx) = 0` as `R(B) D = 0` for every degree-zero vector `D`. -/
theorem coe_aeval_lattice_vendored {S : Type*} [Fintype S] [DecidableEq S] (B : Matrix S S ℤ)
    (Bx : Module.End ℤ (characterLattice S)) (hBx : ∀ x, (Bx x : S → ℤ) = B *ᵥ (x : S → ℤ))
    (R : ℤ[X]) (x : characterLattice S) :
    ((aeval Bx R x : characterLattice S) : S → ℤ) = aeval B R *ᵥ (x : S → ℤ) := by
  have hpow : ∀ (k : ℕ) (y : characterLattice S),
      (((Bx ^ k) y : characterLattice S) : S → ℤ) = (B ^ k) *ᵥ (y : S → ℤ) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, Module.End.mul_apply, ih, hBx, pow_succ, Matrix.mulVec_mulVec]
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hp, hq, Matrix.add_mulVec]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, Submodule.coe_smul, hpow,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec]

/-- A real root of an integer polynomial is a complex root. -/
theorem aeval_ofReal_eq_zero_vendored (R : ℤ[X]) (μ : ℝ) (hμ : (R.map (Int.castRingHom ℝ)).IsRoot μ) :
    aeval (μ : ℂ) R = 0 := by
  have : (Int.castRingHom ℂ) = (Complex.ofRealHom).comp (Int.castRingHom ℝ) := RingHom.ext_int _ _
  rw [aeval_def, algebraMap_int_eq, eval₂_eq_eval_map, this, ← Polynomial.map_map, ← Complex.ofRealHom_eq_coe,
    eval_map, eval₂_at_apply, IsRoot.def.mp hμ, map_zero]

/-- If `P ∈ ℤ[X]` has every complex root of norm `√q` and its norm polynomial `normPoly q P` kills a half-step family's
count matrix on the mass-zero vectors, the family satisfies `HalfStepFamily.Ramanujan`. On the proof path: the step
from the toric kill of FLT's Weil and Eichler–Shimura into ym's family. -/
theorem ramanujan_of_normPoly_vendored {ι : Type*} [Fintype ι] [DecidableEq ι] (F : YangMills.HalfStepFamily ι)
    (P : ℤ[X]) (hq : 0 < F.q)
    (hroots : ∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt F.q)
    (hkill : ∀ u : ι → ℝ, ∑ i, F.mass i * u i = 0 →
      aeval (Matrix.of fun i j => (F.count i j : ℝ))
        ((RHIntake.BrandtRamanujan.normPoly F.q P).map (Int.castRingHom ℝ)) *ᵥ u = 0) :
    F.Ramanujan := by
  intro u hu
  refine RH.FLTRamanujan.ramanujan_of_aeval_vendored F.q F.count F.mass F.mass_pos F.balance _ ?_ hkill u hu
  intro μ hμ
  have hb := RHIntake.BrandtRamanujan.norm_le_of_aeval_normPoly_eq_zero_vendored F.q hq P hroots μ
    (aeval_ofReal_eq_zero_vendored _ μ hμ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hb
  have hs : Real.sqrt (F.q : ℝ) ^ 2 = F.q := Real.sq_sqrt (by positivity)
  nlinarith [abs_nonneg μ, sq_abs μ, Real.sqrt_nonneg (F.q : ℝ)]

open RHIntake.FLTInputs in
/-- The supersingular Hecke matrix at level `N` is the `β^*α_*` correspondence on points: entry `(y, x)` is the
coefficient of `y` in the correspondence `(heckeBetaC, heckeAlphaC)` applied to `[x]`, given FLT's correspondence on a
point. On the proof path: it lets FLT's width statements, stated for correspondences, act on the matrix of the toric
part. -/
theorem ssHeckeMatrixC_apply_vendored (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (p : ℕ) {K : Type} [Field K] [DecidableEq K] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K N ℓ)]
    (hα : (heckeAlphaC K N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (y x : ↥(ssPlaces p N K)) :
    ssHeckeMatrixC p K N ℓ hα hβ y x =
      AlgebraicCurve.Divisor.correspondence (heckeBetaC K N ℓ) (heckeAlphaC K N ℓ) hβ hα
        (Finsupp.single x.1 1) y.1 := by
  classical
  rw [hCorr, Finsupp.finsetSum_apply]
  simp only [ssHeckeMatrixC, Matrix.of_apply, one_mul, Finsupp.single_apply]
  rw [finsum_eq_sum_of_support_subset _ (s := AlgebraicCurve.Place.fiberAlong (heckeBetaC K N ℓ) hβ x.1)]
  · refine Finset.sum_congr rfl fun W hW => ?_
    rw [AlgebraicCurve.Place.mem_fiberAlong] at hW
    simp only [hW, true_and]
  · intro W hW
    rw [Function.mem_support] at hW
    rw [Finset.mem_coe, AlgebraicCurve.Place.mem_fiberAlong]
    by_contra h
    exact hW (if_neg fun h' => h h'.1)

open RHIntake.FLTInputs in
/-- Weighted by the place widths, the supersingular Hecke matrix at level one is symmetric:
`w(y) B(y, x) = w(x) B(x, y)`, given FLT's correspondence on a point and its two width statements (the width-weighted
symmetry of the `α_*β^*` correspondence, and the width-weighted exchange of its two legs). On the proof path: the
`balance` field of the half-step family. -/
theorem ssHeckeMatrixC_balance_vendored (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [CharP K p] [IsAlgClosed K] [DecidableEq K]
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime) (hℓp : ℓ ≠ p)
    [AlgebraicCurve.HasPrincipalDivisors K ↥(charLDegeneracyRoof K 1 ℓ)]
    (hα : (heckeAlphaC K 1 ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K 1 ℓ).toRingHom.IsIntegral)
    (y x : ↥(ssPlaces p 1 K)) :
    (placeWidthChar p 1 y.1 : ℤ) * ssHeckeMatrixC p K 1 ℓ hα hβ y x =
      (placeWidthChar p 1 x.1 : ℤ) * ssHeckeMatrixC p K 1 ℓ hα hβ x y := by
  have hp1 : ¬ p ∣ 1 := (Fact.out : p.Prime).not_dvd_one
  have hℓ1 : ¬ ℓ ∣ 1 := hℓ.not_dvd_one
  rw [ssHeckeMatrixC_apply_vendored hCorr, ssHeckeMatrixC_apply_vendored hCorr,
    hWexch 1 ℓ p hℓ hℓp hp1 hℓ1 hα hβ x.1 y.1, hWexch 1 ℓ p hℓ hℓp hp1 hℓ1 hα hβ y.1 x.1]
  exact hWcomm 1 ℓ p hℓ hℓp hp1 hℓ1 hα hβ x.1 y.1

/-- The entries of the supersingular Hecke matrix are nonnegative. -/
theorem ssHeckeMatrixC_nonneg_vendored (p : ℕ) {K : Type} [Field K] [DecidableEq K] (N ℓ : ℕ) [NeZero N] [NeZero ℓ]
    (hα : (heckeAlphaC K N ℓ).toRingHom.IsIntegral) (hβ : (heckeBetaC K N ℓ).toRingHom.IsIntegral)
    (y x : ↥(ssPlaces p N K)) : 0 ≤ ssHeckeMatrixC p K N ℓ hα hβ y x := by
  simp only [ssHeckeMatrixC, Matrix.of_apply]
  exact finsum_nonneg fun W => by split_ifs <;> positivity

open RHIntake.FLTInputs in
/-- **Ramanujan for the supersingular Hecke family at every prime level, from the FLT tree.** For a prime `p` and a
valuation ring `A` of `ℚ̄` over `p` (residue field `κ`, supersingular places `Σ` of `X₀(1)` over `κ`), and every prime
`ℓ ≠ p`: the half-step family on `Σ` with count the transposed supersingular Hecke matrix `B(ℓ)` and mass
`1/placeWidthChar` satisfies `HalfStepFamily.Ramanujan`, given twenty statements of the FLT tree as hypotheses (the
toric part of `J₀(p)` at `p`; Hecke commutativity, Galois–Hecke commutation and Eichler–Shimura on `J₀(p)`; the Weil
polynomial of `X₀(p)` mod `ℓ` with its reduction and the field of `X₀(p)`; a Frobenius over each prime; algebraically
closed residue fields; Kronecker's congruence; the two degeneracy maps integral; the correspondence on a point, the two
width statements, positive widths, principal divisors on the degeneracy curve). On the proof path: the Brandt side of
the Brandt routes (sites, tower, the Brandt–Banach door) at every level, where the record has it at the certified
levels only. -/
theorem ramanujan_every_level_vendored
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
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime) (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (ℓ : Nat.Primes) (hℓp : (ℓ : ℕ) ≠ p) [NeZero (ℓ : ℕ)]
    (hαc : (heckeAlphaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral)
    (hβc : (heckeBetaC (IsLocalRing.ResidueField A) 1 ℓ).toRingHom.IsIntegral) :
    ∃ F : YangMills.HalfStepFamily ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)),
      F.q = ℓ ∧ (∀ i j, (F.count i j : ℤ) = ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc j i) ∧
      (∀ i, F.mass i = 1 / (placeWidthChar p 1 i.1 : ℝ)) ∧ F.Ramanujan := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hℓ : (ℓ : ℕ).Prime := ℓ.2
  have : Fact (ℓ : ℕ).Prime := ⟨hℓ⟩
  have hℓp' : ¬ (ℓ : ℕ) ∣ p := fun h => hℓp ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp h)
  have : CharP (IsLocalRing.ResidueField A) p := ValuationSubring.charP_residueField_of_liesOverPrime_def hp hA
  have : IsAlgClosed (IsLocalRing.ResidueField A) := hAlgCl A
  -- an auxiliary prime `r` outside `{p, ℓ}`
  obtain ⟨r, hr1, hr⟩ := Nat.exists_infinite_primes (p + ℓ + 1)
  have : Fact r.Prime := ⟨hr⟩
  have hrℓ : r ≠ ℓ := by omega
  have hrp : r ≠ p := by omega
  -- the supersingular Hecke matrix `B = B(ℓ)` and its column sums, from the toric part of `J₀(p)` at `p`
  have hlegs : ∀ (m : ℕ) [NeZero m], (heckeAlphaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral ∧
      (heckeBetaC (IsLocalRing.ResidueField A) 1 m).toRingHom.IsIntegral :=
    fun m _ => ⟨hα (IsLocalRing.ResidueField A) 1 m, hβ (IsLocalRing.ResidueField A) 1 m⟩
  obtain ⟨data⟩ := ModularCurve.nonempty_modularPolynomialData p
  have hKr' := hKr p data
  let := heckeModuleBar p
  obtain ⟨n, hcol, ε, hε, hn⟩ := hToric p 1 p (one_mul p).symm hp.not_dvd_one A hA data hKr' hlegs
  set B : Matrix ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) ℤ :=
    ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 ℓ hαc hβc with hBdef
  have hfam : ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ = B := by
    simp only [ssHeckeFamilyC]
    rw [if_neg hℓp]
  have hcol' : ∀ i, ∑ j, B j i = (ℓ : ℤ) + 1 := by
    intro i
    have h := hcol ℓ i
    rw [hn ℓ hℓp', hfam] at h
    simpa only [Matrix.transpose_apply] using h
  let Bx := heckeCharacterAction (ssHeckeFamilyC p (IsLocalRing.ResidueField A) 1 data hKr' hlegs ℓ).transpose
    (hcol ℓ)
  have hBx : ∀ x, (Bx x : _ → ℤ) = B *ᵥ (x : _ → ℤ) := by
    intro x
    funext j
    rw [heckeCharacterAction_coe, heckeDivisorAction_apply, hfam]
    simp only [Matrix.transpose_apply, Matrix.mulVec, dotProduct]
  -- `J₀(p)`, `T_ℓ`, the toric part inside it
  let T : JZero p →+ JZero p := (heckeOperatorBar p ℓ).toAddMonoidHom
  let Tor := toricMonodromyPart (J := JZero p) p (A.inertiaSubgroupIn ℚ)
  let ι : Tor →+ JZero p := Tor.subtype.toAddMonoidHom
  have hι : Function.Injective ι := Subtype.val_injective
  let Tℓ : Tor →+ Tor := DistribSMul.toAddMonoidHom Tor (heckeGen ℓ)
  have hTℓ : ∀ y, ι (Tℓ y) = T (ι y) := fun y =>
    heckeModuleBar_heckeGen_smul (hComm p) ℓ (y : JZero p)
  have hε' : ∀ y x, ε (Tℓ y) x = ε y (Bx x) := fun y x => hε ℓ y x
  -- `κˣ` has elements of every order `r ^ n`
  have hG : ∀ m : ℕ, ∃ ζ : (IsLocalRing.ResidueField A)ˣ, IsPrimitiveRoot ζ (r ^ m) := by
    intro m
    have : NeZero ((r : ℕ) : IsLocalRing.ResidueField A) :=
      ⟨(CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) p r).not.mpr
        fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (IsLocalRing.ResidueField A) (r ^ m)
    exact ⟨(hζ.isUnit (pow_pos hr.pos m).ne').unit, IsPrimitiveRoot.coe_units_iff.mp hζ⟩
  -- a Frobenius at `ℓ`, and Eichler–Shimura on the `r`-power torsion
  obtain ⟨A', σ, hA', hσ⟩ := hFrob ℓ
  set σJ : JZero p ≃+ JZero p := DistribMulAction.toAddEquiv (JZero p) σ
  have hndvd : ¬ (ℓ : ℕ) ∣ p * r := fun h => (hℓ.dvd_mul.mp h).elim hℓp'
    fun h => hrℓ ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp h).symm
  have hESr : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 → σJ (σJ z) - T (σJ z) + (ℓ : ℕ) • z = 0 := by
    intro m z hz
    have h := hES p r (hComm p) (hSMul p (hComm p)) ℓ hℓ hndvd A' hA' σ hσ z ⟨m, hz⟩
    have e : (heckeOperatorBar p ℓ) (σ • z) = heckeGen ℓ • (σ • z) :=
      (heckeModuleBar_heckeGen_smul (hComm p) ℓ (σ • z)).symm
    show σ • σ • z - heckeOperatorBar p ℓ (σ • z) + (ℓ : ℕ) • z = 0
    rw [e]
    exact h
  -- the Weil polynomial of `X₀(p)` mod `ℓ`, on the `r`-power torsion of `J₀(p)`
  obtain ⟨P, hroots, hW0⟩ :=
    RHIntake.BrandtRamanujan.weil_jZero_of_flt_vendored hWeil hRedSmul hRedInj hRedIn hField hAlgCl p hℓ hℓp' hr hrℓ A' hA' σ hσ
  have hW : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
      aeval (σJ : JZero p →+ JZero p).toIntLinearMap P z = 0 := hW0
  -- the norm polynomial kills `B` on the degree-zero vectors
  have hR : ∀ (m : ℕ) (z : JZero p), (r ^ m) • z = 0 →
      aeval T.toIntLinearMap (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) z = 0 :=
    fun m z hz => RHIntake.BrandtRamanujan.aeval_normPoly_eq_zero_of_torsion_vendored (ℓ : ℕ) P (r ^ m) σJ T (hESr m) (hW m) z hz
  have hX := RHIntake.BrandtRamanujan.aeval_eq_zero_on_lattice_vendored (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) r
    hr.two_le T hR ι hι Tℓ hTℓ hG ε Bx hε'
  have hkillB : ∀ D : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℤ, ∑ i, D i = 0 →
      aeval B (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) *ᵥ D = 0 := by
    intro D hD
    have h := coe_aeval_lattice_vendored B Bx hBx (RHIntake.BrandtRamanujan.normPoly (ℓ : ℕ) P) ⟨D, mem_characterLattice.mpr hD⟩
    rw [hX] at h
    exact h.symm
  -- widths, principal divisors on the degeneracy curve, balance
  let w : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℕ+ := fun i => ⟨placeWidthChar p 1 i.1, hWpos hp.not_dvd_one i.2⟩
  have hℓκ : ((ℓ : ℕ) : IsLocalRing.ResidueField A) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff _ p] at h
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp h).symm
  have := hPD (IsLocalRing.ResidueField A) 1 ℓ (by simp) hℓκ
  have hsymm : ∀ i j, (w i : ℤ) * B i j = (w j : ℤ) * B j i := fun i j =>
    ssHeckeMatrixC_balance_vendored hCorr hWcomm hWexch p ℓ hℓ hℓp hαc hβc i j
  have hT : ∀ i j, 0 ≤ B i j := fun i j => ssHeckeMatrixC_nonneg_vendored p 1 ℓ hαc hβc i j
  refine ⟨RH.FLTRamanujan.familyOf ℓ B hT w hsymm hcol', rfl, fun i j => ?_, fun i => rfl, ?_⟩
  · show (((B j i).toNat : ℕ) : ℤ) = B j i
    exact Int.toNat_of_nonneg (hT j i)
  · exact ramanujan_of_normPoly_vendored _ P hℓ.pos hroots
      (RH.FLTRamanujan.familyOf_kill_vendored ℓ B hT w hsymm hcol' _ hkillB)

/-- An eigenvector `v ≠ 0`, mass-orthogonal to the constants, of a Ramanujan half-step family's count matrix has
eigenvalue `λ` with `λ² ≤ 4q`. On the proof path: the site bound `λ²/2 ≤ 4` at `q = 2`. -/
theorem lam_sq_le_of_ramanujan_vendored {ι : Type*} [Fintype ι] (F : YangMills.HalfStepFamily ι) (hram : F.Ramanujan)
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

open RHIntake.FLTInputs in
/-- **The site bound at an odd prime level, from the FLT tree.** For an odd prime `p`, a valuation ring `A` over it, and
an eigenvector `v ≠ 0` (mass-zero for the place widths) of the transposed supersingular Hecke matrix `B(2)` with
eigenvalue `λ`: `(λ/√2)² ≤ 4`, given the twenty FLT statements of `ramanujan_every_level` as hypotheses. On the proof
path: the site hypothesis `c² ≤ 4` of the Lee–Yang site-product doors, at every odd prime level. -/
theorem flt_site_sq_le_four_vendored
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
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p)
    [DecidableEq (IsLocalRing.ResidueField A)]
    [Fintype ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    [DecidableEq ↥(ssPlaces p 1 (IsLocalRing.ResidueField A))]
    (v : ↥(ssPlaces p 1 (IsLocalRing.ResidueField A)) → ℝ) (lam : ℝ)
    (hv : ∀ a, ∑ b, (ssHeckeMatrixC p (IsLocalRing.ResidueField A) 1 2 (hα _ 1 2) (hβ _ 1 2) b a : ℝ) * v b =
      lam * v a)
    (hperp : ∑ a, v a / (placeWidthChar p 1 a.1 : ℝ) = 0) (hne : v ≠ 0) :
    (lam / Real.sqrt 2) ^ 2 ≤ 4 := by
  obtain ⟨Fm, hq, hcount, hmass, hram⟩ := ramanujan_every_level_vendored hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn
    hField hFrob hAlgCl hKr hα hβ hCorr hWcomm hWexch hWpos hPD p hp A hA ⟨2, Nat.prime_two⟩
    hp2.symm (hα _ 1 2) (hβ _ 1 2)
  have hl := lam_sq_le_of_ramanujan_vendored Fm hram v lam
    (fun a => by
      rw [← hv a]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [show ((Fm.count a b : ℕ) : ℝ) = ((Fm.count a b : ℤ) : ℝ) by push_cast; rfl, hcount])
    (by rw [← hperp]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [hmass]; ring)
    hne
  rw [hq] at hl
  have h8 : lam ^ 2 ≤ 8 := by norm_num at hl; linarith
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, hs]; linarith

open RHIntake.FLTInputs in
/-- **Door: the Brandt sites at every odd prime level, Ramanujan from the FLT tree.** For odd primes `p k`, valuation
rings `A k` over them, eigenvectors `v k i` (mass-zero for the place widths) of the transposed supersingular Hecke
matrix `B(2)` at level `p k` with eigenvalues `lam k i`, and the Lee–Yang site products of `lam k i / √2` converging to
`Ξ` on the line: RH, given the twenty FLT statements of `ramanujan_every_level` as hypotheses. On the proof path: the
Brandt-sites route (`RH.BrandtSites.rh_of_brandtCert_sites`) with its certified levels replaced by every odd prime
level; its open input is `hconv`, as there. -/
theorem rh_of_flt_sites_vendored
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
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp2 : ∀ k, p k ≠ 2)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ)
    (v : ∀ k, ℕ → ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k))) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, ∀ a, ∑ b, (ssHeckeMatrixC (p k) (IsLocalRing.ResidueField (A k)) 1 2
      (hα _ 1 2) (hβ _ 1 2) b a : ℝ) * v k i b = lam k i * v k i a)
    (hperp : ∀ k, ∀ i ∈ F k, ∑ a, v k i a / (placeWidthChar (p k) 1 a.1 : ℝ) = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * RH.ConnectLeeYang.siteProd (F k) (fun i => lam k i / Real.sqrt 2)
        (Complex.exp (Complex.I * (σ k : ℂ) * t))) RH.ConnectLeeYang.xiLine Filter.atTop) :
    RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_of_siteProd_approximants F (fun k i => lam k i / Real.sqrt 2) ?_ σ hσ C hC hconv
  intro k i hi
  exact flt_site_sq_le_four_vendored hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKr hα hβ hCorr
    hWcomm hWexch hWpos hPD (p k) (hp k) (hp2 k) (A k) (hA k) (v k i) (lam k i) (hv k i hi) (hperp k i hi) (hne k i hi)

open RHIntake.FLTInputs in
/-- **Door: the Brandt sites at every odd prime level, by Vitali.** As `rh_of_flt_sites`, with the locally uniform
convergence replaced by `hbd` (the site products bounded near each point, eventually) and `hseg` (their convergence to
`Ξ` on one segment `(a, b)` of the line). On the proof path: the Brandt-sites route by Vitali
(`RH.BrandtSites.rh_of_brandtCert_sites_vitali`) with its certified levels replaced by every odd prime level; its open
inputs are `hbd` and `hseg`, as there. -/
theorem rh_of_flt_sites_vitali_vendored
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
    (hKr : ModularCurve_kroneckerCongruence)
    (hα : ModularCurve_heckeAlphaCIntegral_unconditional.{0})
    (hβ : ModularCurve_heckeBetaCIntegral_unconditional.{0})
    (hCorr : AlgebraicCurve_Divisor_correspondence_single.{0, 0, 0})
    (hWcomm : ModularCurve_placeWidthChar_mul_correspondence_heckeAlphaC_heckeBetaC_single_comm_of_prime.{0})
    (hWexch : ModularCurve_placeWidthChar_mul_correspondence_heckeBetaC_heckeAlphaC_single_apply_eq_of_prime.{0})
    (hWpos : ModularCurve_one_le_placeWidthChar_of_mem_ssPlaces.{0})
    (hPD : ModularCurve_hasPrincipalDivisors_charLDegeneracyRoof.{0})
    (p : ℕ → ℕ) (hp : ∀ k, (p k).Prime) (hp2 : ∀ k, p k ≠ 2)
    (A : ℕ → ValuationSubring (AlgebraicClosure ℚ)) (hA : ∀ k, (A k).LiesOverPrime (p k))
    [∀ k, DecidableEq (IsLocalRing.ResidueField (A k))]
    [∀ k, Fintype ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    [∀ k, DecidableEq ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k)))]
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ)
    (v : ∀ k, ℕ → ↥(ssPlaces (p k) 1 (IsLocalRing.ResidueField (A k))) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, ∀ a, ∑ b, (ssHeckeMatrixC (p k) (IsLocalRing.ResidueField (A k)) 1 2
      (hα _ 1 2) (hβ _ 1 2) b a : ℝ) * v k i b = lam k i * v k i a)
    (hperp : ∀ k, ∀ i ∈ F k, ∑ a, v k i a / (placeWidthChar (p k) 1 a.1 : ℝ) = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x : ℂ, ∃ r : ℝ, 0 < r ∧ ∃ D : ℝ, ∀ᶠ k in Filter.atTop, ∀ z ∈ Metric.ball x r,
      ‖C k * RH.ConnectLeeYang.siteProd (F k) (fun i => lam k i / Real.sqrt 2)
        (Complex.exp (Complex.I * (σ k : ℂ) * z))‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Set.Ioo a b, Filter.Tendsto
      (fun k => C k * RH.ConnectLeeYang.siteProd (F k) (fun i => lam k i / Real.sqrt 2)
        (Complex.exp (Complex.I * (σ k : ℂ) * (t : ℂ)))) Filter.atTop (nhds (RH.ConnectLeeYang.xiLine t))) :
    RiemannHypothesis :=
  RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali F (fun k i => lam k i / Real.sqrt 2)
    (fun k i hi => flt_site_sq_le_four_vendored hToric hComm hES hSMul hWeil hRedSmul hRedInj hRedIn hField hFrob hAlgCl hKr hα
      hβ hCorr hWcomm hWexch hWpos hPD (p k) (hp k) (hp2 k) (A k) (hA k) (v k i) (lam k i) (hv k i hi) (hperp k i hi)
      (hne k i hi))
    σ hσ C hC hbd hab hseg

end RH.FLTRamanujan.Levels
