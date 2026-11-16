-- VENDORED from intake/raw/plans_2026-11-01/packing/E8Theta.lean@3fa75e06 (whole file, sealed as it is; source sha256 e5187e178ad0b074b75eea6d490a41e55d9affe71a5455cf7872d0fbb3d29ac2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib
import Vendor.FLT.Theorems.Thm_ModularCurve_qExpansion_E4_eq_map_eisenstein4

/-!
# The E8 theta series is pure Eisenstein (pure photon): what Lean can say today

Tom: "8 and 24... are the densest", "yeah go".  Packing intake, Task 1.

The photon/cusp split of weight-`k` level-1 modular forms is `M_k = ℂ·E_k ⊕ S_k` (Eisenstein line plus cusp forms).  In
weight 4 the cusp part is zero, so everything is photon: any weight-4 level-1 form is a multiple of `E₄`.  The E8
lattice theta series `θ_{E8}(τ) = Σ_{v ∈ E8} q^{|v|²/2}` is (classically) a weight-4 level-1 form with constant term 1,
hence `θ_{E8} = E₄` and `#{v ∈ E8 : |v|² = 2n} = 240 σ₃(n)`.

## Sources
* Mathlib at the pin (`0df444a`): `ModularForm.E₄`, `CuspForm.rank_eq_zero_of_weight_lt_twelve`,
  `ModularForm.levelOne_weight_four_rank_one`, `EisensteinSeries.E_qExpansion_coeff`, `ModularForm.sub_smul_isCuspForm`
  (all of `Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean`, `EisensteinSeries/QExpansion.lean`).
* FLT, vendored and proved: `Vendor.FLT.Theorems.Thm_ModularCurve_qExpansion_E4_eq_map_eisenstein4`
  (`qExpansion 1 E₄ = map (Int.castRingHom ℂ) ModularCurve.eisenstein4`).
* Thesis / OpenAI (read only, not imported): the thesis's `lean_rh_final/SpherePacking/ModularForms/DimensionFormulas.lean`
  (`weight_four_one_dimensional`) and `Lv1Lv2Identities.lean` (`E₄_eq_thetaE4`) prove the same weight-4 facts against the
  thesis's own modular-form layer; the OpenAI repo's `OAI/Thesis/RHProof/MagicFunction32.lean` already reads those as
  Mathlib's.  Note that the thesis's `thetaE4 = H₂² + H₂H₄ + H₄²` is the Jacobi-theta polynomial, NOT the E8 lattice sum:
  no source Lean defines `θ_{E8}` as a sum over the lattice, and none proves it is modular.

## What is proved (unconditional)
* `cuspForm_weight4_eq_zero`: every weight-4 level-1 cusp form is 0.
* `weight4_eq_smul_E4`: every weight-4 level-1 modular form is `a₀(f) • E₄`.
* `E4_coeff`: `a_n(E₄) = 240 σ₃(n)` for `n ≥ 1`, `a_0 = 1` (Mathlib), and `E4_coeff_FLT`: the same coefficients are FLT's
  `eisenstein4`.
* `weight4_coeff`: any weight-4 level-1 form has `a_n = a₀ · 240 σ₃(n)`.
* `e8Count_zero`, `e8Count_one`: `#{v ∈ E8 : |v|² = 0} = 1` and `#{v ∈ E8 : |v|² = 2} = 240` (kernel enumeration of the
  E8 roots, in doubled coordinates; the independent Nat-coded list of 240 roots in `e8fold/E8Fold.lean` agrees), the `n = 1` instance of `240 σ₃(n)`.

## What is conditional (hypothesis `H` quoted)
`e8_theta_eq_E4_of_modular`: **if** the E8 theta series is a weight-4 level-1 modular form (`H`: there is
`f : ModularForm 𝒮ℒ 4` whose q-expansion coefficients are the E8 vector counts), **then** `f = E₄` and
`e8Count n = 240 σ₃(n)` for all `n ≥ 1`.  `H` is the modularity of the E8 theta series (Poisson summation for the
even unimodular lattice E8: `S`-transformation of weight 4, plus `T`-invariance from evenness).  It is not in Lean for E8.

## Out of reach here
`H` itself; `e8Count n = 240 σ₃(n)` for `n ≥ 2` unconditionally (needs `H`, or a counting argument far beyond a kernel
enumeration: the next shell is 2160 vectors in a box of 9⁸ points, too large for the kernel here).
-/

set_option autoImplicit false

open ModularForm UpperHalfPlane MatrixGroups EisensteinSeries

namespace RH.Thesis.PackingE8

/-! ## Weight 4, level 1: the cusp part is zero -/

/-- The photon/cusp split in weight 4 is all photon: no nonzero cusp forms. -/
theorem cuspForm_weight4_eq_zero (f : CuspForm 𝒮ℒ 4) : f = 0 :=
  (rank_zero_iff_forall_zero.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))) f

/-- Every weight-4 level-1 modular form is a multiple of `E₄`, the multiple being its constant `q`-coefficient. -/
theorem weight4_eq_smul_E4 (f : ModularForm 𝒮ℒ 4) :
    f = (PowerSeries.coeff 0 (qExpansion 1 ⇑f)) • (E₄ : ModularForm 𝒮ℒ 4) := by
  have hE : PowerSeries.coeff 0 (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4)) = 1 :=
    E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩
  have hc := ModularForm.sub_smul_isCuspForm f E₄ hE
  have hc0 := (isCuspForm_iff_coeffZero_eq_zero _).mp hc
  have h0 := cuspForm_weight4_eq_zero (toCuspForm _ hc0)
  have : f - (PowerSeries.coeff 0 (qExpansion 1 ⇑f)) • (E₄ : ModularForm 𝒮ℒ 4) = 0 := by
    ext z
    have := congrArg (fun g : CuspForm 𝒮ℒ 4 => g z) h0
    simpa using this
  exact sub_eq_zero.mp this

/-- Mathlib's coefficients of `E₄`: `1` at `0`, `240 σ₃(n)` at `n ≥ 1`. -/
theorem E4_coeff (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4))
      = if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  have h := E_qExpansion_coeff (k := 4) (by norm_num) ⟨2, rfl⟩ n
  have hb : bernoulli 4 = -1 / 30 := by decide +kernel
  rw [h, hb]
  split_ifs <;> first | rfl | (push_cast; norm_num)

/-- Any weight-4 level-1 form has `a_n = a₀ · 240 σ₃(n)` for `n ≥ 1`. -/
theorem weight4_coeff (f : ModularForm 𝒮ℒ 4) {n : ℕ} (hn : n ≠ 0) :
    PowerSeries.coeff n (qExpansion 1 ⇑f)
      = PowerSeries.coeff 0 (qExpansion 1 ⇑f) * (240 * (ArithmeticFunction.sigma 3 n : ℂ)) := by
  have h := weight4_eq_smul_E4 f
  conv_lhs => rw [h]
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, map_smul, E4_coeff,
    if_neg hn, smul_eq_mul]

/-- FLT's statement and Mathlib's agree: `eisenstein4`'s coefficients are `240 σ₃(n)`. -/
theorem E4_coeff_FLT (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 ⇑(E₄ : ModularForm 𝒮ℒ 4))
      = ((PowerSeries.coeff n ModularCurve.eisenstein4 : ℤ) : ℂ) := by
  rw [ModularCurve.qExpansion_E4_eq_map_eisenstein4]
  simp

/-- The two descriptions of the coefficients (FLT's divisor-cube sum, Mathlib's `σ₃`) agree for `n ≥ 1`. -/
theorem eisenstein4_coeff_eq_sigma {n : ℕ} (hn : n ≠ 0) :
    ((PowerSeries.coeff n ModularCurve.eisenstein4 : ℤ) : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  rw [← E4_coeff_FLT, E4_coeff, if_neg hn]

/-! ## The E8 lattice, in doubled coordinates, and its vector counts -/

/-- `x = 2v` for `v ∈ E8`: the coordinates of `x` are all even or all odd, and `Σ x_i ≡ 0 (mod 4)`
(i.e. `Σ v_i` is an even integer). -/
def InE8 (x : Fin 8 → ℤ) : Prop := (∀ i, x i % 2 = x 0 % 2) ∧ (∑ i, x i) % 4 = 0

instance (x : Fin 8 → ℤ) : Decidable (InE8 x) := by unfold InE8; infer_instance

/-- `#{v ∈ E8 : |v|² = 2n}`; `|v|² = Σ x_i² / 4`, so the condition is `Σ x_i² = 8 n`. -/
noncomputable def e8Count (n : ℕ) : ℕ :=
  Set.ncard {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * n}

theorem e8Count_zero : e8Count 0 = 1 := by
  have : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * (0 : ℕ)} = {0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, h⟩
      have h' : ∑ i, x i ^ 2 = 0 := by simpa using h
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h' i (Finset.mem_univ i)
      simpa using this
    · rintro rfl
      refine ⟨⟨fun i => by simp, by simp⟩, by simp⟩
  rw [e8Count, this, Set.ncard_singleton]

/-- The E8 roots in doubled coordinates (`Σ x_i² = 8`).  All coordinates have the same parity; a coordinate has
`x_i² ≤ 8`, so the even type lives in `{-2, 0, 2}^8` and the odd type in `{-1, 1}^8`. -/
def e8RootsDbl : Finset (Fin 8 → ℤ) :=
  ((Fintype.piFinset fun _ : Fin 8 => ({-2, 0, 2} : Finset ℤ)).filter fun x => InE8 x ∧ ∑ i, x i ^ 2 = 8) ∪
  ((Fintype.piFinset fun _ : Fin 8 => ({-1, 1} : Finset ℤ)).filter fun x => InE8 x ∧ ∑ i, x i ^ 2 = 8)

/-- **The E8 root system has 240 roots** (112 of shape `(±1, ±1, 0⁶)`, 128 of shape `(±½)⁸`; kernel enumeration of
6561 + 256 candidate vectors). -/
theorem e8RootsDbl_card : e8RootsDbl.card = 240 := by decide +kernel

theorem e8Count_one : e8Count 1 = 240 := by
  have : {x : Fin 8 → ℤ | InE8 x ∧ ∑ i, x i ^ 2 = 8 * (1 : ℕ)} = ↑e8RootsDbl := by
    ext x
    simp only [Set.mem_setOf_eq, e8RootsDbl, Finset.coe_union, Finset.coe_filter, Set.mem_union,
      Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, Nat.cast_one, mul_one]
    constructor
    · rintro ⟨h1, h2⟩
      have hb : ∀ i, x i ^ 2 ≤ 8 := fun i => by
        rw [← h2]
        exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have hb2 : ∀ i, -2 ≤ x i ∧ x i ≤ 2 := fun i => by constructor <;> nlinarith [hb i]
      have hpar := h1.1
      rcases Int.emod_two_eq_zero_or_one (x 0) with h0 | h0
      · left
        refine ⟨fun i => ?_, h1, h2⟩
        have := hpar i; have := hb2 i; omega
      · right
        refine ⟨fun i => ?_, h1, h2⟩
        have := hpar i; have := hb2 i; omega
    · rintro (⟨-, h1, h2⟩ | ⟨-, h1, h2⟩) <;> exact ⟨h1, h2⟩
  rw [e8Count, this, Set.ncard_coe_finset, e8RootsDbl_card]

/-- The `n = 1` instance of `#{v ∈ E8 : |v|² = 2n} = 240 σ₃(n)`, unconditionally. -/
theorem e8Count_one_eq_sigma : (e8Count 1 : ℂ) = 240 * (ArithmeticFunction.sigma 3 1 : ℂ) := by
  rw [e8Count_one]; simp

/-! ## The conditional identification θ_{E8} = E₄ -/

/-- **`θ_{E8} = E₄`, conditional on the modularity `H` of the E8 theta series.**  `H`: some weight-4 level-1 form
has the E8 vector counts as its `q`-coefficients.  Then it is `E₄`, and the counts are `240 σ₃(n)`. -/
theorem e8_theta_eq_E4_of_modular (f : ModularForm 𝒮ℒ 4)
    (H : ∀ n, PowerSeries.coeff n (qExpansion 1 ⇑f) = (e8Count n : ℂ)) :
    f = (E₄ : ModularForm 𝒮ℒ 4) ∧ ∀ n, n ≠ 0 → (e8Count n : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  have h0 : PowerSeries.coeff 0 (qExpansion 1 ⇑f) = 1 := by rw [H 0, e8Count_zero]; simp
  refine ⟨?_, fun n hn => ?_⟩
  · simpa [h0] using weight4_eq_smul_E4 f
  · rw [← H n, weight4_coeff f hn, h0, one_mul]

end RH.Thesis.PackingE8
