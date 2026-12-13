-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: HeckeCosets): the module laid out at Gate A as Plans.Dec12.HeckeCosets, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit64. Do not edit; regenerate.
import Vendor.FLT.Definitions.Def_CerednikDrinfeld_ClassSetGraph
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder
import Vendor.FLT.Definitions.Def_Submodule_LocalBox
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_conj_diagonal
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_exists_localBox_iff_generalLinearGroup_conj_mem_adicCompletionIntegers
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits
import Vendor.FLT.Theorems.Thm_Submodule_exists_units_finiteAdeleEvalAt_eq
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_forall_tensorProduct_adicCompletion_isUnit_iff_forall_normForm_eq_zero
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_nonempty_algEquiv_matrix_of_normForm_eq_zero
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv
import Vendor.FLT.Theorems.Thm_Submodule_localBox_inf
import Vendor.FLT.Theorems.Thm_Submodule_mem_localBox_conjByFiniteIdele_iff
import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox
import Vendor.FLT.Theorems.Thm_QuaternionAlgebra_IsOrder_conjByFiniteIdele

/-!
# The `ℓ + 1` Hecke cosets at a split prime (the record's open lemma (L4))

For `ℓ ≠ q'` prime with `ℓ ∤ N`, the `ℓ`-Hecke set of the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹` of the definite algebra
ramified exactly at `q'` contains `ℓ + 1` elements in pairwise distinct left cosets of `R̂^×`. Locally at `ℓ`, in a splitting
`Λ₁ ⊗ ℤ_ℓ ≅ M₂(ℤ_ℓ)`, they are `[[ℓ, t], [0, 1]]` (`0 ≤ t < ℓ`) and `[[1, 0], [0, ℓ]]`, and `1` at every other place.
This is `HeckeMatch.exists_primeHeckeSet_injective_cosets` (`plans_2026-11-07/weil_positivity/HeckeMatch.lean`), stated
there without a proof; it is one of the two inputs of the record's match of the Brandt matrix at `ℓ` with the supersingular
Hecke correspondence (`HeckeMatch.ssHeckeMatrixC_apply_eq_classSetHeckeMatrix_primeHeckeSet_of_cosets_of_geom`).

Plan of the proof (each step from a proved FLT theorem):
1. the place `v` of `ℚ` over `ℓ`;
2. a splitting `φ : ℍ ⊗ ℚ_v ≃+* M₂(ℚ_v)` with `φ (1 ⊗ r) = r • 1`: `ℓ ≠ q'`, so by `IsDefiniteRamifiedExactlyAt` some
   nonzero element of `ℍ ⊗ ℚ_v` is not a unit (`forall_tensorProduct_adicCompletion_isUnit_iff_forall_normForm_eq_zero`,
   `nonempty_algEquiv_matrix_of_normForm_eq_zero`, `exists_ringEquiv_tensorProduct_forall_one_tmul_of_algEquiv`);
3. conjugate `φ` so that `localBox Λ₁ v` is the integral matrices (`exists_localBox_iff_generalLinearGroup_conj_mem_…`);
4. `localBox R v = localBox Λ₁ v`, since `ℓ ∤ N` puts `m` in `localBoxUnits Λ₁ v` (first clause of
   `localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq`, then `localBox_inf`,
   `mem_localBox_conjByFiniteIdele_iff`);
5. the matrices `M_t = S · [[1,0],[t,1]] · diag(1,ℓ) · S` (`S` the swap) and `M_ℓ = diag(1,ℓ)`;
6. adelic units `s i` with component `φ⁻¹ (M_i)` at `v` and `1` elsewhere (`Submodule.exists_units_finiteAdeleEvalAt_eq`);
7. `s i ∈ primeHeckeSet R ℓ` (`IsOrder.mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_conj_diagonal`);
8. injectivity on cosets: if `(s i)⁻¹ s j ∈ R̂^×` then `M_i⁻¹ M_j` is integral at `v`
   (`IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits`), but
   `M_t⁻¹ M_{t'} = [[1, (t'−t)/ℓ], [0, 1]]` and `M_t⁻¹ M_ℓ = [[1/ℓ, −t], [0, ℓ]]` are not.
-/

open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

namespace RH.GluedGenus

section Matrices

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

variable {K : Type*} [Field K]

/-- The invertible matrix `[[L, T], [0, 1]]` with inverse `[[L⁻¹, -T L⁻¹], [0, 1]]`. On the proof path it is the local
component at `ℓ` of the Hecke representative indexed by `T` (step 5). -/
noncomputable def upperGL (L T : K) (hL : L ≠ 0) : GL (Fin 2) K :=
  ⟨!![L, T; 0, 1], !![L⁻¹, -T * L⁻¹; 0, 1],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL, mul_left_comm L],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL, mul_comm L⁻¹ T]⟩

/-- The invertible matrix `[[1, 0], [0, L]]` with inverse `[[1, 0], [0, L⁻¹]]`. On the proof path it is the local
component at `ℓ` of the last Hecke representative (step 5). -/
noncomputable def diagGL (L : K) (hL : L ≠ 0) : GL (Fin 2) K :=
  ⟨!![1, 0; 0, L], !![1, 0; 0, L⁻¹],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL],
    by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp [hL]⟩

/-- A `2 × 2` matrix with entries in `O` is integral. On the proof path it checks the integrality of the factors
`k₁`, `k₂` of each Hecke representative (step 5). -/
theorem isInt_fin_two (O : ValuationSubring K) {p q r s : K} (hp : p ∈ O) (hq : q ∈ O) (hr : r ∈ O)
    (hs : s ∈ O) : IsInt O !![p, q; r, s] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simpa

/-- For `L ≠ 0` with `L⁻¹ ∉ O`, and `d⁻¹ ∈ O` for `0 < d < ℓ`, there are `ℓ + 1` matrices `G i`, each
`k₁ · diag(1, L) · k₂` with `k₁, k₂` integral with integral inverses, such that `(G i)⁻¹ G j` is not integral for
`i < j`. On the proof path these are the local components at `ℓ` of the `ℓ + 1` Hecke representatives (step 5), and
the non-integrality is what separates their cosets (step 8). -/
theorem exists_gl_family_vendored [CharZero K] (O : ValuationSubring K) (ℓ : ℕ) (L : K) (hL0 : L ≠ 0) (hLi : L⁻¹ ∉ O)
    (hd : ∀ d : ℕ, 0 < d → d < ℓ → ((d : K))⁻¹ ∈ O) :
    ∃ G : Fin (ℓ + 1) → GL (Fin 2) K,
      (∀ i, ∃ k₁ k₂ : GL (Fin 2) K,
        (∀ p q, (k₁ : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, ((k₁⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, (k₂ : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, ((k₂⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (G i : Matrix (Fin 2) (Fin 2) K) =
          (k₁ : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal ![(1 : K), L] * (k₂ : Matrix (Fin 2) (Fin 2) K)) ∧
      ∀ i j : Fin (ℓ + 1), (i : ℕ) < j →
        ¬ ∀ p q, (((G i)⁻¹ * G j : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O := by
  classical
  refine ⟨fun i => if (i : ℕ) < ℓ then upperGL L ((i : ℕ) : K) hL0 else diagGL L hL0, ?_, ?_⟩
  · intro i
    by_cases hi : (i : ℕ) < ℓ
    · obtain ⟨k₁, hk₁, hk₁i⟩ := exists_GL !![((i : ℕ) : K), 1; 1, 0] !![0, 1; 1, -((i : ℕ) : K)]
        (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp)
        (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp)
      obtain ⟨k₂, hk₂, hk₂i⟩ := exists_GL !![(0 : K), 1; 1, 0] !![(0 : K), 1; 1, 0]
        (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp)
        (by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp)
      have hiO : ((i : ℕ) : K) ∈ O := natCast_mem O _
      refine ⟨k₁, k₂, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hk₁]; exact isInt_fin_two O hiO O.one_mem O.one_mem O.zero_mem
      · rw [hk₁i]; exact isInt_fin_two O O.zero_mem O.one_mem O.one_mem (O.neg_mem _ hiO)
      · rw [hk₂]; exact isInt_fin_two O O.zero_mem O.one_mem O.one_mem O.zero_mem
      · rw [hk₂i]; exact isInt_fin_two O O.zero_mem O.one_mem O.one_mem O.zero_mem
      · simp only [if_pos hi]
        rw [hk₁, hk₂, Matrix.diagonal_fin_two, Matrix.mul_fin_two, Matrix.mul_fin_two]
        show !![L, ((i : ℕ) : K); 0, 1] = _
        simp
    · have h1 : ∀ p q, ((1 : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O := by
        rw [Units.val_one]; exact IsInt.one O
      refine ⟨1, 1, h1, by rw [inv_one]; exact h1, h1, by rw [inv_one]; exact h1, ?_⟩
      simp only [if_neg hi, Units.val_one, Matrix.one_mul, Matrix.mul_one]
      show !![1, 0; 0, L] = _
      rw [Matrix.diagonal_fin_two]
      simp
  · intro i j hij hint
    have hj : (j : ℕ) ≤ ℓ := Nat.lt_succ_iff.mp j.2
    have hi : (i : ℕ) < ℓ := lt_of_lt_of_le hij hj
    simp only [if_pos hi] at hint
    by_cases hjl : (j : ℕ) < ℓ
    · simp only [if_pos hjl] at hint
      have h01 := hint 0 1
      rw [Units.val_mul] at h01
      change (!![L⁻¹, -((i : ℕ) : K) * L⁻¹; 0, 1] * !![L, ((j : ℕ) : K); 0, 1]) 0 1 ∈ O at h01
      rw [Matrix.mul_fin_two] at h01
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.empty_val', Matrix.cons_val_fin_one, mul_one] at h01
      have e : L⁻¹ * ((j : ℕ) : K) + -((i : ℕ) : K) * L⁻¹ = (((j : ℕ) - (i : ℕ) : ℕ) : K) * L⁻¹ := by
        rw [Nat.cast_sub hij.le]; ring
      rw [e] at h01
      have hdpos : 0 < (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij
      have hdO := hd ((j : ℕ) - (i : ℕ)) hdpos (by omega)
      have hd0 : (((j : ℕ) - (i : ℕ) : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hdpos.ne'
      apply hLi
      have := mul_mem hdO h01
      rwa [← mul_assoc, inv_mul_cancel₀ hd0, one_mul] at this
    · simp only [if_neg hjl] at hint
      have h00 := hint 0 0
      rw [Units.val_mul] at h00
      change (!![L⁻¹, -((i : ℕ) : K) * L⁻¹; 0, 1] * !![1, 0; 0, L]) 0 0 ∈ O at h00
      rw [Matrix.mul_fin_two] at h00
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val',
        Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero] at h00
      exact hLi h00

end Matrices

section Adelic

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

/-- For `n ≠ 0` with `n` in the prime of `v`, `n⁻¹` is not a `v`-adic integer. On the proof path it is the
non-integrality of `ℓ⁻¹` at the place over `ℓ` that separates the Hecke cosets (step 8). -/
theorem inv_natCast_not_mem_adicCompletionIntegers_vendored (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : n ≠ 0)
    (hnv : ((n : ℕ) : 𝓞 ℚ) ∈ v.asIdeal) :
    ((n : v.adicCompletion ℚ))⁻¹ ∉ v.adicCompletionIntegers ℚ := by
  have h1 : ((n : ℕ) : v.adicCompletion ℚ) = algebraMap (𝓞 ℚ) (v.adicCompletion ℚ) ((n : ℕ) : 𝓞 ℚ) := by
    rw [map_natCast]
  have hn0 : ((n : ℕ) : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (map_ne_zero _).mpr (by exact_mod_cast hn)
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hn0),
    not_le, h1]
  have h2 := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v ((n : ℕ) : 𝓞 ℚ)
  erw [h2]
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ) v _).mpr hnv

/-- For `m` in the adelic box of the order `Λ₁` with `N m⁻¹` in it too, at a place `v` with `N ∉ v`, the component
of `m` at `v` is a unit of the local box of `Λ₁`. On the proof path it makes the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹`
locally equal to `Λ₁` at the place over `ℓ ∤ N` (step 4). -/
theorem map_finiteAdeleEvalAt_mem_localBoxUnits_vendored {a b : ℚ} (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁)
    (N : ℕ) [NeZero N] (m : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈
      Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hNv : ((N : ℕ) : 𝓞 ℚ) ∉ v.asIdeal) :
    Units.map (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v).toRingHom.toMonoidHom m ∈ Submodule.localBoxUnits Λ₁ v := by
  rw [Submodule.mem_localBoxUnits_iff, Units.coe_map, Units.coe_map_inv]
  refine ⟨(Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ₁ hΛ₁.fg hΛ₁.spanTop _).mp
    hm₁ v, ?_⟩
  have h := (Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ₁ hΛ₁.fg hΛ₁.spanTop _).mp
    hmN v
  rw [map_smul, natCast_rat_smul_eq] at h
  have hNF : ((N : ℕ) : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (map_ne_zero _).mpr (by exact_mod_cast NeZero.ne N)
  have h' := one_tmul_mul_mem_localBox Λ₁ v (inv_natCast_mem_adicCompletionIntegers v N hNv) h
  rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hNF,
    ← Algebra.TensorProduct.one_def, one_mul] at h'
  exact h'

/-- If `φ` identifies the local box of the order `Λ₁` at `v` with the integral matrices and the component of `m` at
`v` is a unit of that box, then `φ` identifies the local box of `Λ₁ ⊓ m Λ₁ m⁻¹` at `v` with the integral matrices too.
On the proof path it is the local frame of the Eichler order `R` at the place over `ℓ` (step 4), which the Hecke
membership criterion and the stabiliser criterion read. -/
theorem mem_localBox_inf_conjByFiniteIdele_iff_vendored {a b : ℚ} (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
    (h₁ : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
      z ∈ Submodule.localBox Λ₁ v ↔ ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ)
    (hmv : Units.map (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v).toRingHom.toMonoidHom m ∈
      Submodule.localBoxUnits Λ₁ v) :
    ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
      z ∈ Submodule.localBox (Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m) v ↔
        ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ := by
  have hco : IsOrder (Submodule.conjByFiniteIdele Λ₁ m) := IsOrder.conjByFiniteIdele Λ₁ hΛ₁ m
  obtain ⟨hm, hmi⟩ := (Submodule.mem_localBoxUnits_iff _ _ _).mp hmv
  rw [Units.coe_map] at hm
  rw [Units.coe_map_inv] at hmi
  set e := Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v with he
  have hm' : IsInt (v.adicCompletionIntegers ℚ) (φ (e (m : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))) :=
    (h₁ _).mp hm
  have hmi' : IsInt (v.adicCompletionIntegers ℚ) (φ (e ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))) := (h₁ _).mp hmi
  intro z
  rw [Submodule.localBox_inf Λ₁ _ hΛ₁.fg hΛ₁.spanTop hco.fg hco.spanTop, AddSubgroup.mem_inf,
    Submodule.mem_localBox_conjByFiniteIdele_iff Λ₁ hΛ₁.fg hΛ₁.spanTop m v z]
  refine ⟨fun h => (h₁ z).mp h.1, fun hz => ⟨(h₁ z).mpr hz,
    e ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * z *
      e (m : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ), (h₁ _).mpr ?_, ?_⟩⟩
  · rw [map_mul, map_mul]
    exact IsInt.mul _ (IsInt.mul _ hmi' hz) hm'
  · have e1 : e (m : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) *
        e ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    calc z = (e (m : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) *
          e ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * z *
          (e (m : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) *
          e ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) := by
          rw [e1, one_mul, mul_one]
      _ = _ := by simp only [mul_assoc, he]

end Adelic

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType in
/-- **The `ℓ + 1` cosets.** For `ℓ ≠ q'` prime, `ℓ ∤ N`, the `ℓ`-Hecke set of the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹` has
`ℓ + 1` elements in pairwise distinct left cosets of `R̂^×`. On the proof path it is the record's open input (L4) of the
match of the Brandt matrix at `ℓ` with the supersingular Hecke correspondence, which `HeckeJoin.lean` applies to
`brandtGenus`. -/
theorem exists_primeHeckeSet_injective_cosets_vendored {a b : ℚ} (q' : ℕ) [Fact q'.Prime]
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁) (N : ℕ) [NeZero N]
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N) :
    ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)) := by
  classical
  have hab : a ≠ 0 ∧ b ≠ 0 := ⟨hdef.1.ne, hdef.2.1.ne⟩
  have hΛo : IsOrder Λ₁ := hΛ₁.isOrder
  have hRo : IsOrder R := hR ▸ hΛo.inf (IsOrder.conjByFiniteIdele Λ₁ hΛo m)
  -- step 1: the place `v` over `ℓ`
  obtain ⟨v, hgen⟩ : ∃ v : HeightOneSpectrum (𝓞 ℚ), Rat.HeightOneSpectrum.natGenerator v = ℓ :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨ℓ, hℓ⟩,
      congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨ℓ, hℓ⟩)⟩
  have hv : ((ℓ : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := hgen ▸ natGenerator_mem v
  -- step 2: `ℓ ≠ q'`, so `ℍ ⊗ ℚ_v` is not a division algebra
  have hnd : ¬ ∀ x : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ, x ≠ 0 → IsUnit x := by
    rw [hdef.2.2 v, ← natGenerator_dvd_iff', hgen]
    intro h
    exact hℓq' ((Nat.prime_dvd_prime_iff_eq hℓ (Fact.out : q'.Prime)).mp h)
  -- steps 2–3: a splitting in which the local box of `Λ₁` is the integral matrices
  obtain ⟨φ, hφ, h₁⟩ := exists_standard_frame hab hΛ₁ v hnd
  -- step 4: the same splitting frames the local box of `R`
  have hNv : ((N : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [← natGenerator_dvd_iff', hgen]; exact hℓN
  have h₁R : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
      z ∈ Submodule.localBox R v ↔ ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ := by
    rw [hR]
    exact mem_localBox_inf_conjByFiniteIdele_iff_vendored Λ₁ hΛo m v φ h₁
      (map_finiteAdeleEvalAt_mem_localBoxUnits_vendored Λ₁ hΛo N m hm₁ hmN v hNv)
  -- step 5: the local matrices
  have : CharZero (v.adicCompletion ℚ) :=
    charZero_of_injective_algebraMap (algebraMap ℚ (v.adicCompletion ℚ)).injective
  have hL0 : ((ℓ : ℕ) : v.adicCompletion ℚ) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ (v.adicCompletion ℚ))]
    exact (map_ne_zero _).mpr (by exact_mod_cast hℓ.ne_zero)
  obtain ⟨G, hGdec, hGne⟩ := exists_gl_family_vendored (v.adicCompletionIntegers ℚ) ℓ ((ℓ : ℕ) : v.adicCompletion ℚ) hL0
    (inv_natCast_not_mem_adicCompletionIntegers_vendored v ℓ hℓ.ne_zero hv)
    (fun d hd0 hdℓ => inv_natCast_mem_adicCompletionIntegers v d (by
      rw [← natGenerator_dvd_iff', hgen]
      exact Nat.not_dvd_of_pos_of_lt hd0 hdℓ))
  -- step 6: the adelic units
  have hs : ∀ i, ∃ β : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (β : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) =
        φ.symm (G i : Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ)) ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v →
        Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] w (β : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) = 1 := by
    intro i
    obtain ⟨β, hβ₁, hβ₂⟩ := Submodule.exists_units_finiteAdeleEvalAt_eq (D := ℍ[ℚ, a, b]) {v}
      (Pi.mulSingle (M := fun w : HeightOneSpectrum (𝓞 ℚ) => (ℍ[ℚ, a, b] ⊗[ℚ] w.adicCompletion ℚ)ˣ) v
        (Units.map φ.symm.toRingHom.toMonoidHom (G i)))
    refine ⟨β, ?_, fun w hw => hβ₂ w (by simpa using hw)⟩
    rw [hβ₁ _ (Finset.mem_singleton_self _), Pi.mulSingle_eq_same]
    rfl
  choose s hsv hsw using hs
  refine ⟨s, fun i => ?_, ?_⟩
  -- step 7: each `s i` is in the Hecke set
  · obtain ⟨k₁, k₂, hk₁, hk₁i, hk₂, hk₂i, hG⟩ := hGdec i
    exact IsOrder.mem_primeHeckeSet_of_finiteAdeleEvalAt_eq_conj_diagonal hab hRo v hℓ hv φ hφ h₁R k₁ k₂
      hk₁ hk₁i hk₂ hk₂i (s i) (by rw [hsv i, hG]) (hsw i)
  -- step 8: distinct cosets
  · have hu : ∀ k, Units.map (φ.toRingHom.toMonoidHom.comp
        (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v).toRingHom.toMonoidHom) (s k) = G k := by
      intro k
      ext : 1
      simp only [Units.coe_map, MonoidHom.coe_comp, Function.comp_apply]
      show φ (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v (s k : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = _
      rw [hsv k, RingEquiv.apply_symm_apply]
    have key : ∀ i j : Fin (ℓ + 1), (s i)⁻¹ * s j ∈ Submodule.finiteIdeleStabilizer R → ¬ (i : ℕ) < j := by
      intro i j hij hlt
      apply hGne i j hlt
      have h := (IsOrder.mem_finiteIdeleStabilizer_iff_forall_map_finiteAdeleEvalAt_mem_localBoxUnits R hRo _).mp
        hij v
      have h2 := (h₁R _).mp ((Submodule.mem_localBoxUnits_iff _ _ _).mp h).1
      rw [← hu i, ← hu j, ← map_inv, ← map_mul]
      exact h2
    intro i j hij
    simp only at hij
    rw [QuotientGroup.eq] at hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd h (key i j hij)
    · exact Fin.ext h
    · exact absurd h (key j i (by simpa [mul_inv_rev] using inv_mem hij))

end RH.GluedGenus

#print axioms RH.GluedGenus.exists_primeHeckeSet_injective_cosets_vendored
