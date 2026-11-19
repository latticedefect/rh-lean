-- VENDORED from intake/raw/plans_2026-11-18/levinson_reflection/Reflection.lean@0b7b105a9 (whole file, sealed as it is; source sha256 76a66a158847319889d4db49214cb174c0d846167b59f92e9466c88f9db1d3dd): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
`RH.LevinsonReflection` — Levinson's recursion for the Weil form on translate spans, with its door.

The Toeplitz matrix `T_{N+1} = (t |i − j|)` of `N + 1` translates is positive definite exactly when `t(0) > 0` and each of its `N`
reflection coefficients lies in `(−1, 1)` (`posDef_toep_iff`). The reflection coefficient of `k + 2` translates is the partial
correlation of the two ends given the `k` between them (`refl`): `(t(k + 1) − uᵀA⁻¹v)/(t(0) − uᵀA⁻¹u)`, `A` the `k × k` matrix, so
one step of the recursion uses the level below through `A⁻¹` (`posDef_toep_two_iff`, a Schur complement over the middle).
For the stationary Weil form `RH.LevinsonStep.weilS`, the form of a combination of the translates `g(· − iδ)` of one bump is that
Toeplitz form with `t(m) = weilSB g (g(· − mδ))` (`weilS_span`), so positivity on `N + 1` translates is the reflection bounds
(`spanPos_iff_refl`). The door `riemannHypothesis_of_reflections` asks for the bounds on every lag of a family of generators and
for `SpanDetects`: a negative stationary form on some bump shows up on some translate span of the family (an approximation
statement, open here).
-/
import Mathlib
import Definitions.Def_U63_LevinsonStep
import Theorems.Thm_RH_LevinsonStep_weilS_add_smul
import Theorems.Thm_RH_LevinsonStep_weilS_quad
import Theorems.Thm_RH_LevinsonStep_weilS_shift
import Theorems.Thm_RH_LevinsonStep_IsBump_add
import Theorems.Thm_RH_LevinsonStep_IsBump_const_mul
import Theorems.Thm_RH_LevinsonStep_IsBump_shift
import Theorems.Thm_RH_LevinsonStep_IsBump_mono
import Theorems.Thm_RH_LevinsonStep_stability_of_statPos
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Window_leaf_of_thesisRH
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false

open Matrix

namespace RH.LevinsonReflection

/-- The `N × N` symmetric Toeplitz matrix of `t`: entry `(i, j)` is `t |i − j|`. -/
def toep (N : ℕ) (t : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => t ((i : ℕ) - j + ((j : ℕ) - i))

/-- The Toeplitz matrix `toep N t` is symmetric. A step of the reflection route. -/
lemma toep_isHermitian (N : ℕ) (t : ℕ → ℝ) : (toep N t).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, star_trivial, toep]
  congr 1
  omega

/-- **The Schur complement, strict.** -/
theorem posDef_fromBlocks₁₁ {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {A : Matrix m m ℝ} (B : Matrix m n ℝ) (D : Matrix n n ℝ) (hA : A.PosDef) [Invertible A] :
    (fromBlocks A B Bᴴ D).PosDef ↔ (D - Bᴴ * A⁻¹ * B).PosDef := by
  rw [posDef_iff_dotProduct_mulVec, posDef_iff_dotProduct_mulVec, IsHermitian.fromBlocks₁₁ _ _ hA.1]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h y hy
    have hne : (Sum.elim (-((A⁻¹ * B) *ᵥ y)) y) ≠ 0 := by
      intro h0
      apply hy
      funext j
      simpa using congrFun h0 (Sum.inr j)
    have := h hne
    rwa [dotProduct_mulVec, schur_complement_eq₁₁ B D _ _ hA.1, neg_add_cancel, dotProduct_zero,
      zero_add, ← dotProduct_mulVec] at this
  · intro h x hx
    rw [dotProduct_mulVec, ← Sum.elim_comp_inl_inr x, schur_complement_eq₁₁ B D _ _ hA.1]
    have h1 : 0 ≤ star (x ∘ Sum.inl + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr)) ᵥ* A
        ⬝ᵥ (x ∘ Sum.inl + (A⁻¹ * B) *ᵥ (x ∘ Sum.inr)) := by
      rw [← dotProduct_mulVec]
      exact (posSemidef_iff_dotProduct_mulVec.mp hA.posSemidef).2 _
    by_cases hy : x ∘ Sum.inr = 0
    · have hx1 : x ∘ Sum.inl ≠ 0 := by
        intro h1
        apply hx
        funext i
        cases i with
        | inl a => simpa using congrFun h1 a
        | inr b => simpa using congrFun hy b
      rw [hy]
      simp only [mulVec_zero, add_zero, star_zero, zero_vecMul, zero_dotProduct]
      rw [← dotProduct_mulVec]
      exact hA.dotProduct_mulVec_pos hx1
    · have h2 := h hy
      rw [dotProduct_mulVec] at h2
      linarith

/-- A `1 × 1` real matrix is positive definite exactly when its entry is positive. The first step of the reflection recursion. -/
lemma posDef_fin_one {S : Matrix (Fin 1) (Fin 1) ℝ} : S.PosDef ↔ 0 < S 0 0 := by
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, h⟩
    have := h (x := fun _ => 1) (by intro h0; simpa using congrFun h0 0)
    simpa [dotProduct, mulVec] using this
  · intro h
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      fin_cases i; fin_cases j; simp
    · have hx0 : x 0 ≠ 0 := by
        intro h0; apply hx; funext i; fin_cases i; simpa using h0
      simp only [dotProduct, mulVec, Fin.sum_univ_one, star_trivial]
      have : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
      nlinarith

/-- A symmetric `2 × 2` real matrix is positive definite exactly when its first diagonal entry is positive and the square of
its off-diagonal entry is less than the product of the diagonal entries. The Schur-complement step of the reflection recursion. -/
lemma posDef_fin_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S 1 0 = S 0 1) :
    S.PosDef ↔ 0 < S 0 0 ∧ S 0 1 ^ 2 < S 0 0 * S 1 1 := by
  rw [posDef_iff_dotProduct_mulVec]
  have hq : ∀ x : Fin 2 → ℝ, star x ⬝ᵥ (S *ᵥ x)
      = S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2 := by
    intro x
    simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, hS]
    ring
  constructor
  · rintro ⟨_, h⟩
    have h1 := h (x := ![1, 0]) (by intro h0; simpa using congrFun h0 0)
    rw [hq] at h1
    simp at h1
    refine ⟨h1, ?_⟩
    have h2 := h (x := ![-(S 0 1), S 0 0]) (by intro h0; have := congrFun h0 1; simp at this; linarith)
    rw [hq] at h2
    simp at h2
    nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨?_, fun x hx => ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [hS]
    · rw [hq]
      by_cases hx1 : x 1 = 0
      · have hx0 : x 0 ≠ 0 := by
          intro h00; apply hx; funext i; fin_cases i <;> simp [h00, hx1]
        rw [hx1]
        have : 0 < x 0 ^ 2 := by positivity
        nlinarith
      · have : 0 < x 1 ^ 2 := by positivity
        have key : S 0 0 * (S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2)
            = (S 0 0 * x 0 + S 0 1 * x 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 ^ 2) * x 1 ^ 2 := by ring
        have : 0 < S 0 0 * (S 0 0 * x 0 ^ 2 + 2 * S 0 1 * x 0 * x 1 + S 1 1 * x 1 ^ 2) := by
          rw [key]; nlinarith [sq_nonneg (S 0 0 * x 0 + S 0 1 * x 1)]
        exact pos_of_mul_pos_right this h0.le

/-! ## The middle and the two ends -/

/-- `k + 2` indices as the middle `k` (values `1 … k`) and the two ends (values `0` and `k + 1`). -/
def endsFun (k : ℕ) : Fin k ⊕ Fin 2 → Fin (k + 2)
  | Sum.inl i => ⟨(i : ℕ) + 1, by omega⟩
  | Sum.inr j => ⟨if (j : ℕ) = 0 then 0 else k + 1, by split <;> omega⟩

/-- The map sending the middle `k` indices and the two ends into `Fin (k + 2)` is injective. It builds the reindexing `ends`
of the reflection recursion. -/
lemma endsFun_injective (k : ℕ) : Function.Injective (endsFun k) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [endsFun, Fin.mk.injEq] at h
  · exact congrArg _ (Fin.ext (by omega))
  · split_ifs at h <;> omega
  · split_ifs at h <;> omega
  · have := i.isLt; have := j.isLt
    exact congrArg _ (Fin.ext (by split_ifs at h <;> omega))

/-- The reindexing of `Fin (k + 2)` into the middle and the ends. -/
noncomputable def ends (k : ℕ) : Fin k ⊕ Fin 2 ≃ Fin (k + 2) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨endsFun_injective k, by simp⟩)

/-- `k + 1` indices as the last `k` (values `1 … k`) and the first (value `0`). -/
def leftFun (k : ℕ) : Fin k ⊕ Fin 1 → Fin (k + 1)
  | Sum.inl i => ⟨(i : ℕ) + 1, by omega⟩
  | Sum.inr _ => ⟨0, by omega⟩

/-- The map sending the last `k` indices and the first one into `Fin (k + 1)` is injective. It builds the reindexing `left`
of the reflection recursion. -/
lemma leftFun_injective (k : ℕ) : Function.Injective (leftFun k) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [leftFun, Fin.mk.injEq] at h
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Subsingleton.elim i j)

/-- The reindexing of `Fin (k + 1)` into the last `k` indices and the first one. A step of the reflection route. -/
noncomputable def left (k : ℕ) : Fin k ⊕ Fin 1 ≃ Fin (k + 1) :=
  Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨leftFun_injective k, by simp⟩)

/-- The two end columns against the middle: `t (i + 1)` (the first end) and `t (k − i)` (the last end). -/
def bord (k : ℕ) (t : ℕ → ℝ) : Matrix (Fin k) (Fin 2) ℝ :=
  fun i j => if (j : ℕ) = 0 then t ((i : ℕ) + 1) else t (k - i)

/-- The two ends against each other. -/
def corner (k : ℕ) (t : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if (i : ℕ) = j then t 0 else t (k + 1)

/-- The first end's column against the last `k`. -/
def col (k : ℕ) (t : ℕ → ℝ) : Matrix (Fin k) (Fin 1) ℝ := fun i _ => t ((i : ℕ) + 1)

/-- The first end against itself. -/
def cornerOne (t : ℕ → ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => t 0

/-- Reindexed into the middle `k` indices and the two ends, the `(k + 2) × (k + 2)` Toeplitz matrix is the block matrix of the
`k × k` Toeplitz matrix, the border `bord k t` and the corner `corner k t`: the Schur complement over the middle of the
reflection recursion. -/
lemma toep_ends (k : ℕ) (t : ℕ → ℝ) :
    (toep (k + 2) t).submatrix (ends k) (ends k)
      = fromBlocks (toep k t) (bord k t) (bord k t)ᴴ (corner k t) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, conjTranspose_apply, star_trivial, ends, Equiv.ofBijective_apply, endsFun,
      toep, bord, corner]
  · congr 1 <;> omega
  · have := j.isLt; split_ifs <;> (congr 1 <;> omega)
  · have := i.isLt; split_ifs <;> (congr 1 <;> omega)
  · fin_cases i <;> fin_cases j <;> simp

/-- Reindexed into the last `k` indices and the first one, the `(k + 1) × (k + 1)` Toeplitz matrix is the block matrix of the
`k × k` Toeplitz matrix, the column `col k t` and the corner `cornerOne t`. A step of the reflection route. -/
lemma toep_left (k : ℕ) (t : ℕ → ℝ) :
    (toep (k + 1) t).submatrix (left k) (left k)
      = fromBlocks (toep k t) (col k t) (col k t)ᴴ (cornerOne t) := by
  ext a b
  rcases a with i | i <;> rcases b with j | j <;>
    simp only [submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, conjTranspose_apply, star_trivial, left, Equiv.ofBijective_apply, leftFun,
      toep, col, cornerOne] <;> (congr 1 <;> omega)

/-! ## The reflection coefficient -/

/-- What the `k` middle translates predict of the ends: `bordᴴ A⁻¹ bord`, `A` the `k × k` Toeplitz matrix. -/
noncomputable def pred (k : ℕ) (t : ℕ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (bord k t)ᴴ * (toep k t)⁻¹ * bord k t

/-- The prediction error of an end against the `k` translates next to it. -/
noncomputable def err (k : ℕ) (t : ℕ → ℝ) : ℝ := t 0 - pred k t 0 0

/-- The innovation: the two ends' pairing less what the middle predicts of it. -/
noncomputable def innov (k : ℕ) (t : ℕ → ℝ) : ℝ := t (k + 1) - pred k t 0 1

/-- **The reflection coefficient** of the `k + 2` translates: the partial correlation of the two ends given the `k`
translates between them, `(t(k + 1) − uᵀA⁻¹v)/(t(0) − uᵀA⁻¹u)`. -/
noncomputable def refl (k : ℕ) (t : ℕ → ℝ) : ℝ := innov k t / err k t

/-- Entry `(a, b)` of `Bᴴ X B` is `Σ_i Σ_j B i a · X i j · B j b`. A step of the reflection route. -/
lemma quad_apply {m n : Type*} [Fintype m] (B : Matrix m n ℝ) (X : Matrix m m ℝ) (a b : n) :
    (Bᴴ * X * B) a b = ∑ i, ∑ j, B i a * X i j * B j b := by
  simp only [mul_apply, conjTranspose_apply, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Reversing the order of the indices leaves a Toeplitz matrix unchanged. A step of the reflection route. -/
lemma toep_rev (k : ℕ) (t : ℕ → ℝ) : (toep k t).submatrix Fin.revPerm Fin.revPerm = toep k t := by
  ext i j
  simp only [submatrix_apply, Fin.revPerm_apply, toep, Fin.val_rev]
  congr 1
  omega

/-- The inverse of a Toeplitz matrix is unchanged when both of its indices are reversed. A step of the reflection route. -/
lemma toep_inv_rev (k : ℕ) (t : ℕ → ℝ) (i j : Fin k) :
    (toep k t)⁻¹ (Fin.rev i) (Fin.rev j) = (toep k t)⁻¹ i j := by
  have h := inv_submatrix_equiv (toep k t) Fin.revPerm Fin.revPerm
  rw [toep_rev] at h
  have := congrFun (congrFun h i) j
  simpa [submatrix_apply] using this.symm

/-- The prediction matrix `pred k t` is symmetric. A step of the reflection route. -/
lemma pred_symm (k : ℕ) (t : ℕ → ℝ) : pred k t 1 0 = pred k t 0 1 := by
  have hX := (toep_isHermitian k t).inv
  unfold pred
  rw [quad_apply, quad_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := hX.apply i j
  rw [star_trivial] at h
  rw [h]
  ring

/-- The prediction matrix `pred k t` has equal diagonal entries: the middle `k` translates predict the two ends equally
well. A step of the reflection route. -/
lemma pred_persymm (k : ℕ) (t : ℕ → ℝ) : pred k t 1 1 = pred k t 0 0 := by
  unfold pred
  rw [quad_apply, quad_apply]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, bord, toep_inv_rev, Fin.val_rev]
  have hi := i.isLt; have hj := j.isLt
  simp only [show ((1 : Fin 2) : ℕ) = 1 from rfl, show ((0 : Fin 2) : ℕ) = 0 from rfl, if_true,
    one_ne_zero, if_false]
  rw [show k - (k - (i + 1)) = (i : ℕ) + 1 by omega, show k - (k - (j + 1)) = (j : ℕ) + 1 by omega]

/-- Reindexing a matrix along one equivalence on both sides does not change whether it is positive definite. A step of the reflection route. -/
lemma posDef_submatrix_equiv' {m n : Type*} [Fintype m] [Fintype n] {M : Matrix n n ℝ} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef :=
  ⟨fun h => by simpa using h.submatrix e.symm.injective, fun h => h.submatrix e.injective⟩

/-- **One step to the left.** With the `k × k` matrix positive definite, the `(k + 1) × (k + 1)` one is positive definite
exactly when the prediction error of an end against the `k` translates beside it is positive. -/
theorem posDef_toep_succ_iff (k : ℕ) (t : ℕ → ℝ) (hA : (toep k t).PosDef) :
    (toep (k + 1) t).PosDef ↔ 0 < err k t := by
  have := hA.isUnit.invertible
  rw [← posDef_submatrix_equiv' (left k), toep_left, posDef_fromBlocks₁₁ _ _ hA, posDef_fin_one]
  have : ((col k t)ᴴ * (toep k t)⁻¹ * col k t) 0 0 = pred k t 0 0 := by
    unfold pred
    rw [quad_apply, quad_apply]
    simp [col, bord]
  simp only [Matrix.sub_apply, this, err, cornerOne]

/-- **Levinson's step.** With the `k × k` matrix positive definite, the `(k + 2) × (k + 2)` one is positive definite
exactly when the prediction error is positive and the innovation is smaller than it. -/
theorem posDef_toep_two_iff (k : ℕ) (t : ℕ → ℝ) (hA : (toep k t).PosDef) :
    (toep (k + 2) t).PosDef ↔ 0 < err k t ∧ innov k t ^ 2 < err k t ^ 2 := by
  have := hA.isUnit.invertible
  rw [← posDef_submatrix_equiv' (ends k), toep_ends, posDef_fromBlocks₁₁ _ _ hA]
  have e00 : (corner k t - (bord k t)ᴴ * (toep k t)⁻¹ * bord k t) 0 0 = err k t := by
    simp [corner, err, pred]
  have e01 : (corner k t - (bord k t)ᴴ * (toep k t)⁻¹ * bord k t) 0 1 = innov k t := by
    simp [corner, innov, pred]
  have e10 : (corner k t - (bord k t)ᴴ * (toep k t)⁻¹ * bord k t) 1 0 = innov k t := by
    rw [Matrix.sub_apply, show (bord k t)ᴴ * (toep k t)⁻¹ * bord k t = pred k t from rfl, pred_symm]
    simp [corner, innov]
  have e11 : (corner k t - (bord k t)ᴴ * (toep k t)⁻¹ * bord k t) 1 1 = err k t := by
    rw [Matrix.sub_apply, show (bord k t)ᴴ * (toep k t)⁻¹ * bord k t = pred k t from rfl, pred_persymm]
    simp [corner, err]
  rw [posDef_fin_two (by rw [e10, e01]), e00, e01, e11, sq (err k t)]

/-- The leading `n × n` block of the `(n + 1) × (n + 1)` Toeplitz matrix is the `n × n` Toeplitz matrix. A step of the reflection route. -/
lemma toep_castSucc (n : ℕ) (t : ℕ → ℝ) :
    (toep (n + 1) t).submatrix Fin.castSucc Fin.castSucc = toep n t := by
  ext i j
  simp [toep]

/-- If the `(n + 1) × (n + 1)` Toeplitz matrix is positive definite, so is the `n × n` one: positivity on more translates
gives it on fewer. A step of the reflection route. -/
lemma posDef_toep_restrict {n : ℕ} {t : ℕ → ℝ} (h : (toep (n + 1) t).PosDef) : (toep n t).PosDef := by
  have := h.submatrix (Fin.castSucc_injective n)
  rwa [toep_castSucc] at this

/-- **Levinson's recursion.** The `(N + 1) × (N + 1)` symmetric Toeplitz matrix of `t` is positive definite exactly when
`t(0) > 0` and each of its `N` reflection coefficients lies strictly between `−1` and `1`. -/
theorem posDef_toep_iff (t : ℕ → ℝ) (N : ℕ) :
    (toep (N + 1) t).PosDef ↔ 0 < t 0 ∧ ∀ k < N, |refl k t| < 1 := by
  induction N with
  | zero =>
    rw [posDef_fin_one]
    simp [toep]
  | succ N ih =>
    have key : (toep N t).PosDef → (toep (N + 1) t).PosDef →
        ((toep (N + 2) t).PosDef ↔ |refl N t| < 1) := fun hA hB => by
      have he := (posDef_toep_succ_iff N t hA).1 hB
      rw [posDef_toep_two_iff N t hA, refl, abs_div, abs_of_pos he, div_lt_one he]
      constructor
      · rintro ⟨-, h⟩
        nlinarith [abs_nonneg (innov N t), sq_abs (innov N t)]
      · intro h
        refine ⟨he, ?_⟩
        nlinarith [abs_nonneg (innov N t), sq_abs (innov N t)]
    constructor
    · intro h
      have hB := posDef_toep_restrict h
      have hA := posDef_toep_restrict hB
      obtain ⟨h0, hk⟩ := ih.1 hB
      refine ⟨h0, fun k hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hlt | rfl
      · exact hk k hlt
      · exact (key hA hB).1 h
    · rintro ⟨h0, hk⟩
      have hB := ih.2 ⟨h0, fun k hk' => hk k (by omega)⟩
      have hA := posDef_toep_restrict hB
      exact (key hA hB).2 (hk N (by omega))


/-! ## The stationary Weil form on translate spans -/

section Weil

open RH.Thesis RH.LevinsonStep

variable {a b : ℝ}

/-- The zero function is a bump on every interval `[a, b]`. A step of the reflection route. -/
lemma isBump_zero (a b : ℝ) : IsBump a b (fun _ => (0 : ℝ)) := ⟨contDiff_const, fun _ _ => rfl⟩

/-- The stationary Weil form of the zero function is zero. A step of the reflection route. -/
lemma weilS_zero : weilS (fun _ => (0 : ℝ)) = 0 := by
  have h := weilS_quad (isBump_zero 0 1) (isBump_zero 0 1) 2
  simp only [mul_zero, add_zero] at h
  linarith

/-- For a bump `v`, the stationary Weil form of `t · v` is `t² · weilS v`. A step of the reflection route. -/
lemma weilS_smul {v : ℝ → ℝ} (hv : IsBump a b v) (t : ℝ) : weilS (fun w => t * v w) = t ^ 2 * weilS v := by
  have h := weilS_quad (isBump_zero a b) hv t
  simp only [zero_add] at h
  rw [h, weilS_zero]
  ring

/-- The stationary Weil pairing is symmetric: `weilSB u v = weilSB v u`. A step of the reflection route. -/
lemma weilSB_comm (u v : ℝ → ℝ) : weilSB u v = weilSB v u := by
  unfold weilSB
  rw [show (fun w => u w + v w) = (fun w => v w + u w) from funext fun w => add_comm _ _]
  ring

/-- For a bump `u`, the pairing of `u` with itself is its stationary Weil form: `weilSB u u = weilS u`. A step of the reflection route. -/
lemma weilSB_self {u : ℝ → ℝ} (hu : IsBump a b u) : weilSB u u = weilS u := by
  unfold weilSB
  rw [show (fun w => u w + u w) = (fun w => 2 * u w) from funext fun w => by ring, weilS_smul hu]
  ring

/-- For bumps `u` and `x` on one interval, `weilSB (t · u) x = t · weilSB u x`. A step of the reflection route. -/
lemma weilSB_smul_left {u x : ℝ → ℝ} (hu : IsBump a b u) (hx : IsBump a b x) (t : ℝ) :
    weilSB (fun w => t * u w) x = t * weilSB u x := by
  have h := weilS_add_smul hx hu t
  unfold weilSB at h ⊢
  rw [show (fun w => t * u w + x w) = (fun w => x w + t * u w) from funext fun w => add_comm _ _, h,
    weilS_smul hu, show (fun w => x w + u w) = (fun w => u w + x w) from funext fun w => add_comm _ _]
  ring

/-- The polar pairing is additive: the third difference of the stationary form vanishes on bumps of one interval. -/
lemma weilSB_add_right {u v x : ℝ → ℝ} (hu : IsBump a b u) (hv : IsBump a b v) (hx : IsBump a b x) :
    weilSB u (fun w => v w + x w) = weilSB u v + weilSB u x := by
  have q1 := weilS_quad hu (hv.add hx) 2
  have q2 := weilS_quad (hu.add (hv.const_mul 2)) hx 2
  have q3 := weilS_quad hu hv 2
  have q4 := weilS_quad (hu.add hx) hv 2
  beta_reduce at q1 q2 q3 q4
  rw [show (fun w => u w + 2 * v w + 2 * x w) = (fun w => u w + 2 * (v w + x w)) from funext fun w => by ring,
    show (fun w => u w + 2 * v w + x w) = (fun w => u w + x w + 2 * v w) from funext fun w => by ring] at q2
  rw [show (fun w => u w + x w + v w) = (fun w => u w + (v w + x w)) from funext fun w => by ring] at q4
  unfold weilSB
  beta_reduce
  linarith

/-- For bumps `u`, `v` and `x` on one interval, the pairing is additive in its first argument. A step of the reflection route. -/
lemma weilSB_add_left {u v x : ℝ → ℝ} (hu : IsBump a b u) (hv : IsBump a b v) (hx : IsBump a b x) :
    weilSB (fun w => u w + v w) x = weilSB u x + weilSB v x := by
  rw [weilSB_comm, weilSB_add_right hx hu hv, weilSB_comm x u, weilSB_comm x v]

/-- A finite linear combination of bumps on `[a, b]` is a bump on `[a, b]`. A step of the reflection route. -/
lemma isBump_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {e : ι → ℝ → ℝ} (he : ∀ i, IsBump a b (e i)) :
    IsBump a b (fun w => ∑ i ∈ s, c i * e i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBump_zero a b
  | insert j s hj ih =>
    have := ((he j).const_mul (c j)).add ih
    simpa [Finset.sum_insert hj] using this

/-- For bumps on one interval, the pairing of a finite linear combination `Σ c i · e i` with `x` is `Σ c i · weilSB (e i) x`. A step of the reflection route. -/
lemma weilSB_sum_left {ι : Type*} (s : Finset ι) (c : ι → ℝ) {e : ι → ℝ → ℝ} (he : ∀ i, IsBump a b (e i))
    {x : ℝ → ℝ} (hx : IsBump a b x) :
    weilSB (fun w => ∑ i ∈ s, c i * e i w) x = ∑ i ∈ s, c i * weilSB (e i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    unfold weilSB
    rw [show (fun w => (0 : ℝ) + x w) = x from funext fun w => zero_add _, weilS_zero]
    ring
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [weilSB_add_left ((he j).const_mul (c j)) (isBump_sum s c he) hx, weilSB_smul_left (he j) hx, ih]

/-- **The Gram identity.** The stationary form of a combination of bumps of one interval is the double sum of their pairings. -/
theorem weilS_sum {ι : Type*} (s : Finset ι) (c : ι → ℝ) {e : ι → ℝ → ℝ} (he : ∀ i, IsBump a b (e i)) :
    weilS (fun w => ∑ i ∈ s, c i * e i w) = ∑ i ∈ s, ∑ j ∈ s, c i * c j * weilSB (e i) (e j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weilS_zero
  | insert k s hk ih =>
    have hS := isBump_sum s c he
    have h := weilS_add_smul hS (he k) (c k)
    rw [show (fun w => ∑ i ∈ insert k s, c i * e i w) = (fun w => ∑ i ∈ s, c i * e i w + c k * e k w) from
      funext fun w => by rw [Finset.sum_insert hk]; ring, h, ih, weilSB_sum_left s c he (he k)]
    have hself := weilSB_self (he k)
    have hrow : ∑ j ∈ s, c k * c j * weilSB (e k) (e j) = c k * ∑ i ∈ s, c i * weilSB (e i) (e k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [weilSB_comm]
      ring
    have hcol : ∑ i ∈ s, c i * c k * weilSB (e i) (e k) = c k * ∑ i ∈ s, c i * weilSB (e i) (e k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp only [Finset.sum_insert hk, Finset.sum_add_distrib]
    rw [hrow, hcol, hself]
    ring

/-- For bumps `u` and `v`, shifting both by the same `s` does not change their pairing: the pairing is stationary. A step of the reflection route. -/
lemma weilSB_shift {u v : ℝ → ℝ} (hu : IsBump a b u) (hv : IsBump a b v) (s : ℝ) :
    weilSB (shift s u) (shift s v) = weilSB u v := by
  unfold weilSB
  rw [show (fun w => shift s u w + shift s v w) = shift s (fun w => u w + v w) from rfl, weilS_shift (hu.add hv),
    weilS_shift hu, weilS_shift hv]

/-- Shifting by `r` and then by `s` is shifting by `s + r`. A step of the reflection route. -/
lemma shift_shift (s r : ℝ) (u : ℝ → ℝ) : shift s (shift r u) = shift (s + r) u := by
  funext w
  simp only [shift]
  congr 1
  ring

/-- The `i`-th translate `g(· − iδ)` of the generator `g`. -/
def trans (g : ℝ → ℝ) (δ : ℝ) (i : ℕ) : ℝ → ℝ := shift ((i : ℝ) * δ) g

/-- The pairing of the generator with its `m`-th translate: the Toeplitz symbol of the stationary form on translate spans. -/
noncomputable def tseq (g : ℝ → ℝ) (δ : ℝ) (m : ℕ) : ℝ := weilSB g (trans g δ m)

/-- If `g` is a bump on `[0, W]` and `δ ≥ 0`, its `i`-th translate with `i ≤ N` is a bump on `[0, W + N δ]`: the
translates of one span sit on one interval. A step of the reflection route. -/
lemma isBump_trans {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) {N : ℕ} (i : ℕ) (hi : i ≤ N) :
    IsBump 0 (W + N * δ) (trans g δ i) := by
  have h := hg.shift ((i : ℝ) * δ)
  refine h.mono (by positivity) ?_
  have : (i : ℝ) * δ ≤ N * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ
  linarith

/-- For `i ≤ j`, the pairing of the `i`-th and the `j`-th translates of a bump `g` is `tseq g δ (j − i)`: it depends only on
the lag. A step of the reflection route. -/
lemma weilSB_trans_le {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) {i j : ℕ} (hij : i ≤ j) :
    weilSB (trans g δ i) (trans g δ j) = tseq g δ (j - i) := by
  have hm : IsBump 0 (W + ((j - i : ℕ) : ℝ) * δ) (trans g δ (j - i)) := isBump_trans hg hδ (N := j - i) (j - i) le_rfl
  have hg' : IsBump 0 (W + ((j - i : ℕ) : ℝ) * δ) g := hg.mono le_rfl (le_add_of_nonneg_right (by positivity))
  have e : trans g δ j = shift ((i : ℝ) * δ) (trans g δ (j - i)) := by
    unfold trans
    rw [shift_shift]
    congr 1
    rw [Nat.cast_sub hij]
    ring
  rw [e, trans, weilSB_shift hg' hm]
  rfl

/-- The pairing of the `i`-th and the `j`-th translates of a bump `g` is entry `(i, j)` of the Toeplitz matrix of
`tseq g δ`. A step of the reflection route. -/
lemma weilSB_trans {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) (N : ℕ) (i j : Fin N) :
    weilSB (trans g δ i) (trans g δ j) = toep N (tseq g δ) i j := by
  unfold toep
  rcases le_total (i : ℕ) j with h | h
  · rw [weilSB_trans_le hg hδ h, show (i : ℕ) - j + ((j : ℕ) - i) = j - i by omega]
  · rw [weilSB_comm, weilSB_trans_le hg hδ h, show (i : ℕ) - j + ((j : ℕ) - i) = i - j by omega]

/-- **The stationary form on a translate span is the Toeplitz form.** For a bump `g` on `[0, W]` and a lag `δ ≥ 0`, the form of
`Σ cᵢ g(· − iδ)` is `cᵀ T c`, `T` the Toeplitz matrix of `tseq g δ`. On the proof path it turns positivity on translate spans
into the matrix statement of Levinson's recursion. -/
theorem weilS_span {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) (N : ℕ) (c : Fin N → ℝ) :
    weilS (fun w => ∑ i : Fin N, c i * trans g δ i w) = c ⬝ᵥ (toep N (tseq g δ) *ᵥ c) := by
  have he : ∀ i : Fin N, IsBump 0 (W + N * δ) (trans g δ i) := fun i => isBump_trans hg hδ i i.isLt.le
  rw [weilS_sum Finset.univ c he]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [weilSB_trans hg hδ N i j]
  ring

/-- **Levinson's recursion for the Weil form.** The stationary form is positive on every nonzero combination of `N + 1` translates
`g(· − iδ)` exactly when `tseq g δ 0 > 0` and the `N` reflection coefficients lie in `(−1, 1)`. On the proof path it is
positivity on a translate span in the coordinates where each new translate is one scalar condition. -/
theorem spanPos_iff_refl {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) (N : ℕ) :
    (∀ c : Fin (N + 1) → ℝ, c ≠ 0 → 0 < weilS (fun w => ∑ i : Fin (N + 1), c i * trans g δ i w)) ↔
      0 < tseq g δ 0 ∧ ∀ k < N, |refl k (tseq g δ)| < 1 := by
  rw [← posDef_toep_iff, posDef_iff_dotProduct_mulVec]
  simp only [weilS_span hg hδ, star_trivial]
  exact ⟨fun h => ⟨toep_isHermitian _ _, fun c hc => h c hc⟩, fun h c hc => h.2 hc⟩

/-- **One step of the recursion.** With the form positive on `N + 1` translates, it is positive on `N + 2` translates exactly when
the `(N + 1)`-th reflection coefficient lies in `(−1, 1)`. On the proof path it is the widening of a translate span by one lag,
with the level below entering through the inverse of its Toeplitz matrix. -/
theorem spanPos_succ_iff {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) (N : ℕ)
    (h : ∀ c : Fin (N + 1) → ℝ, c ≠ 0 → 0 < weilS (fun w => ∑ i : Fin (N + 1), c i * trans g δ i w)) :
    (∀ c : Fin (N + 2) → ℝ, c ≠ 0 → 0 < weilS (fun w => ∑ i : Fin (N + 2), c i * trans g δ i w)) ↔
      |refl N (tseq g δ)| < 1 := by
  rw [spanPos_iff_refl hg hδ N] at h
  rw [spanPos_iff_refl hg hδ (N + 1)]
  constructor
  · exact fun h' => h'.2 N (by omega)
  · intro hN
    refine ⟨h.1, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · exact h.2 k hlt
    · exact hN

/-- If the `N × N` Toeplitz matrix of `tseq g δ` is positive definite, the stationary Weil form is nonnegative on every
combination of the first `N` translates of the bump `g`. It takes the reflection bounds to positivity on a translate span, for
the door `riemannHypothesis_of_reflections`. -/
lemma weilS_span_nonneg {g : ℝ → ℝ} {W δ : ℝ} (hg : IsBump 0 W g) (hδ : 0 ≤ δ) (N : ℕ) (c : Fin N → ℝ)
    (hpd : (toep N (tseq g δ)).PosDef) : 0 ≤ weilS (fun w => ∑ i : Fin N, c i * trans g δ i w) := by
  rw [weilS_span hg hδ]
  by_cases hc : c = 0
  · subst hc
    simp
  · have := hpd.dotProduct_mulVec_pos hc
    rw [star_trivial] at this
    exact this.le

/-! ## The door -/

/-- **Detection on translate spans.** For the family of generators `gen δ` (one per lag `δ > 0`): whenever the stationary form is
negative on some bump of some length, it is negative on some combination of translates `gen δ (· − iδ)` for some lag. On the
proof path it is the approximation input of the reflection route: it carries positivity from the translate spans to every bump. -/
def SpanDetects (gen : ℝ → ℝ → ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ u : ℝ → ℝ, IsBump 0 L u → weilS u < 0 →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∃ c : Fin (N + 1) → ℝ, weilS (fun w => ∑ i : Fin (N + 1), c i * trans (gen δ) δ i w) < 0

/-- Stationary positivity at every length from the reflection bounds of a detecting family of generators. -/
theorem statPos_of_reflections (gen : ℝ → ℝ → ℝ) (hgen : ∀ δ, 0 < δ → ∃ W, IsBump 0 W (gen δ))
    (hd : SpanDetects gen)
    (hr : ∀ δ, 0 < δ → 0 < tseq (gen δ) δ 0 ∧ ∀ k : ℕ, |refl k (tseq (gen δ) δ)| < 1) :
    ∀ L : ℝ, 0 < L → StatPos L := by
  intro L hL u hu
  by_contra hneg
  obtain ⟨δ, hδ, N, c, hc⟩ := hd L hL u hu (lt_of_not_ge hneg)
  obtain ⟨W, hW⟩ := hgen δ hδ
  have hpd : (toep (N + 1) (tseq (gen δ) δ)).PosDef :=
    (posDef_toep_iff _ N).2 ⟨(hr δ hδ).1, fun k _ => (hr δ hδ).2 k⟩
  exact absurd hc (not_lt.2 (weilS_span_nonneg hW hδ.le (N + 1) c hpd))

/-- **The reflection door.** A family of generators with `SpanDetects`, whose translate spans have, at every lag, `tseq > 0` and
every reflection coefficient in `(−1, 1)`, gives Mathlib's `RiemannHypothesis`, through `stability_of_statPos` and
`stability_iff_rh`. On the proof path it is the stationary Weil form's positivity read one lag at a time: each new translate is
one scalar inequality whose data are the pairings of the generator with its translates and the inverse of the matrix below. -/
theorem riemannHypothesis_of_reflections (gen : ℝ → ℝ → ℝ) (hgen : ∀ δ, 0 < δ → ∃ W, IsBump 0 W (gen δ))
    (hd : SpanDetects gen)
    (hr : ∀ δ, 0 < δ → 0 < tseq (gen δ) δ 0 ∧ ∀ k : ℕ, |refl k (tseq (gen δ) δ)| < 1) :
    _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero
    (RH.Window.leaf_of_thesisRH
      (RH.Thesis.TheSwing.stability_iff_rh.mp (stability_of_statPos (statPos_of_reflections gen hgen hd hr))))

end Weil

end RH.LevinsonReflection
#print axioms RH.LevinsonReflection.posDef_fromBlocks₁₁
#print axioms RH.LevinsonReflection.posDef_fin_one
#print axioms RH.LevinsonReflection.posDef_fin_two
#print axioms RH.LevinsonReflection.toep_ends
#print axioms RH.LevinsonReflection.toep_left
#print axioms RH.LevinsonReflection.pred_symm
#print axioms RH.LevinsonReflection.pred_persymm
#print axioms RH.LevinsonReflection.posDef_toep_succ_iff
#print axioms RH.LevinsonReflection.posDef_toep_two_iff
#print axioms RH.LevinsonReflection.posDef_toep_iff
#print axioms RH.LevinsonReflection.weilS_zero
#print axioms RH.LevinsonReflection.weilS_smul
#print axioms RH.LevinsonReflection.weilSB_add_right
#print axioms RH.LevinsonReflection.weilSB_sum_left
#print axioms RH.LevinsonReflection.weilS_sum
#print axioms RH.LevinsonReflection.weilSB_shift
#print axioms RH.LevinsonReflection.weilSB_trans
#print axioms RH.LevinsonReflection.weilS_span
#print axioms RH.LevinsonReflection.spanPos_iff_refl
#print axioms RH.LevinsonReflection.spanPos_succ_iff
#print axioms RH.LevinsonReflection.weilS_span_nonneg
#print axioms RH.LevinsonReflection.statPos_of_reflections
#print axioms RH.LevinsonReflection.riemannHypothesis_of_reflections
