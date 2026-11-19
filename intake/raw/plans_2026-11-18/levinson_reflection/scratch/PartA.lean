import Mathlib

open Matrix

namespace RH.LevinsonReflection

/-- The `N × N` symmetric Toeplitz matrix of `t`: entry `(i, j)` is `t |i − j|`. -/
def toep (N : ℕ) (t : ℕ → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j => t ((i : ℕ) - j + ((j : ℕ) - i))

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

lemma leftFun_injective (k : ℕ) : Function.Injective (leftFun k) := by
  intro a b h
  rcases a with i | i <;> rcases b with j | j <;> simp only [leftFun, Fin.mk.injEq] at h
  · exact congrArg _ (Fin.ext (by omega))
  · omega
  · omega
  · exact congrArg _ (Subsingleton.elim i j)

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

lemma quad_apply {m n : Type*} [Fintype m] (B : Matrix m n ℝ) (X : Matrix m m ℝ) (a b : n) :
    (Bᴴ * X * B) a b = ∑ i, ∑ j, B i a * X i j * B j b := by
  simp only [mul_apply, conjTranspose_apply, star_trivial, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma toep_rev (k : ℕ) (t : ℕ → ℝ) : (toep k t).submatrix Fin.revPerm Fin.revPerm = toep k t := by
  ext i j
  simp only [submatrix_apply, Fin.revPerm_apply, toep, Fin.val_rev]
  congr 1
  omega

lemma toep_inv_rev (k : ℕ) (t : ℕ → ℝ) (i j : Fin k) :
    (toep k t)⁻¹ (Fin.rev i) (Fin.rev j) = (toep k t)⁻¹ i j := by
  have h := inv_submatrix_equiv (toep k t) Fin.revPerm Fin.revPerm
  rw [toep_rev] at h
  have := congrFun (congrFun h i) j
  simpa [submatrix_apply] using this.symm

lemma pred_symm (k : ℕ) (t : ℕ → ℝ) : pred k t 1 0 = pred k t 0 1 := by
  have hX := (toep_isHermitian k t).inv
  unfold pred
  rw [quad_apply, quad_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := hX.apply i j
  rw [star_trivial] at h
  rw [h]
  ring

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

lemma toep_castSucc (n : ℕ) (t : ℕ → ℝ) :
    (toep (n + 1) t).submatrix Fin.castSucc Fin.castSucc = toep n t := by
  ext i j
  simp [toep]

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

end RH.LevinsonReflection
