import Mathlib

open Matrix

section Embed
variable {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
  (B : LinearMap.BilinForm ℝ V) (B' : LinearMap.BilinForm ℝ V') {n : ℕ}
  (x : Fin n → V) (x' : Fin n → V') (q α : Fin n → ℝ)

noncomputable def emb : V →ₗ[ℝ] V' := ∑ k, ((α k / q k) • B (x k)).smulRight (x' k)

theorem emb_apply (a : V) : emb B x x' q α a = ∑ k, (α k / q k * B (x k) a) • x' k := by
  simp [emb, LinearMap.sum_apply, LinearMap.smulRight_apply]

theorem emb_isom (hpars : ∀ a b, B a b = ∑ k, B (x k) a * B (x k) b / q k)
    (horth : ∀ k l, k ≠ l → B' (x' k) (x' l) = 0) (hα : ∀ k, α k ^ 2 * B' (x' k) (x' k) = q k)
    (hq : ∀ k, q k ≠ 0) (a b : V) :
    B' (emb B x x' q α a) (emb B x x' q α b) = B a b := by
  rw [emb_apply, emb_apply, hpars]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by rw [horth l k hl]; ring) (by simp)]
  have h1 := hα k
  have h2 := hq k
  field_simp
  rw [← h1]; ring

theorem emb_comm (T : V →ₗ[ℝ] V) (T' : V' →ₗ[ℝ] V') (lam : Fin n → ℝ) (hT : ∀ a b, B (T a) b = B a (T b))
    (hx : ∀ k, T (x k) = lam k • x k) (hx' : ∀ k, T' (x' k) = lam k • x' k) (a : V) :
    emb B x x' q α (T a) = T' (emb B x x' q α a) := by
  rw [emb_apply, emb_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hT, hx k]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hx' k, smul_smul]
  congr 1; ring

theorem emb_basis (horth : ∀ k l, k ≠ l → B (x k) (x l) = 0) (hqx : ∀ k, B (x k) (x k) = q k)
    (hq : ∀ k, q k ≠ 0) (j : Fin n) : emb B x x' q α (x j) = α j • x' j := by
  rw [emb_apply, Finset.sum_eq_single j (fun k _ hk => by rw [horth k j hk]; simp) (by simp), hqx,
    div_mul_cancel₀ _ (hq j)]

end Embed

noncomputable def s : ℝ := Real.sqrt 5
theorem hs : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
theorem s_lt : s < 9 / 4 := by
  rw [s, Real.sqrt_lt' (by norm_num)]; norm_num

noncomputable def K23 : Matrix (Fin 3) (Fin 3) ℝ := !![-1/2, 1, 3/2; 1, 1/3, 4/3; 3/2, 4/3, 2/3]
noncomputable def K67 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1/3, 4/3, 1, 1, 1, 1; 4/3, 1/2, 7/6, 1, 1, 7/6; 1, 7/6, 1/2, 7/6, 1, 7/6;
     1, 1, 7/6, 1/2, 4/3, 1; 1, 1, 1, 4/3, 1/2, 7/6; 1, 7/6, 7/6, 1, 7/6, 1/2]
def B23T : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 3; 0, 1, 2; 1, 1, 1]ᵀ
def B67T : Matrix (Fin 6) (Fin 6) ℝ :=
  !![1, 2, 0, 0, 0, 0; 1, 0, 1, 0, 0, 1; 0, 1, 0, 1, 0, 1; 0, 0, 1, 0, 2, 0; 0, 0, 0, 2, 0, 1; 0, 1, 1, 0, 1, 0]ᵀ

noncomputable def x23 : Fin 3 → Fin 3 → ℝ := ![![2, 3, 6], ![3 + 3 * s, -9 - 3 * s, 6], ![3 - 3 * s, -9 + 3 * s, 6]]
noncomputable def x67 : Fin 3 → Fin 6 → ℝ :=
  ![![1, 2, 2, 2, 2, 2], ![-12/5 * s, -6 + 18/5 * s, 6, -3 - 3/5 * s, -3 - 3/5 * s, 6],
    ![12/5 * s, -6 - 18/5 * s, 6, -3 + 3/5 * s, -3 + 3/5 * s, 6]]
noncomputable def q23 : Fin 3 → ℝ := ![121, -195 - 57 * s, -195 + 57 * s]
noncomputable def q67 : Fin 3 → ℝ := ![121, -162 + 42 * s, -162 - 42 * s]
noncomputable def lam : Fin 3 → ℝ := ![3, (-1 + s) / 2, (-1 - s) / 2]
noncomputable def α : Fin 3 → ℝ := ![1, Real.sqrt (5 / 2 + s), Real.sqrt (5 / 2 - s)]

theorem q23_ne : ∀ k, q23 k ≠ 0 := by
  intro k; fin_cases k <;> simp [q23] <;> nlinarith [s_pos, s_lt]

theorem inv1 : 1 / (-195 - 57 * s) = (-195 + 57 * s) / 21780 := by
  rw [div_eq_div_iff (by nlinarith [s_pos]) (by norm_num)]; linear_combination 3249 * hs
theorem inv2 : 1 / (-195 + 57 * s) = (-195 - 57 * s) / 21780 := by
  rw [div_eq_div_iff (by nlinarith [s_pos, s_lt]) (by norm_num)]; linear_combination 3249 * hs

theorem pars23 (a b : Fin 3 → ℝ) : toBilin' K23 a b =
    ∑ k, toBilin' K23 (x23 k) a * toBilin' K23 (x23 k) b / q23 k := by
  rw [Fin.sum_univ_three, show q23 0 = 121 from rfl, show q23 1 = -195 - 57 * s from rfl,
    show q23 2 = -195 + 57 * s from rfl, div_eq_mul_one_div _ (-195 - 57 * s),
    div_eq_mul_one_div _ (-195 + 57 * s), inv1, inv2]
  simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, K23, x23]
  linear_combination (1538757/2*a 0*b 0 + 113256*a 1*b 0 - 626175/2*a 2*b 0 + 113256*a 0*b 1 - 252648*a 1*b 1
    + 88572*a 2*b 1 - 626175/2*a 0*b 2 + 88572*a 1*b 2 + 120153/2*a 2*b 2) / 2635380 * hs


theorem orth23 : ∀ k l, k ≠ l → toBilin' K23 (x23 k) (x23 l) = 0 := by
  intro k l h
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl h
    | (simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, K23, x23]
       first | linear_combination (39/2 : ℝ) * hs | linear_combination (-39/2 : ℝ) * hs | linear_combination (0 : ℝ) * hs)

theorem norm23 : ∀ k, toBilin' K23 (x23 k) (x23 k) = q23 k := by
  intro k
  fin_cases k <;> simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, K23, x23, q23] <;>
    first | linear_combination (39/2 : ℝ) * hs | linear_combination (-39/2 : ℝ) * hs | linear_combination (0 : ℝ) * hs

theorem orth67 : ∀ k l, k ≠ l → toBilin' K67 (x67 k) (x67 l) = 0 := by
  intro k l h
  fin_cases k <;> fin_cases l <;> first
    | exact absurd rfl h
    | (simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, K67, x67]
       first | linear_combination (81/5 : ℝ) * hs | linear_combination (-81/5 : ℝ) * hs | linear_combination (0 : ℝ) * hs)

theorem norm67 : ∀ k, toBilin' K67 (x67 k) (x67 k) = q67 k := by
  intro k
  fin_cases k <;> simp [Matrix.toBilin'_apply', dotProduct, mulVec, Fin.sum_univ_succ, K67, x67, q67] <;>
    first | linear_combination (81/5 : ℝ) * hs | linear_combination (-81/5 : ℝ) * hs | linear_combination (0 : ℝ) * hs

theorem eig23 : ∀ k, B23T *ᵥ x23 k = lam k • x23 k := by
  intro k; funext i
  fin_cases k <;> fin_cases i <;> simp [B23T, x23, lam, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first | linear_combination (3/2 : ℝ) * hs | linear_combination (-3/2 : ℝ) * hs | linear_combination (0 : ℝ) * hs

theorem eig67 : ∀ k, B67T *ᵥ x67 k = lam k • x67 k := by
  intro k; funext i
  fin_cases k <;> fin_cases i <;> simp [B67T, x67, lam, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    first | linear_combination (6/5 : ℝ) * hs | linear_combination (-6/5 : ℝ) * hs | linear_combination (9/5 : ℝ) * hs | linear_combination (-9/5 : ℝ) * hs | linear_combination (3/10 : ℝ) * hs | linear_combination (-3/10 : ℝ) * hs | linear_combination (0 : ℝ) * hs

def fr67 : Fin 6 → Fin 6 := ![0, 1, 5, 4, 3, 2]

theorem fricke67 : ∀ k, (fun i => x67 k (fr67 i)) = x67 k := by
  intro k; funext i; fin_cases k <;> fin_cases i <;> simp [x67, fr67]

theorem alpha_sq : ∀ k, α k ^ 2 * q67 k = q23 k := by
  intro k
  fin_cases k
  · show (1 : ℝ) ^ 2 * 121 = 121
    norm_num
  · show Real.sqrt (5 / 2 + s) ^ 2 * (-162 + 42 * s) = -195 - 57 * s
    rw [Real.sq_sqrt (by nlinarith [s_pos])]; linear_combination 42 * hs
  · show Real.sqrt (5 / 2 - s) ^ 2 * (-162 - 42 * s) = -195 + 57 * s
    rw [Real.sq_sqrt (by nlinarith [s_lt])]; linear_combination 42 * hs

#print axioms orth23
#print axioms norm23
#print axioms orth67
#print axioms norm67
#print axioms eig23
#print axioms eig67
#print axioms fricke67
#print axioms alpha_sq
