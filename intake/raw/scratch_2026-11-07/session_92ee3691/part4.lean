
/-! # Part 4. The transition map `23 → 67` (2026-11-06)

Tom: "Yes, 23 → 67 map". A `CascadeBridge` transition map between the normalised levels `N23` and `N67` (Part 3): a linear
`e : ℝ³ → ℝ⁶` that is an isometry of the Hodge forms (`e_B`), carries the photon to the photon (`e_H`), commutes with
Fricke (`e_F`) and with the Hecke operator `T₂` (`e_T`). NOTES_M8 §4 item 3 expected `e_T` to fail between prime levels; it
does not here: the `T₂`-spectrum of level 23 is `{3, φ⁻¹, −φ}` (photon + the golden pair, roots of `x² + x − 1`) and both
golden eigenvalues occur at level 67 (with Fricke-even eigenvectors), so the photon and golden eigenlines map to the
photon and golden eigenlines. Construction (`emb`, generic): `e(a) = Σₖ (αₖ/qₖ) B₂₃(xₖ, a) x'ₖ` over `T₂`-eigenvectors
`xₖ` at 23 and `x'ₖ` at 67 with the same eigenvalues; `qₖ = B₂₃(xₖ, xₖ)`, `αₖ² B₆₇(x'ₖ, x'ₖ) = qₖ`:
`α = (1, √(5/2 + √5), √(5/2 − √5))` (not in `ℚ(√5)`). Facts: Parseval at 23 (`pars23`), orthogonality and norms at 23 and
67, the eigenvector equations, Fricke-evenness at 67, `αₖ² q'ₖ = qₖ`; the `√5` identities closed by `linear_combination c * hs`
with exact coefficients `c` from Sage (proof hints only; the kernel checks every identity). The other directions at 67
(eigenvalue 2 and the pair `(−3 ± √5)/2`) are orthogonal to the image. -/

namespace RH.Plans.FillM8.Map23

open Matrix RH.WeilCS RH.CascadeBridge RH.EsTower RH.Plans.FillM8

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


/-! ## The bridge to the normalised levels -/

theorem K23_eq : (c23.toLevelData (by norm_num) (by norm_num) good23).K = K23 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LevelData.K, LevelData.μ, BrandtCert.toLevelData, Jm, lap, K23, c23, mkMat, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal, Matrix.one_apply] <;> norm_num

theorem K67_eq : (c67.toLevelData (by norm_num) (by norm_num) good67).K = K67 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LevelData.K, LevelData.μ, BrandtCert.toLevelData, Jm, lap, K67, c67, mkMat, Matrix.mul_apply,
      Fin.sum_univ_succ, Matrix.diagonal, Matrix.one_apply] <;> norm_num

theorem N23_B (x y : Fin 3 → ℝ) : N23.B x y = toBilin' K23 x y := by
  show (c23.toLevelData (by norm_num) (by norm_num) good23).form x y = _
  rw [LevelData.form_eq, K23_eq, Matrix.toBilin'_apply']

theorem N67_B (x y : Fin 6 → ℝ) : N67.B x y = toBilin' K67 x y := by
  show (c67.toLevelData (by norm_num) (by norm_num) good67).form x y = _
  rw [LevelData.form_eq, K67_eq, Matrix.toBilin'_apply']

theorem N23_T (x : Fin 3 → ℝ) : N23.T 2 x = B23T *ᵥ x := by
  show Matrix.toLin' ((Matrix.of c23.B).map (Int.cast : ℤ → ℝ))ᵀ x = _
  rw [Matrix.toLin'_apply]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [B23T, c23, mkMat]

theorem N67_T (x : Fin 6 → ℝ) : N67.T 2 x = B67T *ᵥ x := by
  show Matrix.toLin' ((Matrix.of c67.B).map (Int.cast : ℤ → ℝ))ᵀ x = _
  rw [Matrix.toLin'_apply]; congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [B67T, c67, mkMat]

theorem N23_F (x : Fin 3 → ℝ) : N23.F x = x := by
  show (fun i => x (c23.fr i)) = x
  funext i; fin_cases i <;> rfl

theorem N67_F (x : Fin 6 → ℝ) : N67.F x = fun i => x (fr67 i) := by
  show (fun i => x (c67.fr i)) = _
  funext i; fin_cases i <;> rfl

theorem N23_H : N23.H = (83 / 11 : ℝ) • x23 0 := by
  show (166 / (((23 : ℕ) : ℝ) - 1)) • (fun i => ((c23.mass i : ℤ) : ℝ)) = _
  funext i; fin_cases i <;> simp [c23, x23] <;> norm_num

theorem N67_H : N67.H = (83 / 11 : ℝ) • x67 0 := by
  show (166 / (((67 : ℕ) : ℝ) - 1)) • (fun i => ((c67.mass i : ℤ) : ℝ)) = _
  funext i; fin_cases i <;> simp [c67, x67] <;> norm_num

/-- **The transition map `23 → 67`.** A linear map from the normalised level-23 model to the normalised level-67 model
that is an isometry of the Hodge forms, carries the photon to the photon, and commutes with Fricke and with `T₂`:
the fields `e_B`, `e_H`, `e_F`, `e_T` of `CascadeBridge` for the step `23 ≤ 67`. -/
theorem map23_67 : ∃ e : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 6 → ℝ),
    (∀ a b, N67.B (e a) (e b) = N23.B a b) ∧ e N23.H = N67.H ∧
    (∀ v, e (N23.F v) = N67.F (e v)) ∧ ∀ v, e (N23.T 2 v) = N67.T 2 (e v) := by
  refine ⟨emb (toBilin' K23) x23 x67 q23 α, fun a b => ?_, ?_, fun v => ?_, fun v => ?_⟩
  · rw [N67_B, N23_B]
    exact emb_isom _ _ _ _ _ _ pars23 orth67 (fun k => by rw [norm67]; exact alpha_sq k) q23_ne a b
  · rw [N23_H, map_smul, emb_basis _ _ _ _ _ orth23 norm23 q23_ne 0, N67_H]
    simp [α]
  · erw [N23_F, N67_F]
    have h := emb_comm (toBilin' K23) x23 x67 q23 α LinearMap.id
      (LinearMap.funLeft ℝ ℝ fr67) (fun _ => 1) (fun _ _ => rfl) (fun k => by simp)
      (fun k => by
        show (fun i => x67 k (fr67 i)) = (1 : ℝ) • x67 k
        rw [one_smul]; exact fricke67 k) v
    exact h
  · erw [N23_T, N67_T]
    have hT : ∀ a b, toBilin' K23 (toLin' B23T a) b = toBilin' K23 a (toLin' B23T b) := by
      intro a b
      have := N23.T_selfAdj 2 rfl a b
      erw [N23_B, N23_B, N23_T, N23_T] at this
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply]; exact this
    have h := emb_comm (toBilin' K23) x23 x67 q23 α (toLin' B23T) (toLin' B67T) lam hT
      (fun k => by rw [Matrix.toLin'_apply]; exact eig23 k) (fun k => by rw [Matrix.toLin'_apply]; exact eig67 k) v
    exact h

end RH.Plans.FillM8.Map23
