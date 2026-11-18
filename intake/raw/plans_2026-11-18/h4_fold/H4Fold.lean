-- rh-lean's own (2026-11-18). Tom: "read the latest paper in litearutre and apply to lean"; "its the code and the 9th
-- eignvalue adn the countring functions vs heck adn L functions"; "look at all 3".
-- Source: literature/papers/E8toH4fold.pdf, J. G. Moxness, "The 3D Visualization of E8 using an H4 Folding Matrix" (2014).
-- Compile: `lake env lean intake/raw/plans_2026-11-18/h4_fold/H4Fold.lean`. Intake only: not built, not in the DAG.
import Vendor.Nov02.E8Hodge
import Theorems.Thm_GoldenIcosian_e8_twisted_trace
import Theorems.Thm_GoldenIcosian_R_mulPhi
import Theorems.Thm_GoldenIcosian_R_twice
import Theorems.Thm_GoldenIcosian_R_injective_phi
import Theorems.Thm_GoldenIcosian_roots_nodup
import Theorems.Thm_GoldenIcosian_Uset_ncard
import Theorems.Thm_GoldenIcosian_units_length
import Theorems.Thm_RH_Connect_E8Arithmetic_mckay_marks

set_option autoImplicit false

namespace RH.Connect.H4Fold

open Matrix CartanMatrix Real

/-! ## 1. The folding matrix (eq. (1)), its eigenvectors (eqs. (5), (6)) and determinant -/

/-- Moxness's matrix, eq. (1), with the big golden ratio `Φ` written `t` and the small one `ϕ = 1/Φ` written `t - 1`;
eq. (1) is `t = φ`, its Galois conjugate `t = ψ`. -/
noncomputable def foldMat (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![t, 0, 0, 0, (t - 1) ^ 2, 0, 0, 0;
     0, t - 1, 1, 0, 0, -(t - 1), 1, 0;
     0, 1, 0, t - 1, 0, 1, 0, -(t - 1);
     0, 0, t - 1, 1, 0, 0, -(t - 1), 1;
     (t - 1) ^ 2, 0, 0, 0, t, 0, 0, 0;
     0, -(t - 1), 1, 0, 0, t - 1, 1, 0;
     0, 1, 0, -(t - 1), 0, 1, 0, t - 1;
     0, 0, -(t - 1), 1, 0, 0, t - 1, 1]

/-- Eq. (1). -/
noncomputable def H4fold : Matrix (Fin 8) (Fin 8) ℝ := foldMat goldenRatio

/-- `H4fold = H4foldᵀ` (the line under eq. (1)). -/
theorem foldMat_transpose (t : ℝ) : (foldMat t)ᵀ = foldMat t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The quaternion quadrants: `foldMat t = [[A, B], [B, A]]`. -/
theorem foldMat_blocks (t : ℝ) (i j : Fin 4) :
    foldMat t (Fin.natAdd 4 i) (Fin.natAdd 4 j) = foldMat t (Fin.castAdd 4 i) (Fin.castAdd 4 j) ∧
    foldMat t (Fin.natAdd 4 i) (Fin.castAdd 4 j) = foldMat t (Fin.castAdd 4 i) (Fin.natAdd 4 j) := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- Eq. (6). -/
def eVec : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 1, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 1;
     0, 1, 1, 0, 0, 1, 1, 0;
     1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 1, -1, 0, 0, -1, 1;
     0, 0, -1, -1, 0, 0, 1, 1;
     0, -1, 0, 0, 0, 1, 0, 0;
     -1, 0, 0, 0, 1, 0, 0, 0]

/-- Eq. (6) over `ℝ`. -/
noncomputable def eVecR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix eVec

/-- Eq. (5): `eVal = 2 {ST, ϕ ST}`, `ST = {-1, 1, 1, 1}`. -/
noncomputable def eVal (t : ℝ) : Fin 8 → ℝ :=
  ![-2, 2, 2, 2, -2 * (t - 1), 2 * (t - 1), 2 * (t - 1), 2 * (t - 1)]

/-- Eqs. (5)–(6): the **rows** of `eVec` are eigenvectors of the fold, with the eigenvalues `eVal`. -/
theorem eVec_mul (t : ℝ) (ht : t ^ 2 = t + 1) : eVecR * foldMat t = diagonal (eVal t) * eVecR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eVecR, eVec, foldMat, eVal, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    first | ring1 | linear_combination ht | linear_combination -ht

/-- The rows of `eVec` are orthogonal. -/
theorem eVec_mul_transpose : eVec * eVecᵀ = diagonal ![4, 2, 4, 2, 4, 4, 2, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eVec, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.diagonal]

theorem eVec_det_ne_zero : eVec.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det eVec_mul_transpose
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, h0] at h
  simp [Fin.prod_univ_eight] at h

theorem eVecR_det_ne_zero : eVecR.det ≠ 0 := by
  rw [eVecR, ← RingHom.map_det, eq_intCast]
  exact Int.cast_ne_zero.2 eVec_det_ne_zero

/-- The paper's `H4fold = eVecᵀ · Diag(eVal) · (eVecᵀ)⁻¹`. -/
theorem foldMat_eq_conj (t : ℝ) (ht : t ^ 2 = t + 1) :
    foldMat t = eVecRᵀ * diagonal (eVal t) * (eVecRᵀ)⁻¹ := by
  have hu : IsUnit eVecRᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 eVecR_det_ne_zero
  have h : foldMat t * eVecRᵀ = eVecRᵀ * diagonal (eVal t) := by
    have := congrArg Matrix.transpose (eVec_mul t ht)
    simpa [Matrix.transpose_mul, foldMat_transpose, Matrix.diagonal_transpose] using this
  rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- `det H4fold`, as a function of `t`: the product of the eigenvalues, `256 ϕ⁴`. -/
theorem det_foldMat (t : ℝ) (ht : t ^ 2 = t + 1) : (foldMat t).det = 256 * (t - 1) ^ 4 := by
  have h := congrArg Matrix.det (eVec_mul t ht)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
  have h2 : (foldMat t).det = ∏ i, eVal t i := mul_left_cancel₀ eVecR_det_ne_zero (h.trans (mul_comm _ _))
  rw [h2]; simp [eVal, Fin.prod_univ_eight]; ring

/-- The paper's form of the determinant, `(4ϕ)³ (Φ² − ϕ⁴) = 256 ϕ⁴`. -/
theorem paper_det_form (t : ℝ) (ht : t ^ 2 = t + 1) :
    (4 * (t - 1)) ^ 3 * (t ^ 2 - (t - 1) ^ 4) = 256 * (t - 1) ^ 4 := by
  linear_combination (-64 * t ^ 5 + 384 * t ^ 4 - 960 * t ^ 3 + 1216 * t ^ 2 - 768 * t + 192) * ht

theorem det_H4fold_ne_zero : H4fold.det ≠ 0 := by
  rw [H4fold, det_foldMat _ goldenRatio_sq]
  have : goldenRatio - 1 ≠ 0 := by linarith [one_lt_goldenRatio]
  positivity

/-- Against the paper's "`Det(H4fold / Det) ≈ 0`, suggesting the rows and columns … not independent": dividing by the
determinant `d` gives determinant `d⁻⁷`, which is not `0`; the matrix is invertible. -/
theorem det_div_det : (H4fold.det⁻¹ • H4fold).det = H4fold.det⁻¹ ^ 7 ∧
    (H4fold.det⁻¹ • H4fold).det ≠ 0 ∧ IsUnit H4fold := by
  have hd := det_H4fold_ne_zero
  have h7 : (H4fold.det⁻¹ • H4fold).det = H4fold.det⁻¹ ^ 7 := by
    rw [Matrix.det_smul, Fintype.card_fin]; field_simp
  exact ⟨h7, by rw [h7]; exact pow_ne_zero _ (inv_ne_zero hd),
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)⟩

/-- The swap of the two quaternion halves. -/
def swapHalves : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => if (j : ℕ) = ((i : ℕ) + 4) % 8 then 1 else 0

/-- Not in the paper: `foldMat t ² = (6 − 2t)·1 + (2t − 2)·J` for `t² = t + 1`, `J` the swap of the two quaternion
halves (at `t = Φ`: `(5 − √5)·1 + 2ϕ·J`). -/
theorem foldMat_sq (t : ℝ) (ht : t ^ 2 = t + 1) :
    foldMat t * foldMat t = (6 - 2 * t) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + (2 * t - 2) • swapHalves := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMat, swapHalves, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    first | ring1 | linear_combination 2 * ht | linear_combination (-2) * ht | linear_combination (2 * t - 2) * ht | linear_combination (t ^ 2 - 3 * t + 5) * ht

/-! ## 2. The simple roots (eqs. (7), (8)) and the root coordinates -/

/-- `2 · E8srm`, eq. (7). -/
def srm2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -2, 0, 0, 0, 0, 0, 0;
     0, 2, -2, 0, 0, 0, 0, 0;
     0, 0, 2, -2, 0, 0, 0, 0;
     0, 0, 0, 2, -2, 0, 0, 0;
     -1, -1, -1, -1, -1, -1, -1, -1;
     0, 0, 0, 0, 0, 2, 2, 0;
     0, 0, 0, 0, 2, -2, 0, 0;
     0, 0, 0, 0, 0, 2, -2, 0]

/-- Appendix A's Cartan matrix (the paper's node order, Fig. 7). -/
def cartanM : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, -1, 2, 0, 0, -1, 0;
     0, 0, 0, 0, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, -1, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

/-- Eq. (8): `E8Cartan = E8srm · E8srmᵀ`. -/
theorem srm_cartan : srm2 * srm2ᵀ = 4 • cartanM := by decide +kernel

/-- Bourbaki node `i` is the paper's node `nodeMap i`. -/
def nodeMap : Fin 8 → Fin 8 := ![4, 7, 5, 6, 3, 2, 1, 0]

/-- The paper's Cartan matrix is Mathlib's `E₈` after renumbering the nodes. -/
theorem cartanM_eq_E8 : cartanM.submatrix nodeMap nodeMap = E₈ := by decide +kernel

/-- Eq. (9), doubled: the paper's coordinates `2x` of the vector with Bourbaki simple-root coordinates `v`. -/
def toSRE (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => ∑ i, v i * srm2 (nodeMap i) k

theorem toSRE_norm (v : Fin 8 → ℤ) : ∑ k, toSRE v k ^ 2 = 4 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [toSRE, srm2, nodeMap, E₈, dotProduct, mulVec, Fin.sum_univ_eight]; ring

/-- The paper's real coordinates of the vector with simple-root coordinates `v`. -/
noncomputable def sreR (v : Fin 8 → ℤ) : Fin 8 → ℝ := fun k => (toSRE v k : ℝ) / 2

/-- The 112 integer roots of `D₈`, doubled. -/
def d8Roots : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if i < j then [2, -2].flatMap fun a => [2, -2].map fun b =>
      fun k => if k = i then a else if k = j then b else 0
    else []

/-- The 128 vectors `(±1, …, ±1)` (doubled `(±½)⁸`) with an even number of plus signs. -/
def halfRoots : List (Fin 8 → ℤ) :=
  ((List.range 256).map fun m : ℕ => fun k : Fin 8 => if (m / 2 ^ (k : ℕ)) % 2 = 1 then (1 : ℤ) else -1).filter
    fun w => decide (((List.finRange 8).filter fun k => w k = 1).length % 2 = 0)

/-- Sec. II: the roots of `E₈` in the paper's coordinates are `D₈`'s 112 and the 128 half-integer vectors with an even
number of plus signs. -/
theorem sre_roots_perm : (RH.E8Hodge.rootList.map toSRE).Perm (d8Roots ++ halfRoots) := by decide +kernel

/-! ## 3. The fold onto the record's icosians -/

/-- The first four rows of the fold, as a quaternion. -/
noncomputable def topQ (t : ℝ) (x : Fin 8 → ℝ) : Quaternion ℝ :=
  ⟨(foldMat t *ᵥ x) 0, (foldMat t *ᵥ x) 1, (foldMat t *ᵥ x) 2, (foldMat t *ᵥ x) 3⟩

@[simp] theorem topQ_re (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).re = (foldMat t *ᵥ x) 0 := rfl
@[simp] theorem topQ_imI (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imI = (foldMat t *ᵥ x) 1 := rfl
@[simp] theorem topQ_imJ (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imJ = (foldMat t *ᵥ x) 2 := rfl
@[simp] theorem topQ_imK (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imK = (foldMat t *ᵥ x) 3 := rfl

/-- The fold on doubled coordinates `w`, in the record's encoding `(a, b) ↦ (a + bφ)/2`: with `s = w₁ + w₂`,
`d = w₁ − w₂`, coordinate `k` is `(τd)ₖ + φ (σs)ₖ`. -/
def foldZ (w : Fin 8 → ℤ) : GoldenIcosian.Q8 :=
  ⟨(w 0 - w 4, w 0 + w 4), (w 1 - w 5, w 2 + w 6), (w 3 - w 7, w 1 + w 5), (w 2 - w 6, w 3 + w 7)⟩

/-- The fold at any root `t` of `t² = t + 1`, read in the record's icosians: `R t (foldZ w) = (t/2) · topQ t w`. At
`t = φ` it is Moxness's fold; at `t = ψ` its Galois conjugate. -/
theorem fold_real (t : ℝ) (ht : t ^ 2 = t + 1) (w : Fin 8 → ℤ) :
    GoldenIcosian.R t (foldZ w) = (t / 2) • topQ t (fun i => (w i : ℝ)) := by
  ext
  · simp [GoldenIcosian.R, GoldenIcosian.cv, foldZ, foldMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    linear_combination (-((w 0 : ℝ) + (t - 1) * w 4) / 2) * ht
  · simp [GoldenIcosian.R, GoldenIcosian.cv, foldZ, foldMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    linear_combination (-((w 1 : ℝ) - w 5) / 2) * ht
  · simp [GoldenIcosian.R, GoldenIcosian.cv, foldZ, foldMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    linear_combination (-((w 3 : ℝ) - w 7) / 2) * ht
  · simp [GoldenIcosian.R, GoldenIcosian.cv, foldZ, foldMat, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
    linear_combination (-((w 2 : ℝ) - w 6) / 2) * ht

/-- On every vector of the lattice the fold's coordinates are even: `foldZ (toSRE v)` is twice an icosian. -/
theorem fold_even (v : Fin 8 → ℤ) : (foldZ (toSRE v)).half.twice = foldZ (toSRE v) := by
  simp only [foldZ, toSRE, GoldenIcosian.Q8.half, GoldenIcosian.Q8.twice, GoldenIcosian.halfZ, Fin.sum_univ_eight,
    srm2, nodeMap, Prod.mk_add_mk, GoldenIcosian.Q8.mk.injEq, Prod.mk.injEq]
  simp
  omega

/-- **The fold sends the 240 roots of `E₈` onto the record's 240 icosian roots** (`GoldenIcosian.roots`, the 120 units
and `φ ·` the 120 units). -/
theorem fold_roots_perm :
    (RH.E8Hodge.rootList.map fun v => (foldZ (toSRE v)).half).Perm GoldenIcosian.roots := by decide +kernel

theorem topQ_smul (t c : ℝ) (x : Fin 8 → ℝ) : topQ t (c • x) = c • topQ t x := by
  ext <;> simp [Matrix.mulVec_smul]

theorem inv_gold_eq : goldenRatio⁻¹ = goldenRatio - 1 := by
  rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]

/-- The fold of a lattice vector is `2ϕ` times its icosian. -/
theorem fold_key (v : Fin 8 → ℤ) :
    topQ goldenRatio (sreR v) = (2 * (goldenRatio - 1)) • GoldenIcosian.R goldenRatio (foldZ (toSRE v)).half := by
  have hφ : goldenRatio ≠ 0 := goldenRatio_ne_zero
  have hsre : sreR v = (1 / 2 : ℝ) • (fun i => ((toSRE v i : ℤ) : ℝ)) := by
    ext i; simp [sreR]; ring
  have h1 := fold_real goldenRatio goldenRatio_sq (toSRE v)
  have h2 : GoldenIcosian.R goldenRatio (foldZ (toSRE v)) =
      (2 : ℝ) • GoldenIcosian.R goldenRatio (foldZ (toSRE v)).half := by
    conv_lhs => rw [← fold_even v]
    exact GoldenIcosian.R_twice _ _
  have h3 : topQ goldenRatio (fun i => ((toSRE v i : ℤ) : ℝ)) =
      (2 / goldenRatio) • GoldenIcosian.R goldenRatio (foldZ (toSRE v)) := by
    rw [h1, smul_smul, show 2 / goldenRatio * (goldenRatio / 2) = 1 by field_simp, one_smul]
  rw [hsre, topQ_smul, h3, h2, smul_smul, smul_smul]
  congr 1
  rw [show (2 : ℝ) * (goldenRatio - 1) = 2 * goldenRatio⁻¹ by rw [inv_gold_eq]]; ring

/-- **Secs. I and VI of the paper.** The first four rows of `H4fold`, applied to the roots of `E₈` (`vᵀ E₈ v = 2`, in the
paper's coordinates), give exactly the record's unit icosians `Uset φ` scaled by `2` together with `Uset φ` scaled by
`2ϕ`. -/
theorem fold_image :
    (fun v => topQ goldenRatio (sreR v)) '' {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} =
      (fun u => (2 : ℝ) • u) '' GoldenIcosian.Uset goldenRatio ∪
        (fun u => (2 * (goldenRatio - 1)) • u) '' GoldenIcosian.Uset goldenRatio := by
  have hgold : 2 * (goldenRatio - 1) * goldenRatio = 2 := by linear_combination 2 * goldenRatio_sq
  rw [RH.E8Hodge.roots_eq_rootList]
  ext q
  simp only [Set.mem_image, Set.mem_union, Set.mem_ofPred_eq, GoldenIcosian.Uset]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [fold_key]
    have hmem : (foldZ (toSRE v)).half ∈ GoldenIcosian.roots :=
      fold_roots_perm.subset (List.mem_map_of_mem hv)
    simp only [GoldenIcosian.roots, List.mem_append, List.mem_map] at hmem
    rcases hmem with hu | ⟨u, hu, hEq⟩
    · exact Or.inr ⟨_, ⟨_, hu, rfl⟩, rfl⟩
    · refine Or.inl ⟨GoldenIcosian.R goldenRatio u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← hEq, GoldenIcosian.R_mulPhi _ goldenRatio_sq, smul_smul, hgold]
  · rintro (⟨x, ⟨u, hu, rfl⟩, rfl⟩ | ⟨x, ⟨u, hu, rfl⟩, rfl⟩)
    · have hr : u.mulPhi ∈ GoldenIcosian.roots := by
        simp only [GoldenIcosian.roots, List.mem_append, List.mem_map]; exact Or.inr ⟨u, hu, rfl⟩
      obtain ⟨v, hv, hEq⟩ := List.mem_map.1 (fold_roots_perm.symm.subset hr)
      refine ⟨v, hv, ?_⟩
      rw [fold_key, hEq, GoldenIcosian.R_mulPhi _ goldenRatio_sq, smul_smul, hgold]
    · have hr : u ∈ GoldenIcosian.roots := by
        simp only [GoldenIcosian.roots, List.mem_append]; exact Or.inl hu
      obtain ⟨v, hv, hEq⟩ := List.mem_map.1 (fold_roots_perm.symm.subset hr)
      exact ⟨v, hv, by rw [fold_key, hEq]⟩

/-- The fold is one to one on the roots. -/
theorem fold_injOn : Set.InjOn (fun v => topQ goldenRatio (sreR v)) {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} := by
  rw [RH.E8Hodge.roots_eq_rootList]
  intro v hv v' hv' h
  have hnd : (RH.E8Hodge.rootList.map fun v => (foldZ (toSRE v)).half).Nodup :=
    fold_roots_perm.nodup_iff.2 GoldenIcosian.roots_nodup
  apply List.inj_on_of_nodup_map hnd hv hv'
  have hc : (2 * (goldenRatio - 1)) ≠ 0 := by linarith [one_lt_goldenRatio]
  simp only [fold_key] at h
  exact GoldenIcosian.R_injective_phi (smul_right_injective _ hc h)

/-! ## 4. The counting function: `E₈`'s count is the icosian count on a trace slice -/

theorem e8norm_twice (p : GoldenIcosian.Q8) : GoldenIcosian.e8norm p.twice = 4 * GoldenIcosian.e8norm p := by
  simp [GoldenIcosian.e8norm, GoldenIcosian.Q8.twice]; ring

/-- The icosian of a lattice vector has record norm twice the vector's `E₈` norm. -/
theorem e8norm_fold (v : Fin 8 → ℤ) :
    GoldenIcosian.e8norm (foldZ (toSRE v)).half = 2 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  have h1 := e8norm_twice (foldZ (toSRE v)).half
  rw [fold_even] at h1
  have h2 : GoldenIcosian.e8norm (foldZ (toSRE v)) = 2 * ∑ k, toSRE v k ^ 2 := by
    simp [GoldenIcosian.e8norm, foldZ, Fin.sum_univ_eight]; ring
  rw [h2, toSRE_norm] at h1
  linarith

/-- **The counting function through the fold.** For every `v : ℤ⁸`, with `p = (foldZ (toSRE v)).half`, `vᵀ E₈ v` is
twice the sum of the squared norms of `p` at `φ` and at `ψ`, weighted by `2/(5 + √5)` and `2/(5 − √5)` (the sealed
`GoldenIcosian.e8_twisted_trace` applied to the fold). On the path: this is the identity under which `E₈`'s count
(`240 σ₃(n)`, `L = ζ(s) ζ(s − 3)`, sealed `ZE8_eq_zeta`) is read as the icosian count on a trace slice. -/
theorem norm_eq_twisted_trace (v : Fin 8 → ℤ) :
    ((v ⬝ᵥ (E₈ *ᵥ v) : ℤ) : ℝ) =
      2 * (Quaternion.normSq (GoldenIcosian.R goldenRatio (foldZ (toSRE v)).half) / ((5 + √5) / 2) +
           Quaternion.normSq (GoldenIcosian.R goldenConj (foldZ (toSRE v)).half) / ((5 - √5) / 2)) := by
  rw [← GoldenIcosian.e8_twisted_trace, e8norm_fold]; push_cast; ring

/-- The internal coordinate of the cut-and-project is the fold's Galois conjugate: the twisted trace reads the icosian
through `foldMat φ` and `foldMat ψ`. -/
theorem fold_real_conj (w : Fin 8 → ℤ) :
    GoldenIcosian.R goldenConj (foldZ w) = (goldenConj / 2) • topQ goldenConj (fun i => (w i : ℝ)) :=
  fold_real goldenConj goldenConj_sq w

/-! ## 5. The ninth eigenvalue: the McKay graph of the 600-cell -/

open RH.Connect.E8Arithmetic

/-- The McKay graph of the binary icosahedral group, the affine `E₈` diagram (the record's `e8Aff`, node `8` the extra
node), as an adjacency matrix. -/
def mckayAdj : Matrix (Fin 9) (Fin 9) ℤ := 2 - e8Aff

/-- An integer matrix acting on a vector of `ℤ[φ]`, in the record's encoding `(a, b) ↦ a + bφ` of `GoldenIcosian.cm`. -/
def actZ2 (A : Matrix (Fin 9) (Fin 9) ℤ) (χ : Fin 9 → GoldenIcosian.Z2) : Fin 9 → GoldenIcosian.Z2 :=
  fun i => ∑ j, A i j • χ j

/-- The nine values `2, Φ, 1, ϕ, 0, −ϕ, −1, −Φ, −2` (encoded `a + bφ`). -/
def mckayVal : Fin 9 → GoldenIcosian.Z2 := ![(2, 0), (0, 1), (1, 0), (-1, 1), (0, 0), (1, -1), (-1, 0), (0, -1), (-2, 0)]

/-- An eigenvector for each value (columns of the character table of the binary icosahedral group). -/
def mckayVec : Fin 9 → Fin 9 → GoldenIcosian.Z2 :=
  ![![(6, 0), (3, 0), (4, 0), (2, 0), (5, 0), (4, 0), (3, 0), (2, 0), (1, 0)],
    ![(1, 0), (-1, 1), (1, 0), (-1, 1), (0, 0), (-1, 0), (0, -1), (0, -1), (-1, 0)],
    ![(0, 0), (0, 0), (1, 0), (1, 0), (-1, 0), (-1, 0), (0, 0), (1, 0), (1, 0)],
    ![(1, 0), (0, 1), (-1, 0), (0, -1), (0, 0), (-1, 0), (1, -1), (-1, 1), (1, 0)],
    ![(0, 0), (1, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (1, 0), (0, 0), (-1, 0)],
    ![(1, 0), (0, -1), (1, 0), (0, -1), (0, 0), (-1, 0), (-1, 1), (-1, 1), (-1, 0)],
    ![(0, 0), (0, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (0, 0), (-1, 0), (1, 0)],
    ![(1, 0), (1, -1), (-1, 0), (-1, 1), (0, 0), (-1, 0), (0, 1), (0, -1), (1, 0)],
    ![(6, 0), (-3, 0), (-4, 0), (2, 0), (-5, 0), (4, 0), (-3, 0), (2, 0), (-1, 0)]]

/-- **The nine eigenvalues of the affine `E₈` graph.** For each `k`, `mckayVec k` is a nonzero eigenvector of the
adjacency `2 − e8Aff` with eigenvalue `mckayVal k`; the nine values are distinct; `mckayVec 0`, for the eigenvalue `2`, is
the record's marks vector. On the path: the ninth node's eigenvalue and the 600-cell's values below. -/
theorem mckay_eigen :
    (∀ k, actZ2 mckayAdj (mckayVec k) = fun i => GoldenIcosian.cm (mckayVal k) (mckayVec k i)) ∧
    (∀ k, mckayVec k ≠ 0) ∧ Function.Injective mckayVal ∧ (fun i => ((e8Marks i, 0) : GoldenIcosian.Z2)) = mckayVec 0 := by
  decide +kernel

/-- **The same nine numbers on the 600-cell.** Over the record's 120 unit icosians, the coordinate `x0` (that is,
`2 Re q` as `a + bφ`) takes each value `mckayVal k` exactly `1, 12, 20, 12, 30, 12, 20, 12, 1` times, and no other value. -/
theorem units_re_count :
    (∀ k, (GoldenIcosian.units.filter fun u => u.x0 = mckayVal k).length = ![1, 12, 20, 12, 30, 12, 20, 12, 1] k) ∧
    ∀ u ∈ GoldenIcosian.units, ∃ k, u.x0 = mckayVal k := by
  decide +kernel

/-- The ninth eigenvalue's eigenvector against the 600-cell: `Σ marks² = 120 = #(unit icosians)`, joining the sealed
`mckay_marks` (`RH.Connect.E8Arithmetic`) and `Uset_ncard` (`GoldenIcosian`). -/
theorem marks_sq_eq_card : ∑ i, e8Marks i ^ 2 = ((GoldenIcosian.Uset goldenRatio).ncard : ℤ) := by
  rw [GoldenIcosian.Uset_ncard]; exact mckay_marks.2.2.2.2.2.2.2

end RH.Connect.H4Fold

/-! Axiom check (no `sorry`, no axiom beyond the standard three). -/
#print axioms RH.Connect.H4Fold.det_foldMat
#print axioms RH.Connect.H4Fold.det_div_det
#print axioms RH.Connect.H4Fold.foldMat_eq_conj
#print axioms RH.Connect.H4Fold.foldMat_sq
#print axioms RH.Connect.H4Fold.paper_det_form
#print axioms RH.Connect.H4Fold.foldMat_blocks
#print axioms RH.Connect.H4Fold.srm_cartan
#print axioms RH.Connect.H4Fold.cartanM_eq_E8
#print axioms RH.Connect.H4Fold.sre_roots_perm
#print axioms RH.Connect.H4Fold.fold_roots_perm
#print axioms RH.Connect.H4Fold.fold_image
#print axioms RH.Connect.H4Fold.fold_injOn
#print axioms RH.Connect.H4Fold.norm_eq_twisted_trace
#print axioms RH.Connect.H4Fold.fold_real_conj
#print axioms RH.Connect.H4Fold.mckay_eigen
#print axioms RH.Connect.H4Fold.units_re_count
#print axioms RH.Connect.H4Fold.marks_sq_eq_card
