-- MOVED from intake/raw/plans_2026-11-18/h4_fold/H4Fold.lean@b75b7a677 (whole file, raw).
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
import Theorems.Thm_RH_DLadder_rE8_eq
import Theorems.Thm_GoldenIcosian_nrdRaw_fst

/-!
# Moxness's E₈ → H₄ folding matrix

Moxness's 8 × 8 folding matrix, written with t for the golden ratio, is symmetric with quaternion quadrants
[[A, B], [B, A]] (`foldMat_transpose`, `foldMat_blocks`). The rows of `eVec` are its eigenvectors, with eigenvalues
twice (−1, 1, 1, 1) and 2ϕ times them (`eVec_mul`, `foldMat_eq_conj`); its determinant is 256ϕ⁴ (`det_foldMat`) and
it is invertible (`det_div_det`); its square is (5 − √5) · 1 + 2ϕ · J, with J the swap of the two quaternion halves
(`foldMat_sq`).

Its first four rows send the 240 roots of E₈ one to one onto the 120 unit icosians scaled by 2 together with the same
set scaled by 2ϕ (`fold_image`, `fold_injOn`). Read in the icosian encoding, the fold is the integer map `foldZ`, and
the halved folds of the roots are a permutation of the icosian roots (`fold_roots_perm`). Through the fold, the E₈
norm of a lattice vector is the twisted trace of the norms of its icosian at φ and at ψ (`norm_eq_twisted_trace`); the
nine eigenvalues of the affine E₈ graph are the nine values of 2 Re q on the 600-cell, with the marks as the
eigenvector of the eigenvalue 2 (`mckay_eigen`, `units_re_count`); and the 2160 vectors with vᵀ E₈ v = 4 split by the
reduced norm of their icosian as 120 · (1, 5, 6, 5, 1) (`second_shell`).

This is the fold whose E₈ folding clock gives the internal map of the golden-fold route (the E₈ folding clock's door).
-/

set_option autoImplicit false

namespace RH.Connect.H4Fold

open Matrix CartanMatrix Real

/-! ## 1. Moxness's folding matrix, its eigenvectors and its determinant

The matrix is symmetric with quaternion quadrants [[A, B], [B, A]]; the rows of `eVec` are its eigenvectors, with
eigenvalues twice (−1, 1, 1, 1) and 2ϕ times them; its determinant is 256ϕ⁴, so it is invertible; and its square is
(5 − √5) · 1 + 2ϕ · J, with J the swap of the two halves. On the golden-fold route (the E₈ folding clock's door).
-/

/-- Moxness's E₈ → H₄ folding matrix as a function of t: an 8 × 8 real matrix with entries 0, ±1, t, ±(t − 1) and
(t − 1)², where t stands for the big golden ratio Φ and t − 1 for the small one ϕ = 1/Φ. At t = φ it is Moxness's
matrix; at t = ψ, its Galois conjugate. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
noncomputable def foldMat (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  !![t, 0, 0, 0, (t - 1) ^ 2, 0, 0, 0;
     0, t - 1, 1, 0, 0, -(t - 1), 1, 0;
     0, 1, 0, t - 1, 0, 1, 0, -(t - 1);
     0, 0, t - 1, 1, 0, 0, -(t - 1), 1;
     (t - 1) ^ 2, 0, 0, 0, t, 0, 0, 0;
     0, -(t - 1), 1, 0, 0, t - 1, 1, 0;
     0, 1, 0, -(t - 1), 0, 1, 0, t - 1;
     0, 0, -(t - 1), 1, 0, 0, t - 1, 1]

/-- Moxness's folding matrix at the golden ratio: `H4fold = foldMat φ`. A property of Moxness's fold, on the
golden-fold route (the E₈ folding clock's door). -/
noncomputable def H4fold : Matrix (Fin 8) (Fin 8) ℝ := foldMat goldenRatio

/-- The folding matrix is symmetric: `(foldMat t)ᵀ = foldMat t` for every t. A property of Moxness's fold, on the
golden-fold route (the E₈ folding clock's door). -/
theorem foldMat_transpose (t : ℝ) : (foldMat t)ᵀ = foldMat t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The folding matrix has the block form [[A, B], [B, A]] in 4 × 4 quaternion quadrants: its lower-right quadrant
equals its upper-left one, and its lower-left quadrant equals its upper-right one. A property of Moxness's fold, on
the golden-fold route (the E₈ folding clock's door). -/
theorem foldMat_blocks (t : ℝ) (i j : Fin 4) :
    foldMat t (Fin.natAdd 4 i) (Fin.natAdd 4 j) = foldMat t (Fin.castAdd 4 i) (Fin.castAdd 4 j) ∧
    foldMat t (Fin.natAdd 4 i) (Fin.castAdd 4 j) = foldMat t (Fin.castAdd 4 i) (Fin.natAdd 4 j) := by
  fin_cases i <;> fin_cases j <;> exact ⟨rfl, rfl⟩

/-- The integer matrix whose eight rows are Moxness's eigenvectors of the folding matrix. A property of Moxness's
fold, on the golden-fold route (the E₈ folding clock's door). -/
def eVec : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, -1, 1, 0, 0, -1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 1;
     0, 1, 1, 0, 0, 1, 1, 0;
     1, 0, 0, 0, 1, 0, 0, 0;
     0, 0, 1, -1, 0, 0, -1, 1;
     0, 0, -1, -1, 0, 0, 1, 1;
     0, -1, 0, 0, 0, 1, 0, 0;
     -1, 0, 0, 0, 1, 0, 0, 0]

/-- The eigenvector matrix `eVec` with its entries read as real numbers. A property of Moxness's fold, on the
golden-fold route (the E₈ folding clock's door). -/
noncomputable def eVecR : Matrix (Fin 8) (Fin 8) ℝ := (Int.castRingHom ℝ).mapMatrix eVec

/-- The eigenvalues of the folding matrix as a function of t: twice the signs (−1, 1, 1, 1), followed by 2(t − 1)
times them; at t = φ the second four are 2ϕ · (−1, 1, 1, 1). A property of Moxness's fold, on the golden-fold route
(the E₈ folding clock's door). -/
noncomputable def eVal (t : ℝ) : Fin 8 → ℝ :=
  ![-2, 2, 2, 2, -2 * (t - 1), 2 * (t - 1), 2 * (t - 1), 2 * (t - 1)]

/-- For t² = t + 1 the rows of `eVec` are eigenvectors of `foldMat t` with the eigenvalues `eVal t`:
`eVecR * foldMat t = diagonal (eVal t) * eVecR`. The rows, not the columns, are the eigenvectors. A property of
Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem eVec_mul (t : ℝ) (ht : t ^ 2 = t + 1) : eVecR * foldMat t = diagonal (eVal t) * eVecR := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eVecR, eVec, foldMat, eVal, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    first | ring1 | linear_combination ht | linear_combination -ht

/-- The rows of `eVec` are orthogonal: `eVec * eVecᵀ` is the diagonal matrix with entries 4, 2, 4, 2, 4, 4, 2, 2. A
property of Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem eVec_mul_transpose : eVec * eVecᵀ = diagonal ![4, 2, 4, 2, 4, 4, 2, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [eVec, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.diagonal]

/-- The determinant of the integer eigenvector matrix `eVec` is not zero. A property of Moxness's fold, on the
golden-fold route (the E₈ folding clock's door). -/
theorem eVec_det_ne_zero : eVec.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det eVec_mul_transpose
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, h0] at h
  simp [Fin.prod_univ_eight] at h

/-- The determinant of the real eigenvector matrix `eVecR` is not zero. A property of Moxness's fold, on the
golden-fold route (the E₈ folding clock's door). -/
theorem eVecR_det_ne_zero : eVecR.det ≠ 0 := by
  rw [eVecR, ← RingHom.map_det, eq_intCast]
  exact Int.cast_ne_zero.2 eVec_det_ne_zero

/-- For t² = t + 1 the folding matrix is diagonalised by the transposed eigenvector matrix:
`foldMat t = eVecRᵀ * diagonal (eVal t) * (eVecRᵀ)⁻¹`, Moxness's form of the matrix. A property of Moxness's fold,
on the golden-fold route (the E₈ folding clock's door). -/
theorem foldMat_eq_conj (t : ℝ) (ht : t ^ 2 = t + 1) :
    foldMat t = eVecRᵀ * diagonal (eVal t) * (eVecRᵀ)⁻¹ := by
  have hu : IsUnit eVecRᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 eVecR_det_ne_zero
  have h : foldMat t * eVecRᵀ = eVecRᵀ * diagonal (eVal t) := by
    have := congrArg Matrix.transpose (eVec_mul t ht)
    simpa [Matrix.transpose_mul, foldMat_transpose, Matrix.diagonal_transpose] using this
  rw [← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

/-- For t² = t + 1 the determinant of `foldMat t` is the product of its eigenvalues, 256 (t − 1)⁴; at t = φ this is
256 ϕ⁴. A property of Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem det_foldMat (t : ℝ) (ht : t ^ 2 = t + 1) : (foldMat t).det = 256 * (t - 1) ^ 4 := by
  have h := congrArg Matrix.det (eVec_mul t ht)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
  have h2 : (foldMat t).det = ∏ i, eVal t i := mul_left_cancel₀ eVecR_det_ne_zero (h.trans (mul_comm _ _))
  rw [h2]; simp [eVal, Fin.prod_univ_eight]; ring

/-- For t² = t + 1, Moxness's expression for the determinant agrees with it: (4(t − 1))³ (t² − (t − 1)⁴) = 256
(t − 1)⁴, that is (4ϕ)³ (Φ² − ϕ⁴) = 256 ϕ⁴ at t = φ. A property of Moxness's fold, on the golden-fold route (the E₈
folding clock's door). -/
theorem paper_det_form (t : ℝ) (ht : t ^ 2 = t + 1) :
    (4 * (t - 1)) ^ 3 * (t ^ 2 - (t - 1) ^ 4) = 256 * (t - 1) ^ 4 := by
  linear_combination (-64 * t ^ 5 + 384 * t ^ 4 - 960 * t ^ 3 + 1216 * t ^ 2 - 768 * t + 192) * ht

/-- The determinant of `H4fold` is not zero. A property of Moxness's fold, on the golden-fold route (the E₈ folding
clock's door). -/
theorem det_H4fold_ne_zero : H4fold.det ≠ 0 := by
  rw [H4fold, det_foldMat _ goldenRatio_sq]
  have : goldenRatio - 1 ≠ 0 := by linarith [one_lt_goldenRatio]
  positivity

/-- Dividing `H4fold` by its determinant d gives a matrix of determinant d⁻⁷, which is not zero, and `H4fold` is
invertible: its rows and its columns are linearly independent. A property of Moxness's fold, on the golden-fold
route (the E₈ folding clock's door). -/
theorem det_div_det : (H4fold.det⁻¹ • H4fold).det = H4fold.det⁻¹ ^ 7 ∧
    (H4fold.det⁻¹ • H4fold).det ≠ 0 ∧ IsUnit H4fold := by
  have hd := det_H4fold_ne_zero
  have h7 : (H4fold.det⁻¹ • H4fold).det = H4fold.det⁻¹ ^ 7 := by
    rw [Matrix.det_smul, Fintype.card_fin]; field_simp
  exact ⟨h7, by rw [h7]; exact pow_ne_zero _ (inv_ne_zero hd),
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)⟩

/-- The permutation matrix J that swaps the two quaternion halves of ℝ⁸: its entry (i, j) is 1 when j = i + 4
modulo 8, and 0 otherwise. A property of Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
def swapHalves : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun i j => if (j : ℕ) = ((i : ℕ) + 4) % 8 then 1 else 0

/-- For t² = t + 1 the square of the folding matrix is (6 − 2t) · 1 + (2t − 2) · J, with J the swap of the two
quaternion halves; at t = Φ it is (5 − √5) · 1 + 2ϕ · J. A property of Moxness's fold, on the golden-fold route
(the E₈ folding clock's door). -/
theorem foldMat_sq (t : ℝ) (ht : t ^ 2 = t + 1) :
    foldMat t * foldMat t = (6 - 2 * t) • (1 : Matrix (Fin 8) (Fin 8) ℝ) + (2 * t - 2) • swapHalves := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [foldMat, swapHalves, Matrix.mul_apply, Fin.sum_univ_eight] <;>
    first | ring1 | linear_combination 2 * ht | linear_combination (-2) * ht | linear_combination (2 * t - 2) * ht | linear_combination (t ^ 2 - 3 * t + 5) * ht

/-! ## 2. The simple roots of E₈ and Moxness's root coordinates

Moxness's simple roots have the Cartan matrix of E₈ as their Gram matrix, which is Mathlib's `E₈` after renumbering
the nodes; in his coordinates the 240 roots are the 112 roots of D₈ and the 128 half-integer vectors with an even
number of plus signs. On the golden-fold route (the E₈ folding clock's door).
-/

/-- Twice Moxness's matrix of E₈ simple roots: an integer matrix whose rows are the doubled simple roots, in his
node order. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
def srm2 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -2, 0, 0, 0, 0, 0, 0;
     0, 2, -2, 0, 0, 0, 0, 0;
     0, 0, 2, -2, 0, 0, 0, 0;
     0, 0, 0, 2, -2, 0, 0, 0;
     -1, -1, -1, -1, -1, -1, -1, -1;
     0, 0, 0, 0, 0, 2, 2, 0;
     0, 0, 0, 0, 2, -2, 0, 0;
     0, 0, 0, 0, 0, 2, -2, 0]

/-- The Cartan matrix of E₈ in Moxness's node order. A property of Moxness's fold, on the golden-fold route (the E₈
folding clock's door). -/
def cartanM : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, -1, 0, 0, 0, 0, 0, 0; -1, 2, -1, 0, 0, 0, 0, 0; 0, -1, 2, -1, 0, 0, 0, 0; 0, 0, -1, 2, 0, 0, -1, 0;
     0, 0, 0, 0, 2, -1, 0, 0; 0, 0, 0, 0, -1, 2, -1, 0; 0, 0, 0, -1, 0, -1, 2, -1; 0, 0, 0, 0, 0, 0, -1, 2]

/-- The doubled simple roots give the Cartan matrix: `srm2 * srm2ᵀ = 4 • cartanM`, so the Gram matrix of Moxness's
simple roots is the Cartan matrix of E₈. A property of Moxness's fold, on the golden-fold route (the E₈ folding
clock's door). -/
theorem srm_cartan : srm2 * srm2ᵀ = 4 • cartanM := by decide +kernel

/-- The renumbering of the E₈ nodes: Bourbaki's node i is Moxness's node `nodeMap i`. Part of the fold on the
golden-fold route (the E₈ folding clock's door). -/
def nodeMap : Fin 8 → Fin 8 := ![4, 7, 5, 6, 3, 2, 1, 0]

/-- Moxness's Cartan matrix, renumbered by `nodeMap`, is Mathlib's Cartan matrix `E₈`. A property of Moxness's
fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem cartanM_eq_E8 : cartanM.submatrix nodeMap nodeMap = E₈ := by decide +kernel

/-- The doubled coordinates, in Moxness's basis, of the lattice vector whose Bourbaki simple-root coordinates are
v: coordinate k is the sum over the nodes i of v i times coordinate k of the doubled simple root of node i. Part of
the fold on the golden-fold route (the E₈ folding clock's door). -/
def toSRE (v : Fin 8 → ℤ) : Fin 8 → ℤ := fun k => ∑ i, v i * srm2 (nodeMap i) k

/-- The squared length of the doubled coordinates is four times the E₈ norm: the sum over k of `toSRE v k` squared
is 4 vᵀ E₈ v. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
theorem toSRE_norm (v : Fin 8 → ℤ) : ∑ k, toSRE v k ^ 2 = 4 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [toSRE, srm2, nodeMap, E₈, dotProduct, mulVec, Fin.sum_univ_eight]; ring

/-- The real coordinates, in Moxness's basis, of the lattice vector with simple-root coordinates v: half of
`toSRE v`. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
noncomputable def sreR (v : Fin 8 → ℤ) : Fin 8 → ℝ := fun k => (toSRE v k : ℝ) / 2

/-- The 112 roots of D₈, doubled: the integer vectors with two entries ±2 and the others 0. A property of Moxness's
fold, on the golden-fold route (the E₈ folding clock's door). -/
def d8Roots : List (Fin 8 → ℤ) :=
  (List.finRange 8).flatMap fun i => (List.finRange 8).flatMap fun j =>
    if i < j then [2, -2].flatMap fun a => [2, -2].map fun b =>
      fun k => if k = i then a else if k = j then b else 0
    else []

/-- The 128 vectors (±1, …, ±1), the doubled vectors (±½, …, ±½), with an even number of plus signs. A property of
Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
def halfRoots : List (Fin 8 → ℤ) :=
  ((List.range 256).map fun m : ℕ => fun k : Fin 8 => if (m / 2 ^ (k : ℕ)) % 2 = 1 then (1 : ℤ) else -1).filter
    fun w => decide (((List.finRange 8).filter fun k => w k = 1).length % 2 = 0)

/-- In Moxness's doubled coordinates the roots of E₈, the list `RH.E8Hodge.rootList`, are, up to order, the 112
roots of D₈ together with the 128 half-integer vectors with an even number of plus signs. A property of Moxness's
fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem sre_roots_perm : (RH.E8Hodge.rootList.map toSRE).Perm (d8Roots ++ halfRoots) := by decide +kernel

/-! ## 3. The fold onto the icosians

Read in the icosian encoding (a, b) ↦ (a + bφ)/2, the fold is the integer map `foldZ`. It sends the 240 roots of E₈
one to one onto the 120 unit icosians and φ times them, and its first four rows send the roots onto two copies of the
600-cell, of radii 2 and 2ϕ. On the golden-fold route (the E₈ folding clock's door).
-/

/-- The first four rows of the folding matrix `foldMat t` applied to x, read as a quaternion: the real part from
row 0 and the i, j and k parts from rows 1, 2 and 3. Part of the fold on the golden-fold route (the E₈ folding
clock's door). -/
noncomputable def topQ (t : ℝ) (x : Fin 8 → ℝ) : Quaternion ℝ :=
  ⟨(foldMat t *ᵥ x) 0, (foldMat t *ᵥ x) 1, (foldMat t *ᵥ x) 2, (foldMat t *ᵥ x) 3⟩

/-- The real part of `topQ t x` is row 0 of `foldMat t` applied to x. Part of the fold on the golden-fold route
(the E₈ folding clock's door). -/
@[simp] theorem topQ_re (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).re = (foldMat t *ᵥ x) 0 := rfl
/-- The i part of `topQ t x` is row 1 of `foldMat t` applied to x. Part of the fold on the golden-fold route (the
E₈ folding clock's door). -/
@[simp] theorem topQ_imI (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imI = (foldMat t *ᵥ x) 1 := rfl
/-- The j part of `topQ t x` is row 2 of `foldMat t` applied to x. Part of the fold on the golden-fold route (the
E₈ folding clock's door). -/
@[simp] theorem topQ_imJ (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imJ = (foldMat t *ᵥ x) 2 := rfl
/-- The k part of `topQ t x` is row 3 of `foldMat t` applied to x. Part of the fold on the golden-fold route (the
E₈ folding clock's door). -/
@[simp] theorem topQ_imK (t : ℝ) (x : Fin 8 → ℝ) : (topQ t x).imK = (foldMat t *ᵥ x) 3 := rfl

/-- The fold on doubled integer coordinates w, written as a point of `GoldenIcosian.Q8`, whose coordinates are
pairs (a, b) standing for (a + bφ)/2: with sᵢ = wᵢ + wᵢ₊₄ and dᵢ = wᵢ − wᵢ₊₄, the four quaternion coordinates are
(d₀, s₀), (d₁, s₂), (d₃, s₁) and (d₂, s₃). Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
def foldZ (w : Fin 8 → ℤ) : GoldenIcosian.Q8 :=
  ⟨(w 0 - w 4, w 0 + w 4), (w 1 - w 5, w 2 + w 6), (w 3 - w 7, w 1 + w 5), (w 2 - w 6, w 3 + w 7)⟩

/-- At either root t of t² = t + 1, the point `foldZ w` read in the quaternions through `GoldenIcosian.R t` is t/2
times the fold `topQ t` of w. At t = φ this is Moxness's fold; at t = ψ, its Galois conjugate. Part of the fold on
the golden-fold route (the E₈ folding clock's door). -/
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

/-- For every lattice vector v the coordinates of `foldZ (toSRE v)` are even: halving it and doubling again gives
it back, so it is twice an icosian. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
theorem fold_even (v : Fin 8 → ℤ) : (foldZ (toSRE v)).half.twice = foldZ (toSRE v) := by
  simp only [foldZ, toSRE, GoldenIcosian.Q8.half, GoldenIcosian.Q8.twice, GoldenIcosian.halfZ, Fin.sum_univ_eight,
    srm2, nodeMap, Prod.mk_add_mk, GoldenIcosian.Q8.mk.injEq, Prod.mk.injEq]
  simp
  omega

/-- The fold sends the 240 roots of E₈ one to one onto the 240 icosian roots `GoldenIcosian.roots`, the 120 unit
icosians and φ times them: the halved folds of `RH.E8Hodge.rootList` are a permutation of `GoldenIcosian.roots`.
Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
theorem fold_roots_perm :
    (RH.E8Hodge.rootList.map fun v => (foldZ (toSRE v)).half).Perm GoldenIcosian.roots := by decide +kernel

/-- The fold is homogeneous: `topQ t (c • x) = c • topQ t x`. Part of the fold on the golden-fold route (the E₈
folding clock's door). -/
theorem topQ_smul (t c : ℝ) (x : Fin 8 → ℝ) : topQ t (c • x) = c • topQ t x := by
  ext <;> simp [Matrix.mulVec_smul]

/-- The inverse of the golden ratio is φ − 1. Part of the fold on the golden-fold route (the E₈ folding clock's
door). -/
theorem inv_gold_eq : goldenRatio⁻¹ = goldenRatio - 1 := by
  rw [inv_goldenRatio]; linarith [goldenRatio_add_goldenConj]

/-- The fold of a lattice vector is 2ϕ times its icosian: `topQ φ (sreR v)` is 2(φ − 1) times `GoldenIcosian.R φ`
of the halved `foldZ (toSRE v)`. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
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

/-- The first four rows of `H4fold`, applied to the roots of E₈ (the vectors v with vᵀ E₈ v = 2, in Moxness's
coordinates), give exactly the unit icosians `GoldenIcosian.Uset φ` scaled by 2 together with the same set scaled
by 2ϕ: two copies of the 600-cell, with radii in the ratio Φ. A property of Moxness's fold, on the golden-fold
route (the E₈ folding clock's door). -/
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

/-- The fold is one to one on the roots of E₈. A property of Moxness's fold, on the golden-fold route (the E₈
folding clock's door). -/
theorem fold_injOn : Set.InjOn (fun v => topQ goldenRatio (sreR v)) {v : Fin 8 → ℤ | v ⬝ᵥ (E₈ *ᵥ v) = 2} := by
  rw [RH.E8Hodge.roots_eq_rootList]
  intro v hv v' hv' h
  have hnd : (RH.E8Hodge.rootList.map fun v => (foldZ (toSRE v)).half).Nodup :=
    fold_roots_perm.nodup_iff.2 GoldenIcosian.roots_nodup
  apply List.inj_on_of_nodup_map hnd hv hv'
  have hc : (2 * (goldenRatio - 1)) ≠ 0 := by linarith [one_lt_goldenRatio]
  simp only [fold_key] at h
  exact GoldenIcosian.R_injective_phi (smul_right_injective _ hc h)

/-! ## 4. The counting function: the count of E₈ is the icosian count on a trace slice

The E₈ norm of a lattice vector is the twisted trace of the norms of its icosian read at φ and at ψ, and the
internal coordinate of the cut-and-project scheme is the Galois conjugate of the fold. On the golden-fold route
(the E₈ folding clock's door).
-/

/-- Doubling a point of `GoldenIcosian.Q8` multiplies its `e8norm`, the sum of the squares of its eight integer
coordinates, by 4. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
theorem e8norm_twice (p : GoldenIcosian.Q8) : GoldenIcosian.e8norm p.twice = 4 * GoldenIcosian.e8norm p := by
  simp [GoldenIcosian.e8norm, GoldenIcosian.Q8.twice]; ring

/-- The icosian of a lattice vector v has `e8norm` twice the E₈ norm of v: the `e8norm` of the halved
`foldZ (toSRE v)` is 2 vᵀ E₈ v. Part of the fold on the golden-fold route (the E₈ folding clock's door). -/
theorem e8norm_fold (v : Fin 8 → ℤ) :
    GoldenIcosian.e8norm (foldZ (toSRE v)).half = 2 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  have h1 := e8norm_twice (foldZ (toSRE v)).half
  rw [fold_even] at h1
  have h2 : GoldenIcosian.e8norm (foldZ (toSRE v)) = 2 * ∑ k, toSRE v k ^ 2 := by
    simp [GoldenIcosian.e8norm, foldZ, Fin.sum_univ_eight]; ring
  rw [h2, toSRE_norm] at h1
  linarith

/-- The E₈ norm through the fold: for every v in ℤ⁸, with p the icosian of v, vᵀ E₈ v is twice the sum of the
squared norm of p read at φ divided by (5 + √5)/2 and the squared norm of p read at ψ divided by (5 − √5)/2. It is
`GoldenIcosian.e8_twisted_trace` applied to the fold, the identity under which the count of E₈, 240 σ₃(n) with
L-function ζ(s) ζ(s − 3), is read as the icosian count on a trace slice. A reading of E₈ through the fold of the
golden-fold route (the E₈ folding clock's door). -/
theorem norm_eq_twisted_trace (v : Fin 8 → ℤ) :
    ((v ⬝ᵥ (E₈ *ᵥ v) : ℤ) : ℝ) =
      2 * (Quaternion.normSq (GoldenIcosian.R goldenRatio (foldZ (toSRE v)).half) / ((5 + √5) / 2) +
           Quaternion.normSq (GoldenIcosian.R goldenConj (foldZ (toSRE v)).half) / ((5 - √5) / 2)) := by
  rw [← GoldenIcosian.e8_twisted_trace, e8norm_fold]; push_cast; ring

/-- The internal coordinate of the cut-and-project scheme is the fold's Galois conjugate:
`GoldenIcosian.R ψ (foldZ w)` is ψ/2 times `topQ ψ` of w, so the twisted trace reads the icosian through
`foldMat φ` and `foldMat ψ`. A property of Moxness's fold, on the golden-fold route (the E₈ folding clock's door). -/
theorem fold_real_conj (w : Fin 8 → ℤ) :
    GoldenIcosian.R goldenConj (foldZ w) = (goldenConj / 2) • topQ goldenConj (fun i => (w i : ℝ)) :=
  fold_real goldenConj goldenConj_sq w

/-! ## 5. The ninth eigenvalue: the McKay graph of the 600-cell

The nine eigenvalues of the affine E₈ graph are the nine values of 2 Re q on the 120 unit icosians, and the
eigenvector of the eigenvalue 2 is the vector of marks, whose squares add up to 120. On the golden-fold route (the
E₈ folding clock's door).
-/

open RH.Connect.E8Arithmetic

/-- The adjacency matrix of the McKay graph of the binary icosahedral group, the affine E₈ diagram: 2 − `e8Aff`,
with node 8 the extra node. A reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's
door). -/
def mckayAdj : Matrix (Fin 9) (Fin 9) ℤ := 2 - e8Aff

/-- An integer matrix acting on a vector over ℤ[φ], each entry a pair (a, b) standing for a + bφ and multiplied as
in `GoldenIcosian.cm`. A reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's door). -/
def actZ2 (A : Matrix (Fin 9) (Fin 9) ℤ) (χ : Fin 9 → GoldenIcosian.Z2) : Fin 9 → GoldenIcosian.Z2 :=
  fun i => ∑ j, A i j • χ j

/-- The nine values 2, Φ, 1, ϕ, 0, −ϕ, −1, −Φ, −2, each a pair (a, b) standing for a + bφ. A reading of E₈ through
the fold of the golden-fold route (the E₈ folding clock's door). -/
def mckayVal : Fin 9 → GoldenIcosian.Z2 := ![(2, 0), (0, 1), (1, 0), (-1, 1), (0, 0), (1, -1), (-1, 0), (0, -1), (-2, 0)]

/-- An eigenvector for each of the nine values, with entries in ℤ[φ]: the columns of the character table of the
binary icosahedral group. A reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's door). -/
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

/-- The nine eigenvalues of the affine E₈ graph: for each k, `mckayVec k` is a nonzero eigenvector of the adjacency
matrix 2 − `e8Aff` with eigenvalue `mckayVal k`; the nine values are distinct; and `mckayVec 0`, for the eigenvalue
2, is the vector of marks `e8Marks`. A reading of E₈ through the fold of the golden-fold route (the E₈ folding
clock's door). -/
theorem mckay_eigen :
    (∀ k, actZ2 mckayAdj (mckayVec k) = fun i => GoldenIcosian.cm (mckayVal k) (mckayVec k i)) ∧
    (∀ k, mckayVec k ≠ 0) ∧ Function.Injective mckayVal ∧ (fun i => ((e8Marks i, 0) : GoldenIcosian.Z2)) = mckayVec 0 := by
  decide +kernel

/-- The same nine numbers on the 600-cell: over the 120 unit icosians `GoldenIcosian.units`, the coordinate x0,
which is 2 Re q written as a + bφ, takes the value `mckayVal k` exactly 1, 12, 20, 12, 30, 12, 20, 12, 1 times for
k = 0, …, 8, and no other value. A reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's
door). -/
theorem units_re_count :
    (∀ k, (GoldenIcosian.units.filter fun u => u.x0 = mckayVal k).length = ![1, 12, 20, 12, 30, 12, 20, 12, 1] k) ∧
    ∀ u ∈ GoldenIcosian.units, ∃ k, u.x0 = mckayVal k := by
  decide +kernel

/-- The squares of the marks of affine E₈ add up to the number of unit icosians: the sum of `e8Marks i` squared is
the cardinality of `GoldenIcosian.Uset φ`, namely 120. It joins `mckay_marks` and `Uset_ncard`. A reading of E₈
through the fold of the golden-fold route (the E₈ folding clock's door). -/
theorem marks_sq_eq_card : ∑ i, e8Marks i ^ 2 = ((GoldenIcosian.Uset goldenRatio).ncard : ℤ) := by
  rw [GoldenIcosian.Uset_ncard]; exact mckay_marks.2.2.2.2.2.2.2

/-! ## 6. The second shell: `r(2) = 2160 = 240 · σ₃(2)`, read through the fold

The 2160 vectors of E₈ with vᵀ E₈ v = 4 are listed and shown to be the whole shell; split by the reduced norm ν of
their icosian they number 120 · (1, 5, 6, 5, 1), where 1, 5, 6, 5, 1 is 1 at a ν of norm one and 1 + N(ν)
otherwise. On the golden-fold route (the E₈ folding clock's door).
-/

/-- The rational part of 4ν, with ν the reduced norm of the icosian of v written a + bφ, is 2 vᵀ E₈ v. So the shell
vᵀ E₈ v = 2n is the slice of reduced norms with rational part n. A reading of E₈ through the fold of the
golden-fold route (the E₈ folding clock's door). -/
theorem nrd_fst_fold (v : Fin 8 → ℤ) : ((foldZ (toSRE v)).half.nrdRaw).1 = 2 * RH.DLadder.Qi v := by
  rw [GoldenIcosian.nrdRaw_fst, e8norm_fold]; rfl

/-- Unpacking a vector from a code: entry i is digit i of c in base 21, minus 10. A reading of E₈ through the fold
of the golden-fold route (the E₈ folding clock's door). -/
def decode21 (c : ℕ) : Fin 8 → ℤ := fun i => (((c / 21 ^ (i : ℕ)) % 21 : ℕ) : ℤ) - 10

/-- Packing a vector into a code: the sum over i of (vᵢ + 10) · 21ⁱ, with each shifted entry cut at 0 by
`Int.toNat`. A reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's door). -/
def enc21 (v : Fin 8 → ℤ) : ℕ := ∑ i : Fin 8, (v i + 10).toNat * 21 ^ (i : ℕ)

set_option maxRecDepth 100000 in
/-- The packed vectors v of E₈ with vᵀ E₈ v = 4, in Bourbaki simple-root coordinates, in increasing order. A
reading of E₈ through the fold of the golden-fold route (the E₈ folding clock's door). -/
def shell2Codes : List ℕ := [
  14940031854, 14940031855, 14940032296, 14940041557, 14940041578, 14940236038, 14940236059, 14940245320, 14940245761, 14940245762, 14944320139, 14944320160,
  14944329421, 14944329862, 14944329863, 14944523902, 14944524343, 14944524344, 14944533604, 14944533605, 14944533625, 14944533626, 14944534046, 14944534067,
  14944543328, 14944737809, 14948821910, 15030086260, 15030086281, 15030095542, 15030095983, 15030095984, 15030290023, 15030290464, 15030290465, 15030299725,
  15030299726, 15030299746, 15030299747, 15030300167, 15030300188, 15030309449, 15030503930, 15034374124, 15034374565, 15034374566, 15034383826, 15034383827,
  15034383847, 15034383848, 15034384268, 15034384289, 15034393550, 15034578307, 15034578308, 15034578328, 15034578329, 15034578749, 15034578770, 15034587589,
  15034587590, 15034588010, 15034588030, 15034588032, 15034588052, 15034588472, 15034588473, 15034597292, 15034597313, 15034597733, 15034597734, 15034597754,
  15034597755, 15034782512, 15034791773, 15034791794, 15034792214, 15034792215, 15034792235, 15034792236, 15034801496, 15034801497, 15034801938, 15038672132,
  15038866613, 15038875874, 15038875895, 15038876315, 15038876316, 15038876336, 15038876337, 15038885597, 15038885598, 15038886039, 15039080078, 15039080079,
  15039080520, 15039089781, 15039089802, 15120354152, 15124438253, 15124632734, 15124641995, 15124642016, 15124642436, 15124642437, 15124642457, 15124642458,
  15124651718, 15124651719, 15124652160, 15124846199, 15124846200, 15124846641, 15124855902, 15124855923, 15128930300, 15128930301, 15128930742, 15128940003,
  15128940024, 15129134484, 15129134505, 15129143766, 15129144207, 15129144208, 16831174801, 16831174822, 16831184083, 16831184524, 16831184525, 16831378564,
  16831379005, 16831379006, 16831388266, 16831388267, 16831388287, 16831388288, 16831388708, 16831388729, 16831397990, 16831592471, 16835462665, 16835463106,
  16835463107, 16835472367, 16835472368, 16835472388, 16835472389, 16835472809, 16835472830, 16835482091, 16835666848, 16835666849, 16835666869, 16835666870,
  16835667290, 16835667311, 16835676130, 16835676131, 16835676551, 16835676571, 16835676573, 16835676593, 16835677013, 16835677014, 16835685833, 16835685854,
  16835686274, 16835686275, 16835686295, 16835686296, 16835871053, 16835880314, 16835880335, 16835880755, 16835880756, 16835880776, 16835880777, 16835890037,
  16835890038, 16835890479, 16839760673, 16839955154, 16839964415, 16839964436, 16839964856, 16839964857, 16839964877, 16839964878, 16839974138, 16839974139,
  16839974580, 16840168619, 16840168620, 16840169061, 16840178322, 16840178343, 16921228786, 16921229227, 16921229228, 16921238488, 16921238489, 16921238509,
  16921238510, 16921238930, 16921238951, 16921248212, 16921432969, 16921432970, 16921432990, 16921432991, 16921433411, 16921433432, 16921442251, 16921442252,
  16921442672, 16921442692, 16921442694, 16921442714, 16921443134, 16921443135, 16921451954, 16921451975, 16921452395, 16921452396, 16921452416, 16921452417,
  16921637174, 16921646435, 16921646456, 16921646876, 16921646877, 16921646897, 16921646898, 16921656158, 16921656159, 16921656600, 16925517070, 16925517071,
  16925517091, 16925517092, 16925517512, 16925517533, 16925526352, 16925526353, 16925526773, 16925526793, 16925526795, 16925526815, 16925527235, 16925527236,
  16925536055, 16925536076, 16925536496, 16925536497, 16925536517, 16925536518, 16925720833, 16925720834, 16925721254, 16925721274, 16925721276, 16925721296,
  16925721716, 16925721717, 16925730535, 16925730537, 16925730556, 16925730558, 16925731419, 16925731440, 16925739818, 16925740238, 16925740239, 16925740280,
  16925740281, 16925740680, 16925740700, 16925740702, 16925740722, 16925749962, 16925749983, 16925925017, 16925925038, 16925925458, 16925925459, 16925925479,
  16925925480, 16925934299, 16925934719, 16925934720, 16925934761, 16925934762, 16925935161, 16925935181, 16925935183, 16925935203, 16925944001, 16925944002,
  16925944022, 16925944023, 16925944442, 16925944444, 16925944463, 16925944465, 16925944884, 16925944885, 16925944905, 16925944906, 16925953725, 16925954166,
  16925954167, 16926138924, 16926138945, 16926148206, 16926148647, 16926148648, 16929805376, 16929814637, 16929814658, 16929815078, 16929815079, 16929815099,
  16929815100, 16929824360, 16929824361, 16929824802, 16930009118, 16930009139, 16930009559, 16930009560, 16930009580, 16930009581, 16930018400, 16930018820,
  16930018821, 16930018862, 16930018863, 16930019262, 16930019282, 16930019284, 16930019304, 16930028102, 16930028103, 16930028123, 16930028124, 16930028543,
  16930028545, 16930028564, 16930028566, 16930028985, 16930028986, 16930029006, 16930029007, 16930037826, 16930038267, 16930038268, 16930213322, 16930213323,
  16930213764, 16930222583, 16930222584, 16930222604, 16930222605, 16930223024, 16930223026, 16930223045, 16930223047, 16930223466, 16930223467, 16930223487,
  16930223488, 16930232286, 16930232306, 16930232308, 16930232328, 16930232727, 16930232728, 16930232769, 16930232770, 16930233190, 16930242009, 16930242010,
  16930242030, 16930242031, 16930242451, 16930242472, 16930426788, 16930427229, 16930427230, 16930436490, 16930436491, 16930436511, 16930436512, 16930436932,
  16930436953, 16930446214, 16934307126, 16934307147, 16934316408, 16934316849, 16934316850, 16934510889, 16934511330, 16934511331, 16934520591, 16934520592,
  16934520612, 16934520613, 16934521033, 16934521054, 16934530315, 16934724796, 17011292915, 17011487396, 17011496657, 17011496678, 17011497098, 17011497099,
  17011497119, 17011497120, 17011506380, 17011506381, 17011506822, 17011700861, 17011700862, 17011701303, 17011710564, 17011710585, 17015571497, 17015580758,
  17015580779, 17015581199, 17015581200, 17015581220, 17015581221, 17015590481, 17015590482, 17015590923, 17015775239, 17015775260, 17015775680, 17015775681,
  17015775701, 17015775702, 17015784521, 17015784941, 17015784942, 17015784983, 17015784984, 17015785383, 17015785403, 17015785405, 17015785425, 17015794223,
  17015794224, 17015794244, 17015794245, 17015794664, 17015794666, 17015794685, 17015794687, 17015795106, 17015795107, 17015795127, 17015795128, 17015803947,
  17015804388, 17015804389, 17015979443, 17015979444, 17015979885, 17015988704, 17015988705, 17015988725, 17015988726, 17015989145, 17015989147, 17015989166,
  17015989168, 17015989587, 17015989588, 17015989608, 17015989609, 17015998407, 17015998427, 17015998429, 17015998449, 17015998848, 17015998849, 17015998890,
  17015998891, 17015999311, 17016008130, 17016008131, 17016008151, 17016008152, 17016008572, 17016008593, 17016192909, 17016193350, 17016193351, 17016202611,
  17016202612, 17016202632, 17016202633, 17016203053, 17016203074, 17016212335, 17019869063, 17019869064, 17019869505, 17019878766, 17019878787, 17020063544,
  17020063545, 17020063986, 17020072805, 17020072806, 17020072826, 17020072827, 17020073246, 17020073248, 17020073267, 17020073269, 17020073688, 17020073689,
  17020073709, 17020073710, 17020082508, 17020082528, 17020082530, 17020082550, 17020082949, 17020082950, 17020082991, 17020082992, 17020083412, 17020092231,
  17020092232, 17020092252, 17020092253, 17020092673, 17020092694, 17020267728, 17020267749, 17020276989, 17020277009, 17020277011, 17020277031, 17020277430,
  17020277431, 17020277472, 17020277473, 17020277893, 17020286271, 17020286292, 17020287153, 17020287155, 17020287174, 17020287176, 17020295994, 17020295995,
  17020296415, 17020296435, 17020296437, 17020296457, 17020296877, 17020296878, 17020481193, 17020481194, 17020481214, 17020481215, 17020481635, 17020481656,
  17020490475, 17020490476, 17020490896, 17020490916, 17020490918, 17020490938, 17020491358, 17020491359, 17020500178, 17020500199, 17020500619, 17020500620,
  17020500640, 17020500641, 17024361111, 17024361552, 17024361553, 17024370813, 17024370814, 17024370834, 17024370835, 17024371255, 17024371276, 17024380537,
  17024565294, 17024565295, 17024565315, 17024565316, 17024565736, 17024565757, 17024574576, 17024574577, 17024574997, 17024575017, 17024575019, 17024575039,
  17024575459, 17024575460, 17024584279, 17024584300, 17024584720, 17024584721, 17024584741, 17024584742, 17024769499, 17024778760, 17024778781, 17024779201,
  17024779202, 17024779222, 17024779223, 17024788483, 17024788484, 17024788925, 17105839368, 17105839389, 17105848650, 17105849091, 17105849092, 17106043131,
  17106043572, 17106043573, 17106052833, 17106052834, 17106052854, 17106052855, 17106053275, 17106053296, 17106062557, 17106257038, 17110127232, 17110127673,
  17110127674, 17110136934, 17110136935, 17110136955, 17110136956, 17110137376, 17110137397, 17110146658, 17110331415, 17110331416, 17110331436, 17110331437,
  17110331857, 17110331878, 17110340697, 17110340698, 17110341118, 17110341138, 17110341140, 17110341160, 17110341580, 17110341581, 17110350400, 17110350421,
  17110350841, 17110350842, 17110350862, 17110350863, 17110535620, 17110544881, 17110544902, 17110545322, 17110545323, 17110545343, 17110545344, 17110554604,
  17110554605, 17110555046, 17114425240, 17114619721, 17114628982, 17114629003, 17114629423, 17114629424, 17114629444, 17114629445, 17114638705, 17114638706,
  17114639147, 17114833186, 17114833187, 17114833628, 17114842889, 17114842910, 18722531234, 18726615335, 18726809816, 18726819077, 18726819098, 18726819518,
  18726819519, 18726819539, 18726819540, 18726828800, 18726828801, 18726829242, 18727023281, 18727023282, 18727023723, 18727032984, 18727033005, 18731107382,
  18731107383, 18731107824, 18731117085, 18731117106, 18731311566, 18731311587, 18731320848, 18731321289, 18731321290, 18812381456, 18812575937, 18812585198,
  18812585219, 18812585639, 18812585640, 18812585660, 18812585661, 18812594921, 18812594922, 18812595363, 18812789402, 18812789403, 18812789844, 18812799105,
  18812799126, 18816660038, 18816669299, 18816669320, 18816669740, 18816669741, 18816669761, 18816669762, 18816679022, 18816679023, 18816679464, 18816863780,
  18816863801, 18816864221, 18816864222, 18816864242, 18816864243, 18816873062, 18816873482, 18816873483, 18816873524, 18816873525, 18816873924, 18816873944,
  18816873946, 18816873966, 18816882764, 18816882765, 18816882785, 18816882786, 18816883205, 18816883207, 18816883226, 18816883228, 18816883647, 18816883648,
  18816883668, 18816883669, 18816892488, 18816892929, 18816892930, 18817067984, 18817067985, 18817068426, 18817077245, 18817077246, 18817077266, 18817077267,
  18817077686, 18817077688, 18817077707, 18817077709, 18817078128, 18817078129, 18817078149, 18817078150, 18817086948, 18817086968, 18817086970, 18817086990,
  18817087389, 18817087390, 18817087431, 18817087432, 18817087852, 18817096671, 18817096672, 18817096692, 18817096693, 18817097113, 18817097134, 18817281450,
  18817281891, 18817281892, 18817291152, 18817291153, 18817291173, 18817291174, 18817291594, 18817291615, 18817300876, 18820957604, 18820957605, 18820958046,
  18820967307, 18820967328, 18821152085, 18821152086, 18821152527, 18821161346, 18821161347, 18821161367, 18821161368, 18821161787, 18821161789, 18821161808,
  18821161810, 18821162229, 18821162230, 18821162250, 18821162251, 18821171049, 18821171069, 18821171071, 18821171091, 18821171490, 18821171491, 18821171532,
  18821171533, 18821171953, 18821180772, 18821180773, 18821180793, 18821180794, 18821181214, 18821181235, 18821356269, 18821356290, 18821365530, 18821365550,
  18821365552, 18821365572, 18821365971, 18821365972, 18821366013, 18821366014, 18821366434, 18821374812, 18821374833, 18821375694, 18821375696, 18821375715,
  18821375717, 18821384535, 18821384536, 18821384956, 18821384976, 18821384978, 18821384998, 18821385418, 18821385419, 18821569734, 18821569735, 18821569755,
  18821569756, 18821570176, 18821570197, 18821579016, 18821579017, 18821579437, 18821579457, 18821579459, 18821579479, 18821579899, 18821579900, 18821588719,
  18821588740, 18821589160, 18821589161, 18821589181, 18821589182, 18825449652, 18825450093, 18825450094, 18825459354, 18825459355, 18825459375, 18825459376,
  18825459796, 18825459817, 18825469078, 18825653835, 18825653836, 18825653856, 18825653857, 18825654277, 18825654298, 18825663117, 18825663118, 18825663538,
  18825663558, 18825663560, 18825663580, 18825664000, 18825664001, 18825672820, 18825672841, 18825673261, 18825673262, 18825673282, 18825673283, 18825858040,
  18825867301, 18825867322, 18825867742, 18825867743, 18825867763, 18825867764, 18825877024, 18825877025, 18825877466, 18902639624, 18902639625, 18902640066,
  18902649327, 18902649348, 18902843808, 18902843829, 18902853090, 18902853531, 18902853532, 18906723725, 18906723726, 18906724167, 18906733428, 18906733449,
  18906918206, 18906918207, 18906918648, 18906927467, 18906927468, 18906927488, 18906927489, 18906927908, 18906927910, 18906927929, 18906927931, 18906928350,
  18906928351, 18906928371, 18906928372, 18906937170, 18906937190, 18906937192, 18906937212, 18906937611, 18906937612, 18906937653, 18906937654, 18906938074,
  18906946893, 18906946894, 18906946914, 18906946915, 18906947335, 18906947356, 18907122390, 18907122411, 18907131651, 18907131671, 18907131673, 18907131693,
  18907132092, 18907132093, 18907132134, 18907132135, 18907132555, 18907140933, 18907140954, 18907141815, 18907141817, 18907141836, 18907141838, 18907150656,
  18907150657, 18907151077, 18907151097, 18907151099, 18907151119, 18907151539, 18907151540, 18907335855, 18907335856, 18907335876, 18907335877, 18907336297,
  18907336318, 18907345137, 18907345138, 18907345558, 18907345578, 18907345580, 18907345600, 18907346020, 18907346021, 18907354840, 18907354861, 18907355281,
  18907355282, 18907355302, 18907355303, 18911012010, 18911012031, 18911021292, 18911021733, 18911021734, 18911206491, 18911206512, 18911215752, 18911215772,
  18911215774, 18911215794, 18911216193, 18911216194, 18911216235, 18911216236, 18911216656, 18911225034, 18911225055, 18911225916, 18911225918, 18911225937,
  18911225939, 18911234757, 18911234758, 18911235178, 18911235198, 18911235200, 18911235220, 18911235640, 18911235641, 18911410254, 18911410695, 18911410696,
  18911419515, 18911419536, 18911420397, 18911420399, 18911420418, 18911420420, 18911429217, 18911429218, 18911429259, 18911429260, 18911429658, 18911429660,
  18911429700, 18911429702, 18911430100, 18911430101, 18911430142, 18911430143, 18911438940, 18911438942, 18911438961, 18911438963, 18911439824, 18911439845,
  18911448664, 18911448665, 18911449106, 18911623719, 18911623720, 18911624140, 18911624160, 18911624162, 18911624182, 18911624602, 18911624603, 18911633421,
  18911633423, 18911633442, 18911633444, 18911634305, 18911634326, 18911642704, 18911643124, 18911643125, 18911643166, 18911643167, 18911643566, 18911643586,
  18911643588, 18911643608, 18911652848, 18911652869, 18911837626, 18911837627, 18911838068, 18911847329, 18911847350, 18915504057, 18915504058, 18915504078,
  18915504079, 18915504499, 18915504520, 18915513339, 18915513340, 18915513760, 18915513780, 18915513782, 18915513802, 18915514222, 18915514223, 18915523042,
  18915523063, 18915523483, 18915523484, 18915523504, 18915523505, 18915707820, 18915707821, 18915708241, 18915708261, 18915708263, 18915708283, 18915708703,
  18915708704, 18915717522, 18915717524, 18915717543, 18915717545, 18915718406, 18915718427, 18915726805, 18915727225, 18915727226, 18915727267, 18915727268,
  18915727667, 18915727687, 18915727689, 18915727709, 18915736949, 18915736970, 18915912004, 18915912025, 18915912445, 18915912446, 18915912466, 18915912467,
  18915921286, 18915921706, 18915921707, 18915921748, 18915921749, 18915922148, 18915922168, 18915922170, 18915922190, 18915930988, 18915930989, 18915931009,
  18915931010, 18915931429, 18915931431, 18915931450, 18915931452, 18915931871, 18915931872, 18915931892, 18915931893, 18915940712, 18915941153, 18915941154,
  18916125911, 18916125932, 18916135193, 18916135634, 18916135635, 18920005828, 18920005829, 18920006270, 18920015531, 18920015552, 18920210012, 18920210033,
  18920219294, 18920219735, 18920219736, 18996981894, 18996982335, 18996982336, 18996991596, 18996991597, 18996991617, 18996991618, 18996992038, 18996992059,
  18997001320, 18997186077, 18997186078, 18997186098, 18997186099, 18997186519, 18997186540, 18997195359, 18997195360, 18997195780, 18997195800, 18997195802,
  18997195822, 18997196242, 18997196243, 18997205062, 18997205083, 18997205503, 18997205504, 18997205524, 18997205525, 18997390282, 18997399543, 18997399564,
  18997399984, 18997399985, 18997400005, 18997400006, 18997409266, 18997409267, 18997409708, 19001270178, 19001270179, 19001270199, 19001270200, 19001270620,
  19001270641, 19001279460, 19001279461, 19001279881, 19001279901, 19001279903, 19001279923, 19001280343, 19001280344, 19001289163, 19001289184, 19001289604,
  19001289605, 19001289625, 19001289626, 19001473941, 19001473942, 19001474362, 19001474382, 19001474384, 19001474404, 19001474824, 19001474825, 19001483643,
  19001483645, 19001483664, 19001483666, 19001484527, 19001484548, 19001492926, 19001493346, 19001493347, 19001493388, 19001493389, 19001493788, 19001493808,
  19001493810, 19001493830, 19001503070, 19001503091, 19001678125, 19001678146, 19001678566, 19001678567, 19001678587, 19001678588, 19001687407, 19001687827,
  19001687828, 19001687869, 19001687870, 19001688269, 19001688289, 19001688291, 19001688311, 19001697109, 19001697110, 19001697130, 19001697131, 19001697550,
  19001697552, 19001697571, 19001697573, 19001697992, 19001697993, 19001698013, 19001698014, 19001706833, 19001707274, 19001707275, 19001892032, 19001892053,
  19001901314, 19001901755, 19001901756, 19005558484, 19005567745, 19005567766, 19005568186, 19005568187, 19005568207, 19005568208, 19005577468, 19005577469,
  19005577910, 19005762226, 19005762247, 19005762667, 19005762668, 19005762688, 19005762689, 19005771508, 19005771928, 19005771929, 19005771970, 19005771971,
  19005772370, 19005772390, 19005772392, 19005772412, 19005781210, 19005781211, 19005781231, 19005781232, 19005781651, 19005781653, 19005781672, 19005781674,
  19005782093, 19005782094, 19005782114, 19005782115, 19005790934, 19005791375, 19005791376, 19005966430, 19005966431, 19005966872, 19005975691, 19005975692,
  19005975712, 19005975713, 19005976132, 19005976134, 19005976153, 19005976155, 19005976574, 19005976575, 19005976595, 19005976596, 19005985394, 19005985414,
  19005985416, 19005985436, 19005985835, 19005985836, 19005985877, 19005985878, 19005986298, 19005995117, 19005995118, 19005995138, 19005995139, 19005995559,
  19005995580, 19006179896, 19006180337, 19006180338, 19006189598, 19006189599, 19006189619, 19006189620, 19006190040, 19006190061, 19006199322, 19010060234,
  19010060255, 19010069516, 19010069957, 19010069958, 19010263997, 19010264438, 19010264439, 19010273699, 19010273700, 19010273720, 19010273721, 19010274141,
  19010274162, 19010283423, 19010477904, 19091538070, 19091538071, 19091538512, 19091547773, 19091547794, 19091742254, 19091742275, 19091751536, 19091751977,
  19091751978, 19095826355, 19095826376, 19095835637, 19095836078, 19095836079, 19096030118, 19096030559, 19096030560, 19096039820, 19096039821, 19096039841,
  19096039842, 19096040262, 19096040283, 19096049544, 19096244025, 19100328126, 20708016450, 20708016471, 20708025732, 20708026173, 20708026174, 20708220213,
  20708220654, 20708220655, 20708229915, 20708229916, 20708229936, 20708229937, 20708230357, 20708230378, 20708239639, 20708434120, 20712304314, 20712304755,
  20712304756, 20712314016, 20712314017, 20712314037, 20712314038, 20712314458, 20712314479, 20712323740, 20712508497, 20712508498, 20712508518, 20712508519,
  20712508939, 20712508960, 20712517779, 20712517780, 20712518200, 20712518220, 20712518222, 20712518242, 20712518662, 20712518663, 20712527482, 20712527503,
  20712527923, 20712527924, 20712527944, 20712527945, 20712712702, 20712721963, 20712721984, 20712722404, 20712722405, 20712722425, 20712722426, 20712731686,
  20712731687, 20712732128, 20716602322, 20716796803, 20716806064, 20716806085, 20716806505, 20716806506, 20716806526, 20716806527, 20716815787, 20716815788,
  20716816229, 20717010268, 20717010269, 20717010710, 20717019971, 20717019992, 20798070435, 20798070876, 20798070877, 20798080137, 20798080138, 20798080158,
  20798080159, 20798080579, 20798080600, 20798089861, 20798274618, 20798274619, 20798274639, 20798274640, 20798275060, 20798275081, 20798283900, 20798283901,
  20798284321, 20798284341, 20798284343, 20798284363, 20798284783, 20798284784, 20798293603, 20798293624, 20798294044, 20798294045, 20798294065, 20798294066,
  20798478823, 20798488084, 20798488105, 20798488525, 20798488526, 20798488546, 20798488547, 20798497807, 20798497808, 20798498249, 20802358719, 20802358720,
  20802358740, 20802358741, 20802359161, 20802359182, 20802368001, 20802368002, 20802368422, 20802368442, 20802368444, 20802368464, 20802368884, 20802368885,
  20802377704, 20802377725, 20802378145, 20802378146, 20802378166, 20802378167, 20802562482, 20802562483, 20802562903, 20802562923, 20802562925, 20802562945,
  20802563365, 20802563366, 20802572184, 20802572186, 20802572205, 20802572207, 20802573068, 20802573089, 20802581467, 20802581887, 20802581888, 20802581929,
  20802581930, 20802582329, 20802582349, 20802582351, 20802582371, 20802591611, 20802591632, 20802766666, 20802766687, 20802767107, 20802767108, 20802767128,
  20802767129, 20802775948, 20802776368, 20802776369, 20802776410, 20802776411, 20802776810, 20802776830, 20802776832, 20802776852, 20802785650, 20802785651,
  20802785671, 20802785672, 20802786091, 20802786093, 20802786112, 20802786114, 20802786533, 20802786534, 20802786554, 20802786555, 20802795374, 20802795815,
  20802795816, 20802980573, 20802980594, 20802989855, 20802990296, 20802990297, 20806647025, 20806656286, 20806656307, 20806656727, 20806656728, 20806656748,
  20806656749, 20806666009, 20806666010, 20806666451, 20806850767, 20806850788, 20806851208, 20806851209, 20806851229, 20806851230, 20806860049, 20806860469,
  20806860470, 20806860511, 20806860512, 20806860911, 20806860931, 20806860933, 20806860953, 20806869751, 20806869752, 20806869772, 20806869773, 20806870192,
  20806870194, 20806870213, 20806870215, 20806870634, 20806870635, 20806870655, 20806870656, 20806879475, 20806879916, 20806879917, 20807054971, 20807054972,
  20807055413, 20807064232, 20807064233, 20807064253, 20807064254, 20807064673, 20807064675, 20807064694, 20807064696, 20807065115, 20807065116, 20807065136,
  20807065137, 20807073935, 20807073955, 20807073957, 20807073977, 20807074376, 20807074377, 20807074418, 20807074419, 20807074839, 20807083658, 20807083659,
  20807083679, 20807083680, 20807084100, 20807084121, 20807268437, 20807268878, 20807268879, 20807278139, 20807278140, 20807278160, 20807278161, 20807278581,
  20807278602, 20807287863, 20811148775, 20811148796, 20811158057, 20811158498, 20811158499, 20811352538, 20811352979, 20811352980, 20811362240, 20811362241,
  20811362261, 20811362262, 20811362682, 20811362703, 20811371964, 20811566445, 20888134564, 20888329045, 20888338306, 20888338327, 20888338747, 20888338748,
  20888338768, 20888338769, 20888348029, 20888348030, 20888348471, 20888542510, 20888542511, 20888542952, 20888552213, 20888552234, 20892413146, 20892422407,
  20892422428, 20892422848, 20892422849, 20892422869, 20892422870, 20892432130, 20892432131, 20892432572, 20892616888, 20892616909, 20892617329, 20892617330,
  20892617350, 20892617351, 20892626170, 20892626590, 20892626591, 20892626632, 20892626633, 20892627032, 20892627052, 20892627054, 20892627074, 20892635872,
  20892635873, 20892635893, 20892635894, 20892636313, 20892636315, 20892636334, 20892636336, 20892636755, 20892636756, 20892636776, 20892636777, 20892645596,
  20892646037, 20892646038, 20892821092, 20892821093, 20892821534, 20892830353, 20892830354, 20892830374, 20892830375, 20892830794, 20892830796, 20892830815,
  20892830817, 20892831236, 20892831237, 20892831257, 20892831258, 20892840056, 20892840076, 20892840078, 20892840098, 20892840497, 20892840498, 20892840539,
  20892840540, 20892840960, 20892849779, 20892849780, 20892849800, 20892849801, 20892850221, 20892850242, 20893034558, 20893034999, 20893035000, 20893044260,
  20893044261, 20893044281, 20893044282, 20893044702, 20893044723, 20893053984, 20896710712, 20896710713, 20896711154, 20896720415, 20896720436, 20896905193,
  20896905194, 20896905635, 20896914454, 20896914455, 20896914475, 20896914476, 20896914895, 20896914897, 20896914916, 20896914918, 20896915337, 20896915338,
  20896915358, 20896915359, 20896924157, 20896924177, 20896924179, 20896924199, 20896924598, 20896924599, 20896924640, 20896924641, 20896925061, 20896933880,
  20896933881, 20896933901, 20896933902, 20896934322, 20896934343, 20897109377, 20897109398, 20897118638, 20897118658, 20897118660, 20897118680, 20897119079,
  20897119080, 20897119121, 20897119122, 20897119542, 20897127920, 20897127941, 20897128802, 20897128804, 20897128823, 20897128825, 20897137643, 20897137644,
  20897138064, 20897138084, 20897138086, 20897138106, 20897138526, 20897138527, 20897322842, 20897322843, 20897322863, 20897322864, 20897323284, 20897323305,
  20897332124, 20897332125, 20897332545, 20897332565, 20897332567, 20897332587, 20897333007, 20897333008, 20897341827, 20897341848, 20897342268, 20897342269,
  20897342289, 20897342290, 20901202760, 20901203201, 20901203202, 20901212462, 20901212463, 20901212483, 20901212484, 20901212904, 20901212925, 20901222186,
  20901406943, 20901406944, 20901406964, 20901406965, 20901407385, 20901407406, 20901416225, 20901416226, 20901416646, 20901416666, 20901416668, 20901416688,
  20901417108, 20901417109, 20901425928, 20901425949, 20901426369, 20901426370, 20901426390, 20901426391, 20901611148, 20901620409, 20901620430, 20901620850,
  20901620851, 20901620871, 20901620872, 20901630132, 20901630133, 20901630574, 20982681017, 20982681038, 20982690299, 20982690740, 20982690741, 20982884780,
  20982885221, 20982885222, 20982894482, 20982894483, 20982894503, 20982894504, 20982894924, 20982894945, 20982904206, 20983098687, 20986968881, 20986969322,
  20986969323, 20986978583, 20986978584, 20986978604, 20986978605, 20986979025, 20986979046, 20986988307, 20987173064, 20987173065, 20987173085, 20987173086,
  20987173506, 20987173527, 20987182346, 20987182347, 20987182767, 20987182787, 20987182789, 20987182809, 20987183229, 20987183230, 20987192049, 20987192070,
  20987192490, 20987192491, 20987192511, 20987192512, 20987377269, 20987386530, 20987386551, 20987386971, 20987386972, 20987386992, 20987386993, 20987396253,
  20987396254, 20987396695, 20991266889, 20991461370, 20991470631, 20991470652, 20991471072, 20991471073, 20991471093, 20991471094, 20991480354, 20991480355,
  20991480796, 20991674835, 20991674836, 20991675277, 20991684538, 20991684559, 22693715152, 22693715153, 22693715594, 22693724855, 22693724876, 22693919336,
  22693919357, 22693928618, 22693929059, 22693929060, 22698003437, 22698003458, 22698012719, 22698013160, 22698013161, 22698207200, 22698207641, 22698207642,
  22698216902, 22698216903, 22698216923, 22698216924, 22698217344, 22698217365, 22698226626, 22698421107, 22702505208, 22783769558, 22783769579, 22783778840,
  22783779281, 22783779282, 22783973321, 22783973762, 22783973763, 22783983023, 22783983024, 22783983044, 22783983045, 22783983465, 22783983486, 22783992747,
  22784187228, 22788057422, 22788057863, 22788057864, 22788067124, 22788067125, 22788067145, 22788067146, 22788067566, 22788067587, 22788076848, 22788261605,
  22788261606, 22788261626, 22788261627, 22788262047, 22788262068, 22788270887, 22788270888, 22788271308, 22788271328, 22788271330, 22788271350, 22788271770,
  22788271771, 22788280590, 22788280611, 22788281031, 22788281032, 22788281052, 22788281053, 22788465810, 22788475071, 22788475092, 22788475512, 22788475513,
  22788475533, 22788475534, 22788484794, 22788484795, 22788485236, 22792355430, 22792549911, 22792559172, 22792559193, 22792559613, 22792559614, 22792559634,
  22792559635, 22792568895, 22792568896, 22792569337, 22792763376, 22792763377, 22792763818, 22792773079, 22792773100, 22874037450, 22878121551, 22878316032,
  22878325293, 22878325314, 22878325734, 22878325735, 22878325755, 22878325756, 22878335016, 22878335017, 22878335458, 22878529497, 22878529498, 22878529939,
  22878539200, 22878539221, 22882613598, 22882613599, 22882614040, 22882623301, 22882623322, 22882817782, 22882817803, 22882827064, 22882827505, 22882827506
]

/-- The second shell of E₈: the codes `shell2Codes`, decoded. A reading of E₈ through the fold of the golden-fold
route (the E₈ folding clock's door). -/
def shell2 : List (Fin 8 → ℤ) := shell2Codes.map decode21

set_option maxRecDepth 100000 in
/-- The codes are strictly increasing, the decoded list has 2160 entries, each with vᵀ E₈ v = 4, and packing the
decoded list gives the codes back. A reading of E₈ through the fold of the golden-fold route (the E₈ folding
clock's door). -/
theorem shell2_spec :
    shell2Codes.IsChain (· < ·) ∧ shell2.length = 2160 ∧ (∀ v ∈ shell2, RH.DLadder.Qi v = 4) ∧
      shell2.map enc21 = shell2Codes := by
  decide +kernel

/-- The decoded second shell has no repeated vector. A reading of E₈ through the fold of the golden-fold route (the
E₈ folding clock's door). -/
theorem shell2_nodup : shell2.Nodup := by
  obtain ⟨hc, -, -, he⟩ := shell2_spec
  apply List.Nodup.of_map enc21
  rw [he]
  exact (List.isChain_iff_pairwise.mp hc).imp (fun h => ne_of_lt h)

/-- The list is the whole second shell: the set of v in ℤ⁸ with vᵀ E₈ v = 4 is the set of entries of `shell2`, by
the count `RH.DLadder.rE8_eq`, which gives 240 σ₃(2) = 2160 such vectors. A reading of E₈ through the fold of the
golden-fold route (the E₈ folding clock's door). -/
theorem shell2_eq : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4} = {v | v ∈ shell2} := by
  have hS : ({v : Fin 8 → ℤ | RH.DLadder.Qi v = 4}).ncard = 2160 := by
    have h := RH.DLadder.rE8_eq 2 (by norm_num)
    have h9 : ArithmeticFunction.sigma 3 2 = 9 := by decide
    rw [h9] at h
    unfold RH.DLadder.rE8 at h
    rw [← Nat.card_coe_set_eq]
    exact h
  have hT : ({v | v ∈ shell2} : Set (Fin 8 → ℤ)) = ↑shell2.toFinset := by ext v; simp
  symm
  apply Set.eq_of_subset_of_ncard_le
  · intro v hv; exact shell2_spec.2.2.1 v hv
  · rw [hS, hT, Set.ncard_coe_finset, List.toFinset_card_of_nodup shell2_nodup, shell2_spec.2.1]
  · exact Set.finite_of_ncard_ne_zero (by rw [hS]; norm_num)

/-- The values 4ν for the five reduced norms met on the second shell, ν = φ⁻², 2, φ + 2, 2φ + 2, 3φ + 2, that is
ν = 2 + bφ for b = −1, …, 3; each a pair (a, b) standing for a + bφ. A reading of E₈ through the fold of the
golden-fold route (the E₈ folding clock's door). -/
def shell2Nu : Fin 5 → GoldenIcosian.Z2 := ![(8, -4), (8, 0), (8, 4), (8, 8), (8, 12)]

/-- The norm from ℚ(√5) on ℤ[φ]: N(a + bφ) = a² + ab − b², in the pair encoding. A reading of E₈ through the fold
of the golden-fold route (the E₈ folding clock's door). -/
def normZ (z : GoldenIcosian.Z2) : ℤ := z.1 ^ 2 + z.1 * z.2 - z.2 ^ 2

/-- The five values of ν have norms 1, 4, 5, 4, 1; the numbers 1, 5, 6, 5, 1 are 1 where the norm is one and
1 + N(ν) otherwise; and twice σ₃(2) is their sum, 18. A reading of E₈ through the fold of the golden-fold route
(the E₈ folding clock's door). -/
theorem shell2_hecke :
    (∀ k, normZ ((shell2Nu k).1 / 4, (shell2Nu k).2 / 4) = ![1, 4, 5, 4, 1] k) ∧
    (∀ k, (![1, 5, 6, 5, 1] k : ℤ) =
      if normZ ((shell2Nu k).1 / 4, (shell2Nu k).2 / 4) = 1 then 1
      else 1 + normZ ((shell2Nu k).1 / 4, (shell2Nu k).2 / 4)) ∧
    2 * ArithmeticFunction.sigma 3 2 = 1 + 5 + 6 + 5 + 1 := by
  refine ⟨by decide, by decide, by decide⟩

set_option maxRecDepth 100000 in
/-- On the second shell the reduced norms of the icosians take the five values of `shell2Nu`, the k-th exactly 120
times the k-th of (1, 5, 6, 5, 1), and no other value. A reading of E₈ through the fold of the golden-fold route
(the E₈ folding clock's door). -/
theorem shell2_split :
    (∀ k, (shell2.filter fun v => (foldZ (toSRE v)).half.nrdRaw = shell2Nu k).length = 120 * ![1, 5, 6, 5, 1] k) ∧
    ∀ v ∈ shell2, ∃ k, (foldZ (toSRE v)).half.nrdRaw = shell2Nu k := by
  decide +kernel

/-- The second shell through the fold: the vectors of E₈ with vᵀ E₈ v = 4 number 240 σ₃(2), with σ₃(2) = 9; split
by the reduced norm ν of their icosian they number 120 · (1, 5, 6, 5, 1) over ν = φ⁻², 2, φ + 2, 2φ + 2, 3φ + 2;
and every one has its ν among the five. It sets the counting function of E₈, with L-function ζ(s) ζ(s − 3), against
that of the golden field, whose zeta function is ζ · L(·, χ₅). A reading of E₈ through the fold of the golden-fold
route (the E₈ folding clock's door). -/
theorem second_shell :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4}.ncard = 240 * ArithmeticFunction.sigma 3 2 ∧
    ArithmeticFunction.sigma 3 2 = 9 ∧
    (∀ k, {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4 ∧ (foldZ (toSRE v)).half.nrdRaw = shell2Nu k}.ncard =
      120 * ![1, 5, 6, 5, 1] k) ∧
    ∀ v : Fin 8 → ℤ, RH.DLadder.Qi v = 4 → ∃ k, (foldZ (toSRE v)).half.nrdRaw = shell2Nu k := by
  have h9 : ArithmeticFunction.sigma 3 2 = 9 := by decide
  have hmem : ∀ v : Fin 8 → ℤ, RH.DLadder.Qi v = 4 ↔ v ∈ shell2 := fun v => by
    have := congrArg (v ∈ ·) shell2_eq; simpa using this
  refine ⟨?_, h9, fun k => ?_, fun v hv => shell2_split.2 v ((hmem v).1 hv)⟩
  · rw [shell2_eq, h9]
    have hT : ({v | v ∈ shell2} : Set (Fin 8 → ℤ)) = ↑shell2.toFinset := by ext v; simp
    rw [hT, Set.ncard_coe_finset, List.toFinset_card_of_nodup shell2_nodup, shell2_spec.2.1]
  · have hT : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 4 ∧ (foldZ (toSRE v)).half.nrdRaw = shell2Nu k} =
        ↑(shell2.filter fun v => (foldZ (toSRE v)).half.nrdRaw = shell2Nu k).toFinset := by
      ext v; simp [hmem]
    rw [hT, Set.ncard_coe_finset, List.toFinset_card_of_nodup (shell2_nodup.filter _), shell2_split.1 k]

end RH.Connect.H4Fold

/-! The main statements, each printed with what it depends on. -/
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
#print axioms RH.Connect.H4Fold.nrd_fst_fold
#print axioms RH.Connect.H4Fold.shell2_eq
#print axioms RH.Connect.H4Fold.shell2_hecke
#print axioms RH.Connect.H4Fold.second_shell
