-- MOVED from intake/raw/plans_2026-11-20/level_join/Phi4Cert.lean@b75b7a677 (whole file, raw).
import Definitions.Def_RH_Tower_FillM8
import Mathlib

/-!
# The Brandt side of the φ⁴ lower form on the certified prime levels

On each of the 58 prime-level certificates `c11 … c293`, the golden sector of the Hecke-2 Brandt matrix `B` (the sum of
its eigenspaces at the roots `φ⁻¹`, `−φ` of `T² + T − 1`) is the kernel of the integer matrix `B² + B − 1`. At the levels
23, 67, 107, 167, 191, 199 it has dimension 2, at 251 dimension 4, with an explicit integer basis; at the other 51
levels `B² + B − 1` is invertible and the sector is `{0}`. The Hecke-2 part of the form's `QE` on a certificate is
`(a²/2)(tr B² − 9)`, nonnegative at every level and `0` at level 13.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace RH.LevelJoin.Phi4Cert

open RH.FillM8 Matrix

/-! ## §1 Integer arrays as real matrices -/

/-- An integer array read as a real matrix. -/
def toM {m n : ℕ} (A : Fin m → Fin n → ℤ) : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => (A i j : ℝ)

/-- A product of integer arrays checked entrywise is the product of the real matrices. -/
theorem toM_mul {m n p : ℕ} (A : Fin m → Fin n → ℤ) (B : Fin n → Fin p → ℤ) (C : Fin m → Fin p → ℤ)
    (h : ∀ i j, ∑ l, A i l * B l j = C i j) : toM A * toM B = toM C := by
  ext i j
  simp only [toM, Matrix.mul_apply, Matrix.of_apply]
  rw [← h i j]
  push_cast
  rfl

/-- An `m × n` integer array from rows (missing entries are `0`). -/
def mkRect (m n : ℕ) (rows : List (List ℤ)) : Fin m → Fin n → ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- `B² + B − 1` on integer arrays. -/
def goldZ {n : ℕ} (B : Fin n → Fin n → ℤ) : Fin n → Fin n → ℤ :=
  fun i j => ∑ k, B i k * B k j + B i j - if i = j then 1 else 0

/-- `B² + B − 1` as a real matrix: its kernel is the golden sector of `B`. On the proof path it is the operator whose
kernel the thesis's `G` projects onto. -/
def goldR {n : ℕ} (B : Fin n → Fin n → ℤ) : Matrix (Fin n) (Fin n) ℝ := toM B * toM B + toM B - 1

theorem goldR_eq {n : ℕ} (B : Fin n → Fin n → ℤ) : goldR B = toM (goldZ B) := by
  ext i j
  simp only [goldR, goldZ, toM, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

/-! ## §2 Eigenvectors at the golden roots lie in the kernel of `B² + B − 1` -/

/-- A real eigenvector of a square matrix at a root of `T² + T − 1` is killed by `B² + B − 1`. On the proof path it
identifies the golden sector of `T₂` (eigenvalues `φ⁻¹`, `−φ`) with a kernel of an integer matrix. -/
theorem gold_mulVec_eq_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (hlam : lam ^ 2 + lam - 1 = 0)
    (w : Fin n → ℝ) (hw : B *ᵥ w = lam • w) : (B * B + B - 1) *ᵥ w = 0 := by
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, hw, Matrix.one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  linear_combination (w i) * hlam

/-- A matrix with an integer `N` and a nonzero `d` with `M N = d · 1` kills no nonzero real vector. -/
theorem eq_zero_of_mul_eq {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (d : ℝ) (hd : d ≠ 0)
    (h : M * N = d • 1) (w : Fin n → ℝ) (hw : M *ᵥ w = 0) : w = 0 := by
  have h1 : M * (d⁻¹ • N) = 1 := by rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have h2 : (d⁻¹ • N) * M = 1 := mul_eq_one_comm.mp h1
  calc w = ((d⁻¹ • N) * M) *ᵥ w := by rw [h2, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero]

/-- The golden sector of `B` is `{0}`: no nonzero real vector is an eigenvector of `B` at a root of `T² + T − 1`. On
the proof path it says that the thesis's `G` vanishes at the level. -/
def NoGolden {n : ℕ} (B : Fin n → Fin n → ℤ) : Prop :=
  ∀ lam : ℝ, lam ^ 2 + lam - 1 = 0 → ∀ w : Fin n → ℝ, toM B *ᵥ w = lam • w → w = 0

/-- If `B² + B − 1` (checked entrywise to be `M`) has `M N = d · 1` with `d ≠ 0`, the golden sector of `B` is `{0}`.
On the proof path it is the door from the per-level kernel checks to the vanishing of `G`. -/
theorem noGolden_of_inv {n : ℕ} (B : Fin n → Fin n → ℤ) (M N : Fin n → Fin n → ℤ) (d : ℤ)
    (hgold : ∀ i j, goldZ B i j = M i j) (hinv : ∀ i j, ∑ l, M i l * N l j = if i = j then d else 0)
    (hd : d ≠ 0) : NoGolden B := by
  intro lam hlam w hw
  have hM : goldZ B = M := funext fun i => funext fun j => hgold i j
  have hmul : toM M * toM N = (d : ℝ) • 1 := by
    rw [toM_mul M N _ hinv]
    ext i j
    simp only [toM, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  refine eq_zero_of_mul_eq (toM M) (toM N) d (by exact_mod_cast hd) hmul w ?_
  rw [← hM, ← goldR_eq]
  exact gold_mulVec_eq_zero (toM B) lam hlam w hw

/-- The kernel of `B² + B − 1` over `ℝ` is spanned by the integer vectors `V t`, and they are linearly independent.
On the proof path it is the golden sector that the thesis's `G` projects onto, with an explicit basis. -/
def GoldenSectorSpan {n k : ℕ} (B : Fin n → Fin n → ℤ) (V : Fin k → Fin n → ℤ) : Prop :=
  (∀ t, goldR B *ᵥ (fun j => (V t j : ℝ)) = 0) ∧
  LinearIndependent ℝ (fun t => fun j => (V t j : ℝ)) ∧
  ∀ w : Fin n → ℝ, goldR B *ᵥ w = 0 → ∃ g : Fin k → ℝ, w = ∑ t, g t • fun j => (V t j : ℝ)

/-- The coordinate rows at the positions `P`. -/
def coordM {n k : ℕ} (P : Fin k → Fin n) : Fin k → Fin n → ℤ := fun t j => if j = P t then 1 else 0

theorem coordM_mulVec {n k : ℕ} (P : Fin k → Fin n) (u : Fin n → ℝ) : toM (coordM P) *ᵥ u = fun t => u (P t) := by
  ext t
  simp [toM, coordM, Matrix.mulVec, dotProduct]

/-- From integer certificates: `B² + B − 1 = M`; `M V t = 0`; `V s (P t) ≠ 0` exactly when `s = t`; and `L_m M + L_p E_P
= d · 1` with `E_P` the coordinate rows at `P` and `d ≠ 0` (so a kernel vector vanishing at `P` is `0`). Then the `V t`
are a basis of the golden sector of `B`. On the proof path it is the door from the per-level kernel checks to the
golden sector the thesis's `G` lives on. -/
theorem goldenSectorSpan_of_cert {n k : ℕ} (B : Fin n → Fin n → ℤ) (M : Fin n → Fin n → ℤ) (V : Fin k → Fin n → ℤ)
    (P : Fin k → Fin n) (Lm : Fin n → Fin n → ℤ) (Lp : Fin n → Fin k → ℤ) (d : ℤ)
    (hgold : ∀ i j, goldZ B i j = M i j) (hker : ∀ t i, ∑ j, M i j * V t j = 0)
    (hpat : ∀ s t, (V s (P t) = 0 ↔ s ≠ t))
    (hleft : ∀ i j, ∑ l, Lm i l * M l j + ∑ t, Lp i t * (if j = P t then 1 else 0) = if i = j then d else 0)
    (hd : d ≠ 0) : GoldenSectorSpan B V := by
  have hM : goldR B = toM M := by rw [goldR_eq]; exact congrArg toM (funext fun i => funext fun j => hgold i j)
  set v : Fin k → Fin n → ℝ := fun t j => (V t j : ℝ) with hv
  have hvker : ∀ t, goldR B *ᵥ v t = 0 := by
    intro t; rw [hM]; ext i
    simp only [toM, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hv]
    exact_mod_cast hker t i
  have hdiag : ∀ s t, v s (P t) = if s = t then v t (P t) else 0 := by
    intro s t
    split_ifs with h
    · rw [h]
    · simp only [hv]; exact_mod_cast (hpat s t).mpr h
  have hne : ∀ t, v t (P t) ≠ 0 := by
    intro t; simp only [hv]; exact_mod_cast fun h => (hpat t t).mp h rfl
  have heval : ∀ (g : Fin k → ℝ) t, (∑ s, g s • v s) (P t) = g t * v t (P t) := by
    intro g t
    rw [Finset.sum_apply, Finset.sum_eq_single t]
    · simp
    · intro s _ hs; simp [hdiag s t, hs]
    · simp
  refine ⟨hvker, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg t
    have := heval g t
    rw [hg] at this
    simp only [Pi.zero_apply] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (hne t)
  · intro w hw
    refine ⟨fun t => w (P t) / v t (P t), ?_⟩
    set u := w - ∑ t, (fun t => w (P t) / v t (P t)) t • v t with hu
    have hum : toM M *ᵥ u = 0 := by
      rw [← hM, hu, Matrix.mulVec_sub, hw, Matrix.mulVec_sum]
      simp [Matrix.mulVec_smul, hvker]
    have hup : ∀ t, u (P t) = 0 := by
      intro t
      rw [hu, Pi.sub_apply, heval]
      field_simp [hne t]
      ring
    have hL : toM Lm * toM M + toM Lp * toM (coordM P) = (d : ℝ) • 1 := by
      ext i j
      have h := hleft i j
      have h' := congrArg (Int.cast : ℤ → ℝ) h
      simp only [toM, coordM, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul]
      push_cast at h' ⊢
      rw [h']
      split_ifs <;> simp
    have hdu : (d : ℝ) • u = 0 := by
      have : ((d : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ u = (d : ℝ) • u := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [← this, ← hL, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hum, coordM_mulVec]
      have : (fun t => u (P t)) = 0 := funext hup
      rw [this, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    have hu0 : u = 0 := (smul_eq_zero.mp hdu).resolve_left (by exact_mod_cast hd)
    exact (sub_eq_zero.mp (hu ▸ hu0))

/-- The dimension of the golden sector under a certified basis. -/
theorem finrank_goldenSector {n k : ℕ} (B : Fin n → Fin n → ℤ) (V : Fin k → Fin n → ℤ)
    (h : GoldenSectorSpan B V) : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR B))) = k := by
  obtain ⟨hker, hli, hspan⟩ := h
  have : LinearMap.ker (Matrix.toLin' (goldR B)) = Submodule.span ℝ (Set.range fun t => fun j => (V t j : ℝ)) := by
    apply le_antisymm
    · intro w hw
      rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw
      obtain ⟨g, rfl⟩ := hspan w hw
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.toLin'_apply]
      exact hker t
  rw [this, finrank_span_eq_card hli, Fintype.card_fin]

/-! ## §3 The Hecke-2 part of `QE` -/

/-- The trace of the square of a certificate's matrix. -/
def trBSq {n : ℕ} (c : BrandtCert n) : ℤ := ∑ i, ∑ j, c.B i j * c.B j i

/-- A certificate's masses as reals. -/
def massR {n : ℕ} (c : BrandtCert n) : Fin n → ℝ := fun i => (c.mass i : ℝ)

/-- The mass symmetrisation `D^{1/2} B D^{−1/2}`, `D = diag(m)`. -/
noncomputable def symm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => Real.sqrt (m i)) * B * Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹)

/-- The mass symmetrisation of `B` has the trace of its square equal to that of `B`. On the proof path it lets the
thesis's `Tr Z²` on `T₂ = symm B / √2` be read off the integer certificate. -/
theorem trace_symm_sq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) :
    Matrix.trace (symm B m * symm B m) = Matrix.trace (B * B) := by
  have hinv : Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹) * Matrix.diagonal (fun i => Real.sqrt (m i)) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext i
    exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hm i)).ne'
  unfold symm
  set Dl := Matrix.diagonal (fun i => Real.sqrt (m i))
  set Dr := Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹)
  have : Dl * B * Dr * (Dl * B * Dr) = Dl * (B * B * Dr) := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Dr Dl, hinv, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- The Hecke-2 part of the thesis's `Tr Z² − e²` on a level: `Z = a T₂`, `T₂ = symm B m / √2`, `e = 3a/√2`. -/
noncomputable def qeTwo {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) (a : ℝ) : ℝ :=
  Matrix.trace ((a • (Real.sqrt 2)⁻¹ • symm B m) * (a • (Real.sqrt 2)⁻¹ • symm B m)) - (a * 3 / Real.sqrt 2) ^ 2

/-- With only the Hecke index 2 present, `Tr Z² − e² = (a²/2)(tr B² − 9)`. On the proof path it is the exact value of
`QE`'s Hecke-2 part, up to the factor `12/(p − 1)`. -/
theorem qeTwo_eq {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) (a : ℝ) :
    qeTwo B m a = a ^ 2 / 2 * (Matrix.trace (B * B) - 9) := by
  unfold qeTwo
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, trace_symm_sq B m hm]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  simp only [smul_eq_mul]
  field_simp
  rw [h2]
  ring

/-- The trace of `B²` of a certificate, read as a real matrix, is the integer `trBSq`. -/
theorem trace_toM_sq {n : ℕ} (c : BrandtCert n) : Matrix.trace (toM c.B * toM c.B) = (trBSq c : ℝ) := by
  simp [Matrix.trace, Matrix.mul_apply, toM, trBSq]

/-- On a certificate with positive masses, the Hecke-2 part of `Tr Z² − e²` is `(a²/2)(trBSq − 9)`. -/
theorem qeTwo_cert {n : ℕ} (c : BrandtCert n) (hm : ∀ i, 0 < c.mass i) (a : ℝ) :
    qeTwo (toM c.B) (massR c) a = a ^ 2 / 2 * ((trBSq c : ℝ) - 9) := by
  rw [qeTwo_eq _ _ (fun i => by simp only [massR]; exact_mod_cast hm i), trace_toM_sq]

/-- On a certificate with positive masses and `tr B² ≥ 9`, the Hecke-2 part of `QE` is nonnegative. On the proof path it
is the Brandt side of the φ⁴ lower form at the first Hecke index. -/
theorem qeTwo_nonneg_of_cert {n : ℕ} (c : BrandtCert n) (hm : ∀ i, 0 < c.mass i) (htr : 0 ≤ trBSq c - 9) (a : ℝ) :
    0 ≤ qeTwo (toM c.B) (massR c) a := by
  rw [qeTwo_cert c hm]
  have : (0 : ℝ) ≤ (trBSq c : ℝ) - 9 := by exact_mod_cast htr
  positivity

/-! ## §4 The certificates -/

/-- `B² + B − 1` at level 11, entrywise. -/
def M11 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[5, 6], [4, 7]]
theorem gold_11 : ∀ i j, goldZ c11.B i j = M11 i j := by decide +kernel
def N11 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[7, -6], [-4, 5]]
theorem inv_11 : ∀ i j, ∑ l, M11 i l * N11 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_11 : NoGolden c11.B := noGolden_of_inv c11.B M11 N11 11 gold_11 inv_11 (by decide)

/-- `B² + B − 1` at level 13, entrywise. -/
def M13 : Fin 1 → Fin 1 → ℤ := mkMat 1 [[11]]
theorem gold_13 : ∀ i j, goldZ c13.B i j = M13 i j := by decide +kernel
def N13 : Fin 1 → Fin 1 → ℤ := mkMat 1 [[1]]
theorem inv_13 : ∀ i j, ∑ l, M13 i l * N13 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_13 : NoGolden c13.B := noGolden_of_inv c13.B M13 N13 11 gold_13 inv_13 (by decide)

/-- `B² + B − 1` at level 17, entrywise. -/
def M17 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[2, 9], [3, 8]]
theorem gold_17 : ∀ i j, goldZ c17.B i j = M17 i j := by decide +kernel
def N17 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[-8, 9], [3, -2]]
theorem inv_17 : ∀ i j, ∑ l, M17 i l * N17 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_17 : NoGolden c17.B := noGolden_of_inv c17.B M17 N17 11 gold_17 inv_17 (by decide)

/-- `B² + B − 1` at level 19, entrywise. -/
def M19 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[7, 4], [8, 3]]
theorem gold_19 : ∀ i j, goldZ c19.B i j = M19 i j := by decide +kernel
def N19 : Fin 2 → Fin 2 → ℤ := mkMat 2 [[-3, 4], [8, -7]]
theorem inv_19 : ∀ i j, ∑ l, M19 i l * N19 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_19 : NoGolden c19.B := noGolden_of_inv c19.B M19 N19 11 gold_19 inv_19 (by decide)

/-- `B² + B − 1` at level 23, entrywise. -/
def M23 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[2, 3, 6], [2, 3, 6], [2, 3, 6]]
theorem gold_23 : ∀ i j, goldZ c23.B i j = M23 i j := by decide +kernel
def V23 : Fin 2 → Fin 3 → ℤ := ![![-3, 2, 0], ![-3, 0, 1]]
def P23 : Fin 2 → Fin 3 := ![1, 2]
def Lm23 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[1, 0, 0], [0, 0, 0], [0, 0, 0]]
def Lp23 : Fin 3 → Fin 2 → ℤ := mkRect 3 2 [[-3, -6], [2, 0], [0, 2]]
theorem ker_23 : ∀ t i, ∑ j, M23 i j * V23 t j = 0 := by decide +kernel
theorem pattern_23 : ∀ s t, (V23 s (P23 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_23 : ∀ i j, ∑ l, Lm23 i l * M23 l j + ∑ t, Lp23 i t * (if j = P23 t then 1 else 0) = if i = j then (2 : ℤ) else 0 := by decide +kernel
theorem goldenSector_23 : GoldenSectorSpan c23.B V23 := goldenSectorSpan_of_cert c23.B M23 V23 P23 Lm23 Lp23 2 gold_23 ker_23 pattern_23 left_23 (by decide)

/-- `B² + B − 1` at level 29, entrywise. -/
def M29 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[2, 3, 6], [1, 6, 4], [2, 4, 5]]
theorem gold_29 : ∀ i j, goldZ c29.B i j = M29 i j := by decide +kernel
def N29 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[-14, -9, 24], [-3, 2, 2], [8, 2, -9]]
theorem inv_29 : ∀ i j, ∑ l, M29 i l * N29 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_29 : NoGolden c29.B := noGolden_of_inv c29.B M29 N29 11 gold_29 inv_29 (by decide)

/-- `B² + B − 1` at level 31, entrywise. -/
def M31 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[4, 4, 3], [4, 6, 1], [6, 2, 3]]
theorem gold_31 : ∀ i j, goldZ c31.B i j = M31 i j := by decide +kernel
def N31 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[-8, 3, 7], [3, 3, -4], [14, -8, -4]]
theorem inv_31 : ∀ i j, ∑ l, M31 i l * N31 l j = if i = j then (22 : ℤ) else 0 := by decide +kernel
theorem noGolden_31 : NoGolden c31.B := noGolden_of_inv c31.B M31 N31 22 gold_31 inv_31 (by decide)

/-- `B² + B − 1` at level 37, entrywise. -/
def M37 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[3, 4, 4], [4, 4, 3], [4, 3, 4]]
theorem gold_37 : ∀ i j, goldZ c37.B i j = M37 i j := by decide +kernel
def N37 : Fin 3 → Fin 3 → ℤ := mkMat 3 [[-7, 4, 4], [4, 4, -7], [4, -7, 4]]
theorem inv_37 : ∀ i j, ∑ l, M37 i l * N37 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_37 : NoGolden c37.B := noGolden_of_inv c37.B M37 N37 11 gold_37 inv_37 (by decide)

/-- `B² + B − 1` at level 41, entrywise. -/
def M41 : Fin 4 → Fin 4 → ℤ := mkMat 4 [[2, 3, 0, 6], [1, 6, 2, 2], [0, 2, 6, 3], [2, 2, 3, 4]]
theorem gold_41 : ∀ i j, goldZ c41.B i j = M41 i j := by decide +kernel
def N41 : Fin 4 → Fin 4 → ℤ := mkMat 4 [[-74, 9, -90, 174], [3, 42, -2, -24], [-30, -2, 20, 31], [58, -24, 31, -46]]
theorem inv_41 : ∀ i j, ∑ l, M41 i l * N41 l j = if i = j then (209 : ℤ) else 0 := by decide +kernel
theorem noGolden_41 : NoGolden c41.B := noGolden_of_inv c41.B M41 N41 209 gold_41 inv_41 (by decide)

/-- `B² + B − 1` at level 43, entrywise. -/
def M43 : Fin 4 → Fin 4 → ℤ := mkMat 4 [[3, 4, 2, 2], [2, 3, 3, 3], [1, 3, 4, 3], [1, 3, 3, 4]]
theorem gold_43 : ∀ i j, goldZ c43.B i j = M43 i j := by decide +kernel
def N43 : Fin 4 → Fin 4 → ℤ := mkMat 4 [[-3, 16, -6, -6], [8, -17, 5, 5], [-3, 5, 5, -6], [-3, 5, -6, 5]]
theorem inv_43 : ∀ i j, ∑ l, M43 i l * N43 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_43 : NoGolden c43.B := noGolden_of_inv c43.B M43 N43 11 gold_43 inv_43 (by decide)

/-- `B² + B − 1` at level 47, entrywise. -/
def M47 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[2, 0, 3, 3, 3], [0, 6, 4, 0, 1], [1, 4, 3, 1, 2], [2, 0, 2, 3, 4], [1, 1, 2, 2, 5]]
theorem gold_47 : ∀ i j, goldZ c47.B i j = M47 i j := by decide +kernel
def N47 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[13, -27, 39, -30, 6], [-9, 6, -5, 14, -5], [13, -5, 6, -19, 6], [-20, 28, -38, 47, -16], [2, -5, 6, -8, 6]]
theorem inv_47 : ∀ i j, ∑ l, M47 i l * N47 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_47 : NoGolden c47.B := noGolden_of_inv c47.B M47 N47 11 gold_47 inv_47 (by decide)

/-- `B² + B − 1` at level 53, entrywise. -/
def M53 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[2, 3, 0, 3, 3], [1, 4, 2, 2, 2], [0, 2, 3, 3, 3], [1, 2, 3, 2, 3], [1, 2, 3, 3, 2]]
theorem gold_53 : ∀ i j, goldZ c53.B i j = M53 i j := by decide +kernel
def N53 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[8, -9, -42, 24, 24], [-3, 24, 2, -9, -9], [-14, 2, -9, 13, 13], [8, -9, 13, -31, 24], [8, -9, 13, 24, -31]]
theorem inv_53 : ∀ i j, ∑ l, M53 i l * N53 l j = if i = j then (55 : ℤ) else 0 := by decide +kernel
theorem noGolden_53 : NoGolden c53.B := noGolden_of_inv c53.B M53 N53 55 gold_53 inv_53 (by decide)

/-- `B² + B − 1` at level 59, entrywise. -/
def M59 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[2, 3, 0, 3, 3, 0], [1, 4, 0, 1, 3, 2], [0, 0, 3, 4, 0, 4], [1, 1, 2, 4, 1, 2], [1, 3, 0, 1, 6, 0], [0, 2, 2, 2, 0, 5]]
theorem gold_59 : ∀ i j, goldZ c59.B i j = M59 i j := by decide +kernel
def N59 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[16, -51, -42, 15, 15, 48], [-17, 26, 2, 15, -7, -18], [-28, 4, -31, 48, 4, 4], [5, 15, 24, -18, -7, -18], [5, -7, 2, -7, 4, 4], [16, -18, 2, -18, 4, 15]]
theorem inv_59 : ∀ i j, ∑ l, M59 i l * N59 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_59 : NoGolden c59.B := noGolden_of_inv c59.B M59 N59 11 gold_59 inv_59 (by decide)

/-- `B² + B − 1` at level 61, entrywise. -/
def M61 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[3, 0, 2, 3, 3], [0, 6, 3, 1, 1], [2, 3, 2, 2, 2], [3, 1, 2, 2, 3], [3, 1, 2, 3, 2]]
theorem gold_61 : ∀ i j, goldZ c61.B i j = M61 i j := by decide +kernel
def N61 : Fin 5 → Fin 5 → ℤ := mkMat 5 [[-13, -2, -2, 9, 9], [-2, -2, 9, -2, -2], [-2, 9, -24, 9, 9], [9, -2, 9, -13, -2], [9, -2, 9, -2, -13]]
theorem inv_61 : ∀ i j, ∑ l, M61 i l * N61 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_61 : NoGolden c61.B := noGolden_of_inv c61.B M61 N61 11 gold_61 inv_61 (by decide)

/-- `B² + B − 1` at level 67, entrywise. -/
def M67 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[3, 4, 2, 0, 0, 2], [2, 3, 2, 1, 1, 2], [1, 2, 2, 1, 3, 2], [0, 1, 1, 4, 2, 3], [0, 1, 3, 2, 4, 1], [1, 2, 2, 3, 1, 2]]
theorem gold_67 : ∀ i j, goldZ c67.B i j = M67 i j := by decide +kernel
def V67 : Fin 2 → Fin 6 → ℤ := ![![8, -6, 0, 1, 1, 0], ![4, -4, 1, 0, 0, 1]]
def P67 : Fin 2 → Fin 6 := ![4, 5]
def Lm67 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[-7, 14, -6, -2, 0, 0], [7, -13, 5, 2, 0, 0], [-3, 5, -1, -1, 0, 0], [-1, 2, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]
def Lp67 : Fin 6 → Fin 2 → ℤ := mkRect 6 2 [[8, 4], [-6, -4], [0, 1], [1, 0], [1, 0], [0, 1]]
theorem ker_67 : ∀ t i, ∑ j, M67 i j * V67 t j = 0 := by decide +kernel
theorem pattern_67 : ∀ s t, (V67 s (P67 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_67 : ∀ i j, ∑ l, Lm67 i l * M67 l j + ∑ t, Lp67 i t * (if j = P67 t then 1 else 0) = if i = j then (1 : ℤ) else 0 := by decide +kernel
theorem goldenSector_67 : GoldenSectorSpan c67.B V67 := goldenSectorSpan_of_cert c67.B M67 V67 P67 Lm67 Lp67 1 gold_67 ker_67 pattern_67 left_67 (by decide)

/-- `B² + B − 1` at level 71, entrywise. -/
def M71 : Fin 7 → Fin 7 → ℤ := mkMat 7 [[2, 3, 0, 3, 0, 3, 0], [1, 3, 2, 1, 1, 1, 2], [0, 4, 3, 2, 2, 0, 0], [1, 1, 1, 4, 1, 2, 1], [0, 1, 1, 1, 4, 2, 2], [1, 1, 0, 2, 2, 3, 2], [0, 2, 0, 1, 2, 2, 4]]
theorem gold_71 : ∀ i j, goldZ c71.B i j = M71 i j := by decide +kernel
def N71 : Fin 7 → Fin 7 → ℤ := mkMat 7 [[69, 42, -78, 42, 108, -189, 9], [14, -2, -1, -2, 9, -24, 9], [-52, -2, 43, -24, -68, 130, -24], [14, -2, -12, 20, 20, -46, 9], [36, 9, -34, 20, 64, -101, 9], [-63, -24, 65, -46, -101, 196, -24], [3, 9, -12, 9, 9, -24, 9]]
theorem inv_71 : ∀ i j, ∑ l, M71 i l * N71 l j = if i = j then (33 : ℤ) else 0 := by decide +kernel
theorem noGolden_71 : NoGolden c71.B := noGolden_of_inv c71.B M71 N71 33 gold_71 inv_71 (by decide)

/-- `B² + B − 1` at level 73, entrywise. -/
def M73 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[2, 3, 2, 1, 1, 2], [3, 6, 1, 0, 0, 1], [2, 1, 2, 1, 3, 2], [1, 0, 1, 4, 2, 3], [1, 0, 3, 2, 4, 1], [2, 1, 2, 3, 1, 2]]
theorem gold_73 : ∀ i j, goldZ c73.B i j = M73 i j := by decide +kernel
def N73 : Fin 6 → Fin 6 → ℤ := mkMat 6 [[-18, 4, 15, -7, -7, 15], [4, 4, -7, 4, 4, -7], [15, -7, -7, -7, 4, 4], [-7, 4, -7, 4, 4, 4], [-7, 4, 4, 4, 4, -7], [15, -7, 4, 4, -7, -7]]
theorem inv_73 : ∀ i j, ∑ l, M73 i l * N73 l j = if i = j then (22 : ℤ) else 0 := by decide +kernel
theorem noGolden_73 : NoGolden c73.B := noGolden_of_inv c73.B M73 N73 22 gold_73 inv_73 (by decide)

/-- `B² + B − 1` at level 79, entrywise. -/
def M79 : Fin 7 → Fin 7 → ℤ := mkMat 7 [[3, 1, 2, 1, 2, 1, 1], [1, 2, 2, 2, 0, 2, 2], [2, 2, 3, 1, 1, 1, 1], [1, 2, 1, 2, 1, 2, 2], [4, 0, 2, 2, 3, 0, 0], [1, 2, 1, 2, 0, 2, 3], [1, 2, 1, 2, 0, 3, 2]]
theorem gold_79 : ∀ i j, goldZ c79.B i j = M79 i j := by decide +kernel
def N79 : Fin 7 → Fin 7 → ℤ := mkMat 7 [[-10, -21, 12, -10, 6, 12, 12], [-21, -32, 23, 1, 6, 12, 12], [12, 23, -10, 1, -5, -10, -10], [-10, 1, 1, 1, 6, 1, 1], [12, 12, -10, 12, -5, -10, -10], [12, 12, -10, 1, -5, -10, 1], [12, 12, -10, 1, -5, 1, -10]]
theorem inv_79 : ∀ i j, ∑ l, M79 i l * N79 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_79 : NoGolden c79.B := noGolden_of_inv c79.B M79 N79 11 gold_79 inv_79 (by decide)

/-- `B² + B − 1` at level 83, entrywise. -/
def M83 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[2, 3, 3, 3, 0, 0, 0, 0], [1, 2, 1, 1, 2, 0, 2, 2], [1, 1, 6, 3, 0, 0, 0, 0], [1, 1, 3, 4, 0, 0, 1, 1], [0, 2, 0, 0, 3, 2, 2, 2], [0, 0, 0, 0, 4, 3, 2, 2], [0, 2, 0, 1, 2, 1, 2, 3], [0, 2, 0, 1, 2, 1, 3, 2]]
theorem gold_83 : ∀ i j, goldZ c83.B i j = M83 i j := by decide +kernel
def N83 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[16, -3, 3, -21, -42, 18, 15, 15], [-1, 0, -1, 3, 12, -6, -3, -3], [1, -1, 4, -5, -6, 2, 3, 3], [-7, 3, -5, 16, 22, -8, -10, -10], [-14, 12, -6, 22, 41, -14, -20, -20], [12, -12, 4, -16, -28, 13, 14, 14], [5, -3, 3, -10, -20, 7, 4, 15], [5, -3, 3, -10, -20, 7, 15, 4]]
theorem inv_83 : ∀ i j, ∑ l, M83 i l * N83 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_83 : NoGolden c83.B := noGolden_of_inv c83.B M83 N83 11 gold_83 inv_83 (by decide)

/-- `B² + B − 1` at level 89, entrywise. -/
def M89 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[2, 0, 0, 0, 0, 3, 3, 3], [0, 4, 2, 1, 2, 0, 1, 1], [0, 2, 6, 0, 3, 0, 0, 0], [0, 1, 0, 2, 2, 2, 2, 2], [0, 2, 3, 2, 4, 0, 0, 0], [1, 0, 0, 2, 0, 4, 2, 2], [1, 1, 0, 2, 0, 2, 2, 3], [1, 1, 0, 2, 0, 2, 3, 2]]
theorem gold_89 : ∀ i j, goldZ c89.B i j = M89 i j := by decide +kernel
def N89 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[556, 18, -444, -1104, 876, 51, 84, 84], [6, 546, -158, -213, -48, 216, -114, -114], [-148, -158, 348, -70, -147, -4, 150, 150], [-368, -213, -70, -246, 282, 62, 337, 337], [292, -48, -147, 282, 326, -136, -224, -224], [17, 216, -4, 62, -136, 612, -323, -323], [28, -114, 150, 337, -224, -323, -532, 799], [28, -114, 150, 337, -224, -323, 799, -532]]
theorem inv_89 : ∀ i j, ∑ l, M89 i l * N89 l j = if i = j then (1331 : ℤ) else 0 := by decide +kernel
theorem noGolden_89 : NoGolden c89.B := noGolden_of_inv c89.B M89 N89 1331 gold_89 inv_89 (by decide)

/-- `B² + B − 1` at level 97, entrywise. -/
def M97 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[2, 3, 2, 0, 1, 1, 0, 2], [3, 6, 1, 0, 0, 0, 0, 1], [2, 1, 2, 1, 2, 1, 0, 2], [0, 0, 1, 4, 3, 1, 2, 0], [1, 0, 2, 3, 2, 1, 1, 1], [1, 0, 1, 1, 1, 2, 3, 2], [0, 0, 0, 2, 1, 3, 4, 1], [2, 1, 2, 0, 1, 2, 1, 2]]
theorem gold_97 : ∀ i j, goldZ c97.B i j = M97 i j := by decide +kernel
def N97 : Fin 8 → Fin 8 → ℤ := mkMat 8 [[-14, 5, 6, -1, 0, 0, -1, 6], [5, 0, -2, 1, -1, -1, 1, -2], [6, -2, -14, 4, 3, 3, -7, 8], [-1, 1, 4, -6, 8, -3, 5, -7], [0, -1, 3, 8, -10, 1, -3, 3], [0, -1, 3, -3, 1, -10, 8, 3], [-1, 1, -7, 5, -3, 8, -6, 4], [6, -2, 8, -7, 3, 3, 4, -14]]
theorem inv_97 : ∀ i j, ∑ l, M97 i l * N97 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_97 : NoGolden c97.B := noGolden_of_inv c97.B M97 N97 11 gold_97 inv_97 (by decide)

/-- `B² + B − 1` at level 101, entrywise. -/
def M101 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[2, 0, 0, 0, 0, 0, 3, 3, 3], [0, 4, 0, 2, 3, 2, 0, 0, 0], [0, 0, 3, 2, 0, 0, 2, 2, 2], [0, 2, 2, 2, 0, 1, 2, 1, 1], [0, 3, 0, 0, 6, 2, 0, 0, 0], [0, 2, 0, 1, 2, 4, 0, 1, 1], [1, 0, 2, 2, 0, 0, 4, 1, 1], [1, 0, 2, 1, 0, 1, 1, 2, 3], [1, 0, 2, 1, 0, 1, 1, 3, 2]]
theorem gold_101 : ∀ i j, goldZ c101.B i j = M101 i j := by decide +kernel
def N101 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[-686, 648, -2454, -342, -12, -936, 1209, 1407, 1407], [216, -34, -804, 1638, 197, -540, -628, 98, 98], [-818, -804, -1079, 1308, 604, -606, 120, 758, 758], [-114, 1638, 1308, -2190, -914, 285, 626, -199, -199], [-4, 197, 604, -914, 340, 10, 208, -100, -100], [-312, -540, -606, 285, 10, 780, 318, 153, 153], [403, -628, 120, 626, 208, 318, 252, -529, -529], [469, 98, 758, -199, -100, 153, -529, -1530, 1121], [469, 98, 758, -199, -100, 153, -529, 1121, -1530]]
theorem inv_101 : ∀ i j, ∑ l, M101 i l * N101 l j = if i = j then (2651 : ℤ) else 0 := by decide +kernel
theorem noGolden_101 : NoGolden c101.B := noGolden_of_inv c101.B M101 N101 2651 gold_101 inv_101 (by decide)

/-- `B² + B − 1` at level 103, entrywise. -/
def M103 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[3, 3, 1, 2, 2, 0, 0, 0, 0], [3, 6, 0, 1, 1, 0, 0, 0, 0], [1, 0, 2, 2, 0, 2, 1, 1, 2], [2, 1, 2, 3, 1, 1, 0, 0, 1], [4, 2, 0, 2, 3, 0, 0, 0, 0], [0, 0, 2, 1, 0, 2, 3, 1, 2], [0, 0, 1, 0, 0, 3, 4, 2, 1], [0, 0, 1, 0, 0, 1, 2, 4, 3], [0, 0, 2, 1, 0, 2, 1, 3, 2]]
theorem gold_103 : ∀ i j, goldZ c103.B i j = M103 i j := by decide +kernel
def N103 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[52, -14, 52, -36, -18, -25, 8, 8, -25], [-14, 8, -14, 8, 4, 8, -3, -3, 8], [52, -14, 30, -36, -18, -3, -3, -3, -3], [-36, 8, -36, 52, 4, -3, 8, 8, -3], [-36, 8, -36, 8, 26, 30, -14, -14, 30], [-25, 8, -3, -3, 15, 8, -3, -14, 19], [8, -3, -3, 8, -7, -3, 8, 8, -14], [8, -3, -3, 8, -7, -14, 8, 8, -3], [-25, 8, -3, -3, 15, 19, -14, -3, 8]]
theorem inv_103 : ∀ i j, ∑ l, M103 i l * N103 l j = if i = j then (22 : ℤ) else 0 := by decide +kernel
theorem noGolden_103 : NoGolden c103.B := noGolden_of_inv c103.B M103 N103 22 gold_103 inv_103 (by decide)

/-- `B² + B − 1` at level 107, entrywise. -/
def M107 : Fin 10 → Fin 10 → ℤ := mkMat 10 [[2, 0, 3, 3, 3, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 4, 0, 2, 2, 0], [1, 0, 2, 1, 1, 0, 2, 1, 1, 2], [1, 0, 1, 4, 1, 0, 1, 1, 1, 1], [1, 0, 1, 1, 2, 2, 1, 1, 1, 1], [0, 2, 0, 0, 2, 3, 1, 1, 1, 1], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2], [0, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 1, 1, 1, 1, 1, 1, 2, 2, 1], [0, 0, 2, 1, 1, 1, 2, 1, 1, 2]]
theorem gold_107 : ∀ i j, goldZ c107.B i j = M107 i j := by decide +kernel
def V107 : Fin 2 → Fin 10 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, -1, 1, 0], ![0, 0, 0, 0, 0, 0, -1, 0, 0, 1]]
def P107 : Fin 2 → Fin 10 := ![8, 9]
def Lm107 : Fin 10 → Fin 10 → ℤ := mkMat 10 [[-19, 87, 339, 9, 141, -57, -312, -147, 0, 0], [58, 43, 152, 20, -288, 174, -92, -26, 0, 0], [113, 76, -46, -101, -79, -112, 194, -4, 0, 0], [3, 10, -101, 141, -46, 9, 73, -48, 0, 0], [47, -144, -79, -46, 31, 141, -59, 150, 0, 0], [-19, 87, -112, 9, 141, -57, 139, -147, 0, 0], [-104, -46, 194, 73, -59, 139, 25, -140, 0, 0], [-49, -13, -4, -48, 150, -147, -140, 333, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Lp107 : Fin 10 → Fin 2 → ℤ := mkRect 10 2 [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, -451], [-451, 0], [451, 0], [0, 451]]
theorem ker_107 : ∀ t i, ∑ j, M107 i j * V107 t j = 0 := by decide +kernel
theorem pattern_107 : ∀ s t, (V107 s (P107 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_107 : ∀ i j, ∑ l, Lm107 i l * M107 l j + ∑ t, Lp107 i t * (if j = P107 t then 1 else 0) = if i = j then (451 : ℤ) else 0 := by decide +kernel
theorem goldenSector_107 : GoldenSectorSpan c107.B V107 := goldenSectorSpan_of_cert c107.B M107 V107 P107 Lm107 Lp107 451 gold_107 ker_107 pattern_107 left_107 (by decide)

/-- `B² + B − 1` at level 109, entrywise. -/
def M109 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[2, 1, 0, 1, 1, 2, 2, 1, 1], [1, 2, 2, 1, 1, 1, 1, 1, 1], [0, 2, 3, 1, 2, 0, 0, 2, 1], [1, 1, 1, 2, 1, 2, 1, 1, 1], [1, 1, 2, 1, 2, 0, 1, 2, 1], [2, 1, 0, 2, 0, 2, 2, 1, 1], [2, 1, 0, 1, 1, 2, 2, 0, 2], [1, 1, 2, 1, 2, 1, 0, 2, 1], [1, 1, 1, 1, 1, 1, 2, 1, 2]]
theorem gold_109 : ∀ i j, goldZ c109.B i j = M109 i j := by decide +kernel
def N109 : Fin 9 → Fin 9 → ℤ := mkMat 9 [[-6, 5, -6, -6, 5, 5, 5, 5, -6], [5, -6, 16, -6, -6, 5, 5, -6, -6], [-6, 16, -17, 5, 5, -6, -6, 5, 5], [-6, -6, 5, 5, 5, 5, 5, -6, -6], [5, -6, 5, 5, 5, -6, 5, -6, -6], [5, 5, -6, 5, -6, -6, -6, 5, 5], [5, 5, -6, 5, 5, -6, -6, -6, 5], [5, -6, 5, -6, -6, 5, -6, 5, 5], [-6, -6, 5, -6, -6, 5, 5, 5, 5]]
theorem inv_109 : ∀ i j, ∑ l, M109 i l * N109 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_109 : NoGolden c109.B := noGolden_of_inv c109.B M109 N109 11 gold_109 inv_109 (by decide)

/-- `B² + B − 1` at level 113, entrywise. -/
def M113 : Fin 10 → Fin 10 → ℤ := mkMat 10 [[2, 0, 0, 3, 0, 3, 0, 0, 3, 0], [0, 2, 1, 2, 1, 1, 1, 1, 1, 1], [0, 1, 2, 0, 2, 1, 1, 1, 1, 2], [1, 2, 0, 4, 0, 1, 1, 1, 1, 0], [0, 1, 2, 0, 2, 1, 2, 1, 0, 2], [1, 1, 1, 1, 1, 2, 1, 1, 2, 0], [0, 1, 1, 1, 2, 1, 2, 1, 1, 1], [0, 1, 1, 1, 1, 1, 1, 2, 1, 2], [1, 1, 1, 1, 0, 2, 1, 1, 2, 1], [0, 1, 2, 0, 2, 0, 1, 2, 1, 2]]
theorem gold_113 : ∀ i j, goldZ c113.B i j = M113 i j := by decide +kernel
def N113 : Fin 10 → Fin 10 → ℤ := mkMat 10 [[-20, -60, 72, 39, -27, 6, 6, 6, 6, -27], [-20, -38, 61, 28, -27, 6, 6, 6, 6, -27], [24, 61, -82, -38, 39, -5, -16, -16, -5, 39], [13, 28, -38, -16, 17, -5, -5, -5, -5, 17], [-9, -27, 39, 17, -16, 6, 6, 6, -5, -16], [2, 6, -5, -5, 6, 6, -5, 6, -5, -5], [2, 6, -16, -5, 6, -5, 6, -5, 6, 6], [2, 6, -16, -5, 6, 6, -5, 6, -5, 6], [2, 6, -5, -5, -5, -5, 6, -5, 6, 6], [-9, -27, 39, 17, -16, -5, 6, 6, 6, -16]]
theorem inv_113 : ∀ i j, ∑ l, M113 i l * N113 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_113 : NoGolden c113.B := noGolden_of_inv c113.B M113 N113 11 gold_113 inv_113 (by decide)

/-- `B² + B − 1` at level 127, entrywise. -/
def M127 : Fin 11 → Fin 11 → ℤ := mkMat 11 [[2, 0, 1, 0, 2, 2, 0, 1, 1, 0, 2], [0, 3, 4, 2, 2, 0, 0, 0, 0, 0, 0], [1, 2, 3, 1, 2, 0, 0, 1, 1, 0, 0], [0, 1, 1, 2, 1, 1, 1, 1, 1, 1, 1], [2, 1, 2, 1, 3, 1, 0, 0, 0, 0, 1], [2, 0, 0, 1, 1, 2, 1, 1, 1, 0, 2], [0, 0, 0, 1, 0, 1, 4, 2, 1, 2, 0], [1, 0, 1, 1, 0, 1, 2, 2, 1, 1, 1], [1, 0, 1, 1, 0, 1, 1, 1, 2, 2, 1], [0, 0, 0, 1, 0, 0, 2, 1, 2, 4, 1], [2, 0, 0, 1, 1, 2, 0, 1, 1, 1, 2]]
theorem gold_127 : ∀ i j, goldZ c127.B i j = M127 i j := by decide +kernel
def N127 : Fin 11 → Fin 11 → ℤ := mkMat 11 [[-236, -8, 105, -269, 83, 149, 6, 28, 28, 6, 149], [-16, 267, 160, -324, -346, 270, 138, -258, -258, 138, 270], [105, 80, -148, -16, 72, -137, -60, 171, 171, -60, -137], [-269, -162, -16, 303, 215, -27, -104, 116, 116, -104, -27], [83, -173, 72, 215, 160, -104, 17, -71, -71, 17, -104], [149, 135, -137, -27, -104, -203, 237, -247, 204, -214, 248], [6, 69, -60, -104, 17, 237, 61, -16, -16, 61, -214], [28, -129, 171, 116, -71, -247, -16, 226, -225, -16, 204], [28, -129, 171, 116, -71, 204, -16, -225, 226, -16, -247], [6, 69, -60, -104, 17, -214, 61, -16, -16, 61, 237], [149, 135, -137, -27, -104, 248, -214, 204, -247, 237, -203]]
theorem inv_127 : ∀ i j, ∑ l, M127 i l * N127 l j = if i = j then (451 : ℤ) else 0 := by decide +kernel
theorem noGolden_127 : NoGolden c127.B := noGolden_of_inv c127.B M127 N127 451 gold_127 inv_127 (by decide)

/-- `B² + B − 1` at level 131, entrywise. -/
def M131 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[2, 0, 0, 3, 0, 0, 0, 0, 3, 3, 0, 0], [0, 4, 0, 2, 1, 1, 1, 0, 2, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0, 4, 0, 0, 2, 2], [1, 2, 0, 4, 0, 0, 0, 0, 1, 1, 1, 1], [0, 1, 0, 0, 6, 3, 1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 3, 2, 1, 0, 2, 0, 1, 1], [0, 1, 0, 0, 1, 1, 2, 2, 0, 2, 1, 1], [0, 0, 2, 0, 0, 0, 2, 3, 0, 2, 1, 1], [1, 2, 0, 1, 0, 2, 0, 0, 4, 1, 0, 0], [1, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1, 1], [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 2, 3], [0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 3, 2]]
theorem gold_131 : ∀ i j, goldZ c131.B i j = M131 i j := by decide +kernel
def N131 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[1180, 1704, 576, -2103, 480, -1434, -282, -1554, -687, 771, 690, 690], [568, 832, 276, -936, 137, -567, 47, -702, -366, 166, 288, 288], [384, 552, 139, -652, 152, -420, -204, -272, -216, 100, 234, 234], [-701, -936, -326, 1208, -158, 634, -18, 844, 435, -241, -355, -355], [160, 137, 76, -158, 22, 11, 39, -134, -152, -10, 20, 20], [-478, -567, -210, 634, 11, 176, -27, 460, 420, -98, -145, -145], [-94, 47, -102, -18, 39, -27, -200, 126, 18, 188, 27, 27], [-518, -702, -136, 844, -134, 460, 126, 509, 334, -142, -305, -305], [-229, -366, -108, 435, -152, 420, 18, 334, 154, -131, -172, -172], [257, 166, 50, -241, -10, -98, 188, -142, -131, -142, 67, 67], [230, 288, 117, -355, 20, -145, 27, -305, -172, 67, -41, 300], [230, 288, 117, -355, 20, -145, 27, -305, -172, 67, 300, -41]]
theorem inv_131 : ∀ i j, ∑ l, M131 i l * N131 l j = if i = j then (341 : ℤ) else 0 := by decide +kernel
theorem noGolden_131 : NoGolden c131.B := noGolden_of_inv c131.B M131 N131 341 gold_131 inv_131 (by decide)

/-- `B² + B − 1` at level 137, entrywise. -/
def M137 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[2, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 3], [1, 4, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1], [0, 0, 2, 1, 1, 2, 1, 0, 0, 1, 2, 1], [0, 0, 1, 2, 0, 1, 2, 1, 1, 2, 1, 0], [1, 1, 1, 0, 2, 1, 1, 1, 1, 0, 1, 1], [0, 1, 2, 1, 1, 2, 0, 1, 0, 0, 2, 1], [0, 0, 1, 2, 1, 0, 2, 1, 2, 2, 0, 0], [0, 1, 0, 1, 1, 1, 1, 2, 1, 2, 0, 1], [0, 1, 0, 1, 1, 0, 2, 1, 2, 1, 1, 1], [0, 0, 1, 2, 0, 0, 2, 2, 1, 2, 0, 1], [0, 1, 2, 1, 1, 2, 0, 0, 1, 0, 2, 1], [1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 1, 2]]
theorem gold_137 : ∀ i j, goldZ c137.B i j = M137 i j := by decide +kernel
def N137 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[160, -147, -510, 810, 249, 18, -180, -213, -213, -180, 18, 249], [-49, 326, 282, -290, -114, -81, 139, -48, -48, 139, -81, -114], [-170, 282, 458, -609, 29, -103, 359, -235, -235, 359, -103, 29], [270, -290, -609, 612, -125, 282, -136, 18, 18, -136, 282, -125], [83, -114, 29, -125, -26, 370, 326, 95, 95, -345, -301, -26], [6, -81, -103, 282, 370, -620, -510, 403, -268, 161, 722, -301], [-60, 139, 359, -136, 326, -510, -268, -4, -4, 403, 161, -345], [-71, -48, -235, 18, 95, 403, -4, 40, 40, -4, -268, 95], [-71, -48, -235, 18, 95, -268, -4, 40, 40, -4, 403, 95], [-60, 139, 359, -136, -345, 161, 403, -4, -4, -268, -510, 326], [6, -81, -103, 282, -301, 722, 161, -268, 403, -510, -620, 370], [83, -114, 29, -125, -26, -301, -345, 95, 95, 326, 370, -26]]
theorem inv_137 : ∀ i j, ∑ l, M137 i l * N137 l j = if i = j then (671 : ℤ) else 0 := by decide +kernel
theorem noGolden_137 : NoGolden c137.B := noGolden_of_inv c137.B M137 N137 671 gold_137 inv_137 (by decide)

/-- `B² + B − 1` at level 139, entrywise. -/
def M139 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[2, 1, 0, 0, 1, 1, 0, 2, 1, 1, 2, 0], [1, 2, 2, 0, 1, 1, 1, 0, 1, 1, 0, 1], [0, 2, 3, 2, 0, 0, 1, 0, 1, 1, 0, 1], [0, 0, 4, 3, 0, 0, 2, 0, 0, 0, 0, 2], [1, 1, 0, 0, 2, 3, 1, 1, 0, 0, 1, 1], [1, 1, 0, 0, 3, 6, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 0, 2, 0, 1, 1, 1, 2], [2, 0, 0, 0, 1, 0, 0, 2, 2, 1, 2, 1], [1, 1, 1, 0, 0, 0, 1, 2, 2, 1, 1, 1], [1, 1, 1, 0, 0, 0, 1, 1, 1, 2, 2, 1], [2, 0, 0, 0, 1, 0, 1, 2, 1, 2, 2, 0], [0, 1, 1, 1, 1, 0, 2, 1, 1, 1, 0, 2]]
theorem gold_139 : ∀ i j, goldZ c139.B i j = M139 i j := by decide +kernel
def N139 : Fin 12 → Fin 12 → ℤ := mkMat 12 [[1842, 357, -1260, 492, -1535, 401, 522, -688, 27, 27, -688, 522], [357, 60, -138, 30, -193, 27, 93, -149, -6, -6, -149, 93], [-1260, -138, 819, -278, 1050, -292, -402, 489, -28, -28, 489, -402], [984, 60, -556, 239, -820, 236, 302, -358, -6, -6, -358, 302], [-1535, -193, 1050, -410, 1314, -369, -435, 643, -127, -127, 643, -435], [401, 27, -292, 118, -369, 148, 115, -182, 60, 60, -182, 115], [522, 93, -402, 151, -435, 115, 280, -325, 137, -72, -116, 71], [-688, -149, 489, -179, 643, -182, -325, 269, -6, -6, 269, -116], [27, -6, -28, -3, -127, 60, 137, -6, 126, -83, -6, -72], [27, -6, -28, -3, -127, 60, -72, -6, -83, 126, -6, 137], [-688, -149, 489, -179, 643, -182, -116, 269, -6, -6, 269, -325], [522, 93, -402, 151, -435, 115, 71, -116, -72, 137, -325, 280]]
theorem inv_139 : ∀ i j, ∑ l, M139 i l * N139 l j = if i = j then (209 : ℤ) else 0 := by decide +kernel
theorem noGolden_139 : NoGolden c139.B := noGolden_of_inv c139.B M139 N139 209 gold_139 inv_139 (by decide)

/-- `B² + B − 1` at level 149, entrywise. -/
def M149 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[2, 0, 0, 3, 0, 0, 0, 0, 0, 3, 3, 0, 0], [0, 2, 0, 2, 2, 1, 0, 1, 0, 1, 1, 0, 1], [0, 0, 2, 0, 1, 2, 0, 1, 2, 0, 0, 2, 1], [1, 2, 0, 4, 0, 0, 0, 1, 0, 1, 1, 0, 1], [0, 2, 1, 0, 4, 2, 0, 0, 1, 0, 0, 1, 0], [0, 1, 2, 0, 2, 4, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 3, 2, 1, 1, 1, 1, 2], [0, 1, 1, 1, 0, 0, 2, 2, 1, 1, 0, 1, 1], [0, 0, 2, 0, 1, 0, 1, 1, 2, 0, 1, 2, 1], [1, 1, 0, 1, 0, 1, 1, 1, 0, 2, 2, 1, 0], [1, 1, 0, 1, 0, 1, 1, 0, 1, 2, 2, 0, 1], [0, 0, 2, 0, 1, 0, 1, 1, 2, 1, 0, 2, 1], [0, 1, 1, 1, 0, 0, 2, 1, 1, 0, 1, 1, 2]]
theorem gold_149 : ∀ i j, goldZ c149.B i j = M149 i j := by decide +kernel
def N149 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[-3430, -2700, -3360, 5847, -390, 2184, 3636, -4581, 2976, 732, 732, 2976, -4581], [-900, -456, -808, 1216, -126, 435, 578, -918, 677, 292, 292, 677, -918], [-1120, -808, -1226, 1854, -247, 842, 1040, -1413, 1073, 193, 193, 1073, -1413], [1949, 1216, 1854, -2942, 336, -1160, -1842, 2448, -1655, -478, -478, -1655, 2448], [-130, -126, -247, 336, 72, 138, 314, -313, 193, -38, -38, 193, -313], [728, 435, 842, -1160, 138, -412, -676, 941, -720, -148, -148, -720, 941], [1212, 578, 1040, -1842, 314, -676, -1061, 1579, -1050, -291, -291, -1050, 1579], [-1527, -918, -1413, 2448, -313, 941, 1579, -1765, 1535, 303, 303, 1084, -2216], [992, 677, 1073, -1655, 193, -720, -1050, 1535, -654, -390, 61, -1105, 1084], [244, 292, 193, -478, -38, -148, -291, 303, -390, -5, -5, 61, 303], [244, 292, 193, -478, -38, -148, -291, 303, 61, -5, -5, -390, 303], [992, 677, 1073, -1655, 193, -720, -1050, 1084, -1105, 61, -390, -654, 1535], [-1527, -918, -1413, 2448, -313, 941, 1579, -2216, 1084, 303, 303, 1535, -1765]]
theorem inv_149 : ∀ i j, ∑ l, M149 i l * N149 l j = if i = j then (451 : ℤ) else 0 := by decide +kernel
theorem noGolden_149 : NoGolden c149.B := noGolden_of_inv c149.B M149 N149 451 gold_149 inv_149 (by decide)

/-- `B² + B − 1` at level 151, entrywise. -/
def M151 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[2, 0, 1, 0, 1, 1, 0, 0, 1, 2, 2, 1, 0], [0, 3, 2, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0], [1, 1, 2, 1, 1, 2, 1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 2, 0, 2, 2, 1, 1, 0, 0, 1, 1], [1, 2, 1, 0, 3, 1, 1, 1, 0, 0, 0, 0, 1], [1, 0, 2, 2, 1, 3, 0, 1, 0, 0, 0, 0, 1], [0, 1, 1, 2, 1, 0, 2, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 2], [1, 0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 1, 1], [2, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1], [2, 0, 1, 0, 0, 0, 0, 1, 1, 2, 2, 2, 0], [1, 0, 0, 1, 0, 0, 1, 1, 1, 1, 2, 2, 1], [0, 0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 1, 2]]
theorem gold_151 : ∀ i j, goldZ c151.B i j = M151 i j := by decide +kernel
def N151 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[273, -320, 108, -57, 218, -211, 416, 20, -222, -2, -2, -222, 20], [-640, 483, -244, 152, -90, 438, -816, -200, 548, 20, 20, 548, -200], [108, -122, 130, -57, -24, -134, 284, 86, -244, 75, 75, -244, 86], [-57, 76, -57, -57, -57, 152, -57, -57, 152, -57, -57, 152, -57], [218, -45, -24, -57, -2, -46, 163, 42, -90, -46, -46, -90, 42], [-211, 219, -134, 152, -46, 196, -431, -79, 229, -13, -13, 229, -79], [416, -408, 284, -57, 163, -431, 614, 130, -398, -13, -13, -398, 130], [20, -100, 86, -57, 42, -79, 130, 163, 9, -79, 130, -200, -46], [-222, 274, -244, 152, -90, 229, -398, 9, 339, 20, 20, 130, -200], [-2, 10, 75, -57, -46, -13, -13, -79, 20, -13, -13, 20, 130], [-2, 10, 75, -57, -46, -13, -13, 130, 20, -13, -13, 20, -79], [-222, 274, -244, 152, -90, 229, -398, -200, 130, 20, 20, 339, 9], [20, -100, 86, -57, 42, -79, 130, -46, -200, 130, -79, 9, 163]]
theorem inv_151 : ∀ i j, ∑ l, M151 i l * N151 l j = if i = j then (209 : ℤ) else 0 := by decide +kernel
theorem noGolden_151 : NoGolden c151.B := noGolden_of_inv c151.B M151 N151 209 gold_151 inv_151 (by decide)

/-- `B² + B − 1` at level 157, entrywise. -/
def M157 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [3, 2, 0, 0, 2, 1, 0, 0, 0, 0, 1, 2, 0], [0, 0, 3, 1, 0, 0, 1, 2, 2, 1, 0, 0, 1], [0, 0, 1, 2, 1, 1, 1, 1, 1, 0, 2, 0, 1], [1, 2, 0, 1, 2, 1, 0, 0, 0, 0, 2, 2, 0], [0, 1, 0, 1, 1, 2, 0, 0, 1, 0, 1, 2, 2], [0, 0, 1, 1, 0, 0, 4, 2, 1, 2, 0, 0, 0], [0, 0, 2, 1, 0, 0, 2, 2, 1, 1, 1, 0, 1], [0, 0, 2, 1, 0, 1, 1, 1, 2, 2, 0, 0, 1], [0, 0, 1, 0, 0, 0, 2, 1, 2, 4, 0, 0, 1], [0, 1, 0, 2, 2, 1, 0, 1, 0, 0, 2, 1, 1], [1, 2, 0, 0, 2, 2, 0, 0, 0, 0, 1, 2, 1], [0, 0, 1, 1, 0, 2, 0, 1, 1, 1, 1, 1, 2]]
theorem gold_157 : ∀ i j, goldZ c157.B i j = M157 i j := by decide +kernel
def N157 : Fin 13 → Fin 13 → ℤ := mkMat 13 [[20, 515, -310, -35, -310, 75, -90, 295, 295, -90, 75, -310, -35], [515, -1630, 900, 405, 900, -420, 295, -1025, -1025, 295, -420, 900, 405], [-310, 900, -1465, -1025, -420, 405, -695, 2220, 2220, -695, 405, -420, -1025], [-35, 405, -1025, -827, -189, 548, -156, 999, 1626, -574, 757, -816, -618], [-310, 900, -420, -189, -838, 196, -277, 548, 757, -68, 614, -2, -816], [75, -420, 405, 548, 196, -607, 394, -1036, -409, -24, -398, 614, 757], [-90, 295, -695, -156, -277, 394, -13, 867, 658, -222, -24, -68, -574], [295, -1025, 2220, 999, 548, -1036, 867, -2598, -2807, 658, -409, 757, 1626], [295, -1025, 2220, 1626, 757, -409, 658, -2807, -2598, 867, -1036, 548, 999], [-90, 295, -695, -574, -68, -24, -222, 658, 867, -13, 394, -277, -156], [75, -420, 405, 757, 614, -398, -24, -409, -1036, 394, -607, 196, 548], [-310, 900, -420, -816, -2, 614, -68, 757, 548, -277, 196, -838, -189], [-35, 405, -1025, -618, -816, 757, -574, 1626, 999, -156, 548, -189, -827]]
theorem inv_157 : ∀ i j, ∑ l, M157 i l * N157 l j = if i = j then (1045 : ℤ) else 0 := by decide +kernel
theorem noGolden_157 : NoGolden c157.B := noGolden_of_inv c157.B M157 N157 1045 gold_157 inv_157 (by decide)

/-- `B² + B − 1` at level 163, entrywise. -/
def M163 : Fin 14 → Fin 14 → ℤ := mkMat 14 [[3, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [2, 3, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0], [0, 0, 2, 1, 0, 1, 1, 1, 2, 0, 1, 1, 0, 1], [1, 1, 1, 2, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0], [0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 2, 2, 1, 1], [0, 1, 1, 0, 1, 2, 0, 0, 1, 1, 0, 2, 1, 1], [0, 1, 1, 1, 0, 0, 2, 1, 2, 1, 1, 0, 1, 0], [0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 1, 0, 0, 2], [0, 0, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 1, 1], [0, 1, 0, 1, 0, 1, 1, 2, 1, 2, 0, 0, 1, 1], [0, 1, 1, 1, 2, 0, 1, 1, 0, 0, 2, 1, 0, 1], [0, 0, 1, 1, 2, 2, 0, 0, 0, 0, 1, 4, 0, 0], [1, 1, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 2, 1], [0, 0, 1, 0, 1, 1, 0, 2, 1, 1, 1, 0, 1, 2]]
theorem gold_163 : ∀ i j, goldZ c163.B i j = M163 i j := by decide +kernel
def N163 : Fin 14 → Fin 14 → ℤ := mkMat 14 [[359, 168, -52, -272, 344, -580, -118, 454, 454, -118, -580, 344, -272, -52], [84, 3, -63, -129, -118, 300, 91, -85, -85, 91, 300, -118, -129, -63], [-26, -63, 3061, 2709, 3347, 1521, -2780, -822, 916, 2434, -1086, -3605, -2505, -3022], [-136, -129, 2709, 2071, 2467, 1004, -2175, -690, 179, 2170, -734, -2747, -1405, -2505], [172, -118, 3347, 2467, 4062, 1235, -3000, -712, 1026, 3083, -1372, -3759, -2747, -3605], [-290, 300, 1521, 1004, 1235, 454, -1328, -679, 190, 1279, -415, -1372, -734, -1086], [-59, 91, -2780, -2175, -3000, -1328, 2181, 608, -261, -2164, 1279, 3083, 2170, 2434], [227, -85, -822, -690, -712, -679, 608, 91, 91, -261, 190, 1026, 179, 916], [227, -85, 916, 179, 1026, 190, -261, 91, 91, 608, -679, -712, -690, -822], [-59, 91, 2434, 2170, 3083, 1279, -2164, -261, 608, 2181, -1328, -3000, -2175, -2780], [-290, 300, -1086, -734, -1372, -415, 1279, 190, -679, -1328, 454, 1235, 1004, 1521], [172, -118, -3605, -2747, -3759, -1372, 3083, 1026, -712, -3000, 1235, 4062, 2467, 3347], [-136, -129, -2505, -1405, -2747, -734, 2170, 179, -690, -2175, 1004, 2467, 2071, 2709], [-26, -63, -3022, -2505, -3605, -1086, 2434, 916, -822, -2780, 1521, 3347, 2709, 3061]]
theorem inv_163 : ∀ i j, ∑ l, M163 i l * N163 l j = if i = j then (869 : ℤ) else 0 := by decide +kernel
theorem noGolden_163 : NoGolden c163.B := noGolden_of_inv c163.B M163 N163 869 gold_163 inv_163 (by decide)

/-- `B² + B − 1` at level 167, entrywise. -/
def M167 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[2, 0, 0, 0, 0, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0], [0, 2, 1, 1, 0, 1, 0, 1, 0, 1, 2, 1, 0, 0, 1], [0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1], [0, 1, 0, 2, 0, 0, 0, 1, 2, 0, 1, 1, 1, 1, 1], [0, 0, 0, 0, 3, 2, 4, 0, 2, 0, 0, 0, 0, 0, 0], [1, 1, 0, 0, 1, 4, 1, 1, 1, 1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 2, 1, 3, 1, 1, 0, 0, 1, 0, 0, 1], [1, 1, 0, 1, 0, 1, 1, 2, 0, 3, 1, 0, 0, 0, 0], [0, 0, 0, 2, 1, 1, 1, 0, 2, 0, 0, 1, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 3, 0, 6, 0, 0, 0, 0, 0], [0, 2, 2, 1, 0, 0, 0, 1, 0, 0, 3, 0, 1, 1, 0], [0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 1, 2], [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 1, 1, 2, 2, 1], [0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 1, 1, 2, 2, 1], [0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 2, 1, 1, 2]]
theorem gold_167 : ∀ i j, goldZ c167.B i j = M167 i j := by decide +kernel
def V167 : Fin 2 → Fin 15 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1]]
def P167 : Fin 2 → Fin 15 := ![13, 14]
def Lm167 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[-31, -39, -21, 12, -27, 39, 45, 66, -48, -33, 3, 9, 33, 0, 0], [-13, -57, 3, -8, -15, 27, 3, -4, 12, 7, 61, 55, -63, 0, 0], [-7, 3, -66, -22, 0, 12, 11, -9, -34, 2, 29, 19, 70, 0, 0], [4, -8, -22, -44, -22, -10, 0, 2, 76, 2, 40, 8, -18, 0, 0], [-18, -30, 0, -44, -44, 12, 66, -42, 76, 24, 62, -14, -40, 0, 0], [13, 27, 12, -10, 6, 6, -21, -11, 18, 0, -19, -13, 0, 0, 0], [15, 3, 11, 0, 33, -21, -33, 24, -12, -9, -15, 19, -7, 0, 0], [22, -4, -9, 2, -21, -11, 24, -57, 26, 31, 32, -12, -15, 0, 0], [-16, 12, -34, 76, 38, 18, -12, 26, -108, -18, -44, -4, 74, 0, 0], [-11, 7, 2, 2, 12, 0, -9, 31, -18, -2, -23, -1, 18, 0, 0], [1, 61, 29, 40, 31, -19, -15, 32, -44, -23, -65, -51, 31, 0, 0], [3, 55, 19, 8, -7, -13, 19, -12, -4, -1, -51, -9, 9, 0, 0], [11, -63, 70, -18, -20, 0, -7, -15, 74, 18, 31, 9, -74, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Lp167 : Fin 15 → Fin 2 → ℤ := mkRect 15 2 [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, -88], [-88, 0], [88, 0], [0, 88]]
theorem ker_167 : ∀ t i, ∑ j, M167 i j * V167 t j = 0 := by decide +kernel
theorem pattern_167 : ∀ s t, (V167 s (P167 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_167 : ∀ i j, ∑ l, Lm167 i l * M167 l j + ∑ t, Lp167 i t * (if j = P167 t then 1 else 0) = if i = j then (88 : ℤ) else 0 := by decide +kernel
theorem goldenSector_167 : GoldenSectorSpan c167.B V167 := goldenSectorSpan_of_cert c167.B M167 V167 P167 Lm167 Lp167 88 gold_167 ker_167 pattern_167 left_167 (by decide)

/-- `B² + B − 1` at level 173, entrywise. -/
def M173 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[2, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0], [0, 2, 0, 0, 3, 0, 2, 0, 0, 1, 1, 1, 1, 0, 0], [1, 0, 4, 0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 0, 0, 3, 0, 0, 0, 1, 0, 2, 1, 1, 2, 0, 1], [0, 3, 0, 0, 6, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0], [0, 0, 2, 0, 0, 2, 1, 1, 1, 0, 1, 1, 0, 1, 1], [0, 2, 0, 0, 0, 1, 2, 0, 1, 1, 1, 1, 1, 1, 0], [0, 0, 1, 1, 0, 1, 0, 2, 1, 1, 0, 1, 1, 1, 1], [1, 0, 1, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 2, 1], [0, 1, 0, 2, 0, 0, 1, 1, 1, 2, 1, 0, 1, 0, 1], [0, 1, 0, 1, 1, 1, 1, 0, 0, 1, 2, 2, 0, 0, 1], [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 2, 2, 1, 0, 0], [0, 1, 0, 2, 0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 1], [1, 0, 1, 0, 0, 1, 1, 1, 2, 0, 0, 0, 1, 2, 1], [0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 2]]
theorem gold_173 : ∀ i j, goldZ c173.B i j = M173 i j := by decide +kernel
def N173 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[-40, 12, 177, -54, -54, -384, -54, -21, 111, -21, 144, 144, -21, 111, -21], [4, -76, 78, -164, 23, -164, 78, 45, -43, 78, 45, 45, 78, -43, 45], [59, 78, 34, -32, -32, 56, -32, 23, -76, 23, -21, -21, 23, -76, 23], [-18, -164, -32, 155, 100, 232, -10, -175, 34, 78, -54, -54, 78, 34, -175], [-18, 23, -32, 100, 56, 100, -32, -43, 34, -32, -43, -43, -32, 34, -43], [-128, -164, 56, 232, 100, 100, 155, -120, 100, -87, -54, -54, -87, 100, -120], [-18, 78, -32, -10, -32, 155, -76, -98, 34, 67, -21, -21, 67, 34, -98], [-7, 45, 23, -175, -43, -120, -98, 89, 155, 56, -98, 221, 56, -164, 89], [37, -43, -76, 34, 34, 100, 34, 155, -318, 155, 122, -197, -164, 320, -164], [-7, 78, 23, 78, -32, -87, 67, 56, 155, -76, -21, -21, -76, -164, 56], [48, 45, -21, -54, -43, -54, -21, -98, 122, -21, -98, 221, -21, -197, 221], [48, 45, -21, -54, -43, -54, -21, 221, -197, -21, 221, -98, -21, 122, -98], [-7, 78, 23, 78, -32, -87, 67, 56, -164, -76, -21, -21, -76, 155, 56], [37, -43, -76, 34, 34, 100, 34, -164, 320, -164, -197, 122, 155, -318, 155], [-7, 45, 23, -175, -43, -120, -98, 89, -164, 56, 221, -98, 56, 155, 89]]
theorem inv_173 : ∀ i j, ∑ l, M173 i l * N173 l j = if i = j then (319 : ℤ) else 0 := by decide +kernel
theorem noGolden_173 : NoGolden c173.B := noGolden_of_inv c173.B M173 N173 319 gold_173 inv_173 (by decide)

/-- `B² + B − 1` at level 179, entrywise. -/
def M179 : Fin 16 → Fin 16 → ℤ := mkMat 16 [[2, 0, 0, 3, 3, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1], [0, 0, 4, 0, 2, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0, 0], [1, 0, 0, 2, 1, 0, 0, 1, 2, 0, 1, 0, 1, 1, 0, 1], [1, 0, 2, 1, 4, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 4, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0], [0, 0, 1, 0, 2, 0, 2, 0, 1, 1, 1, 1, 0, 0, 1, 1], [1, 0, 2, 1, 1, 0, 0, 4, 0, 0, 1, 0, 0, 0, 0, 1], [0, 0, 1, 2, 0, 0, 1, 0, 2, 1, 1, 0, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0, 1, 0, 1, 2, 0, 2, 1, 1, 2, 0], [0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 2, 0, 1, 0, 1, 2], [0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 1, 1, 2, 1], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 1, 2, 1, 1, 0], [0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0, 1, 1, 2, 1, 1], [0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 1, 1, 2, 0], [0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1, 0, 2]]
theorem gold_179 : ∀ i j, goldZ c179.B i j = M179 i j := by decide +kernel
def N179 : Fin 16 → Fin 16 → ℤ := mkMat 16 [[-3250, 7740, -6450, 9225, 645, 570, 2130, 6585, 7410, 1800, -6780, 2625, -8595, -8595, 2625, -6780], [2580, 1789, 4814, 1866, -1676, 834, -3590, -5350, -1104, -510, 1921, 1745, -3040, -3040, 1745, 1921], [-2150, 4814, 634, 436, 2724, -2686, -3645, 1140, 2911, 425, -1269, 205, -785, -785, 205, -1269], [3075, 1866, 436, -4976, 1151, -2224, -3700, -2325, 2944, 1360, 1514, -1335, 1470, 1470, -1335, 1514], [215, -1676, 2724, 1151, 524, -926, 1360, -2105, -4074, -5020, 326, 975, 3065, 3065, 975, 326], [380, 1668, -5372, -4448, -1852, 1373, 7960, 5540, 3912, 2240, -3128, -3370, 1250, 1250, -3370, -3128], [710, -3590, -3645, -3700, 1360, 3980, 1250, 920, 1965, 6805, 1910, -2105, -2380, -2380, -2105, 1910], [2195, -5350, 1140, -2325, -2105, 2770, 920, 40, -3810, 2460, 2680, -1390, 1195, 1195, -1390, 2680], [2470, -1104, 2911, 2944, -4074, 1956, 1965, -3810, -2446, 4605, 1569, -1995, -1830, -1830, -1995, 1569], [600, -510, 425, 1360, -5020, 1120, 6805, 2460, 4605, -7990, -4415, 4110, -1170, -1170, 4110, -4415], [-2260, 1921, -1269, 1514, 326, -1564, 1910, 2680, 1569, -4415, -1621, -3535, 425, 425, 6420, -1621], [875, 1745, 205, -1335, 975, -1685, -2105, -1390, -1995, 4110, -3535, 3505, 5760, -4195, -6450, 6420], [-2865, -3040, -785, 1470, 3065, 625, -2380, 1195, -1830, -1170, 425, 5760, 7080, -2875, -4195, 425], [-2865, -3040, -785, 1470, 3065, 625, -2380, 1195, -1830, -1170, 425, -4195, -2875, 7080, 5760, 425], [875, 1745, 205, -1335, 975, -1685, -2105, -1390, -1995, 4110, 6420, -6450, -4195, 5760, 3505, -3535], [-2260, 1921, -1269, 1514, 326, -1564, 1910, 2680, 1569, -4415, -1621, 6420, 425, 425, -3535, -1621]]
theorem inv_179 : ∀ i j, ∑ l, M179 i l * N179 l j = if i = j then (9955 : ℤ) else 0 := by decide +kernel
theorem noGolden_179 : NoGolden c179.B := noGolden_of_inv c179.B M179 N179 9955 gold_179 inv_179 (by decide)

/-- `B² + B − 1` at level 181, entrywise. -/
def M181 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[3, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 0, 1, 2, 0], [0, 6, 3, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 3, 2, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2], [0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1], [0, 0, 0, 1, 2, 0, 0, 1, 2, 1, 1, 2, 1, 0, 0], [0, 1, 2, 1, 0, 2, 0, 1, 0, 0, 0, 0, 1, 1, 2], [2, 0, 0, 1, 0, 0, 2, 0, 0, 1, 1, 1, 1, 1, 1], [1, 0, 1, 1, 1, 1, 0, 2, 0, 1, 0, 0, 1, 1, 1], [0, 0, 0, 1, 2, 0, 0, 0, 2, 1, 2, 2, 0, 1, 0], [1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 2, 0, 1, 0], [1, 0, 0, 0, 1, 0, 1, 0, 2, 1, 2, 1, 1, 1, 0], [0, 0, 0, 1, 2, 0, 1, 0, 2, 2, 1, 2, 0, 0, 0], [1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 2, 0, 1], [2, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0, 2, 0], [0, 1, 2, 1, 0, 2, 1, 1, 0, 0, 0, 0, 1, 0, 2]]
theorem gold_181 : ∀ i j, goldZ c181.B i j = M181 i j := by decide +kernel
def N181 : Fin 15 → Fin 15 → ℤ := mkMat 15 [[1189, -318, 474, -626, 892, 243, -10, -483, 430, -956, -956, 430, -483, -10, 243], [-318, 144, 67, 210, -208, -208, 78, 133, -109, 188, 188, -109, 133, 78, -208], [474, 67, -406, -362, 408, 408, -153, -186, 89, -219, -219, 89, -186, -153, 408], [-626, 210, -362, 144, -87, -87, 276, 221, -186, 166, 166, -186, 221, 276, -87], [892, -208, 408, -87, 12, 12, -329, -120, 518, -560, -560, 518, -120, -329, 12], [243, -208, 408, -87, 12, 661, -329, -769, -131, 89, -560, 518, 529, 320, -637], [-10, 78, -153, 276, -329, -329, -120, 45, -32, 210, 210, -32, 45, -120, 320], [-483, 133, -186, 221, -120, -769, 45, 551, 12, 408, 408, -637, -98, 45, 529], [430, -109, 89, -186, 518, -131, -32, 12, 78, -593, 56, 78, -637, -32, 518], [-956, 188, -219, 166, -560, 89, 210, 408, -593, 606, 606, 56, 408, 210, -560], [-956, 188, -219, 166, -560, -560, 210, 408, 56, 606, 606, -593, 408, 210, 89], [430, -109, 89, -186, 518, 518, -32, -637, 78, 56, -593, 78, 12, -32, -131], [-483, 133, -186, 221, -120, 529, 45, -98, -637, 408, 408, 12, 551, 45, -769], [-10, 78, -153, 276, -329, 320, -120, 45, -32, 210, 210, -32, 45, -120, -329], [243, -208, 408, -87, 12, -637, 320, 529, 518, -560, 89, -131, -769, -329, 661]]
theorem inv_181 : ∀ i j, ∑ l, M181 i l * N181 l j = if i = j then (649 : ℤ) else 0 := by decide +kernel
theorem noGolden_181 : NoGolden c181.B := noGolden_of_inv c181.B M181 N181 649 gold_181 inv_181 (by decide)

/-- `B² + B − 1` at level 191, entrywise. -/
def M191 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[2, 0, 0, 3, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 4, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0], [0, 0, 4, 2, 0, 1, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0], [1, 2, 2, 3, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 0, 0, 2, 1, 1, 1, 1], [0, 0, 1, 0, 0, 2, 1, 1, 1, 0, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 1, 2, 2, 1], [0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 0, 1, 0, 0, 1, 1, 0], [1, 0, 0, 1, 1, 1, 1, 1, 2, 1, 0, 0, 0, 1, 0, 0, 1], [1, 1, 0, 1, 1, 0, 0, 1, 1, 4, 1, 0, 0, 0, 0, 0, 0], [0, 1, 2, 1, 0, 2, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 0, 3, 2, 1, 0, 0, 1], [0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 2, 2, 1, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 2], [0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 1, 2, 2, 1], [0, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 0, 1, 1, 2, 2, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 2, 1, 1, 2]]
theorem gold_191 : ∀ i j, goldZ c191.B i j = M191 i j := by decide +kernel
def V191 : Fin 2 → Fin 17 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1]]
def P191 : Fin 2 → Fin 17 := ![15, 16]
def Lm191 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[18685, 192, -25092, -1233, -7635, -23277, -46080, 45396, -4830, -30009, 31899, 16917, -20472, 16443, 29214, 0, 0], [128, -28, -1046, 626, -144, -540, -1068, 1330, -188, -694, 824, 494, -584, 482, 526, 0, 0], [-8364, -523, 11197, 1077, 3244, 10218, 20382, -20263, 2144, 13507, -14092, -7415, 9118, -7361, -12751, 0, 0], [-411, 313, 1077, -276, 219, 659, 1462, -1563, 340, 758, -1145, -562, 780, -706, -827, 0, 0], [-2545, -72, 3244, 219, 835, 2969, 5598, -5666, 1000, 3871, -4093, -2531, 3134, -2191, -3654, 0, 0], [-7759, -270, 10218, 659, 2969, 9349, 19370, -18976, 2452, 12407, -12915, -6733, 8832, -7405, -12080, 0, 0], [-15360, -534, 20382, 1462, 5598, 19370, 37300, -37588, 4388, 24870, -26192, -13850, 16862, -13708, -22882, 0, 0], [15132, 665, -20263, -1563, -5666, -18976, -37588, 37531, -3972, -24729, 25860, 13903, -17282, 13539, 23527, 0, 0], [-1610, -94, 2144, 340, 1000, 2452, 4388, -3972, 296, 2584, -2982, -1772, 1748, -1256, -3148, 0, 0], [-10003, -347, 13507, 758, 3871, 12407, 24870, -24729, 2584, 16664, -17139, -8944, 11120, -9000, -15501, 0, 0], [10633, 412, -14092, -1145, -4093, -12915, -26192, 25860, -2982, -17139, 18193, 9327, -11804, 9689, 16366, 0, 0], [5639, 247, -7415, -562, -2531, -6733, -13850, 13903, -1772, -8944, 9327, 4960, -5974, 5344, 8479, 0, 0], [-6824, -292, 9118, 780, 3134, 8832, 16862, -17282, 1748, 11120, -11804, -5974, 7446, -6470, -10276, 0, 0], [5481, 241, -7361, -706, -2191, -7405, -13708, 13539, -1256, -9000, 9689, 5344, -6470, 5540, 8499, 0, 0], [9738, 263, -12751, -827, -3654, -12080, -22882, 23527, -3148, -15501, 16366, 8479, -10276, 8499, 14483, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Lp191 : Fin 17 → Fin 2 → ℤ := mkRect 17 2 [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, -1298], [-1298, 0], [1298, 0], [0, 1298]]
theorem ker_191 : ∀ t i, ∑ j, M191 i j * V191 t j = 0 := by decide +kernel
theorem pattern_191 : ∀ s t, (V191 s (P191 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_191 : ∀ i j, ∑ l, Lm191 i l * M191 l j + ∑ t, Lp191 i t * (if j = P191 t then 1 else 0) = if i = j then (1298 : ℤ) else 0 := by decide +kernel
theorem goldenSector_191 : GoldenSectorSpan c191.B V191 := goldenSectorSpan_of_cert c191.B M191 V191 P191 Lm191 Lp191 1298 gold_191 ker_191 pattern_191 left_191 (by decide)

/-- `B² + B − 1` at level 193, entrywise. -/
def M193 : Fin 16 → Fin 16 → ℤ := mkMat 16 [[2, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 1, 0], [1, 2, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1], [0, 1, 2, 1, 1, 0, 0, 0, 1, 2, 0, 1, 0, 1, 0, 1], [1, 0, 1, 2, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 0, 0], [1, 1, 1, 0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1], [1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 2, 0, 2, 0, 1, 0], [0, 1, 0, 1, 1, 0, 2, 1, 0, 1, 0, 1, 0, 1, 1, 1], [1, 1, 0, 0, 0, 1, 1, 2, 0, 1, 1, 0, 2, 0, 1, 0], [0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 1, 1, 2], [0, 0, 2, 1, 1, 0, 1, 1, 1, 2, 0, 0, 0, 0, 1, 1], [1, 1, 0, 1, 0, 2, 0, 1, 1, 0, 2, 1, 1, 0, 0, 0], [0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 2, 0, 1, 1, 0], [1, 0, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 4, 0, 0, 0], [1, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 2, 0, 1], [1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 2, 1], [0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 0, 0, 0, 1, 1, 2]]
theorem gold_193 : ∀ i j, goldZ c193.B i j = M193 i j := by decide +kernel
def N193 : Fin 16 → Fin 16 → ℤ := mkMat 16 [[138, 336, 138, 303, -258, 39, -60, -225, -159, -159, -225, -60, 39, -258, 303, 138], [336, 732, 501, 501, -786, 138, 105, -555, -423, -423, -555, 105, 138, -786, 501, 501], [138, 501, 248, 303, -478, 149, -60, -335, -214, -104, -445, 105, 94, -368, 303, 193], [303, 501, 303, 413, -588, 94, 160, -555, -269, -214, -390, 50, 149, -588, 358, 303], [-258, -786, -478, -588, 908, -214, -60, 490, 314, 424, 710, -60, -104, 688, -588, -368], [39, 138, 149, 94, -214, 127, 50, -170, -137, -82, -115, -5, 17, -104, 149, 94], [-60, 105, -60, 160, -60, 50, 50, -60, -115, -5, -60, -5, -5, -60, 50, 105], [-225, -555, -335, -555, 490, -170, -60, 545, 325, 380, 490, -60, -115, 710, -390, -445], [-159, -423, -214, -269, 314, -137, -115, 325, 127, 182, 380, -5, -82, 424, -214, -104], [-159, -423, -104, -214, 424, -82, -5, 380, 182, 127, 325, -115, -137, 314, -269, -214], [-225, -555, -445, -390, 710, -115, -60, 490, 380, 325, 545, -60, -170, 490, -555, -335], [-60, 105, 105, 50, -60, -5, -5, -60, -5, -115, -60, 50, 50, -60, 160, -60], [39, 138, 94, 149, -104, 17, -5, -115, -82, -137, -170, 50, 127, -214, 94, 149], [-258, -786, -368, -588, 688, -104, -60, 710, 424, 314, 490, -60, -214, 908, -588, -478], [303, 501, 303, 358, -588, 149, 50, -390, -214, -269, -555, 160, 94, -588, 413, 303], [138, 501, 193, 303, -368, 94, 105, -445, -104, -214, -335, -60, 149, -478, 303, 248]]
theorem inv_193 : ∀ i j, ∑ l, M193 i l * N193 l j = if i = j then (330 : ℤ) else 0 := by decide +kernel
theorem noGolden_193 : NoGolden c193.B := noGolden_of_inv c193.B M193 N193 330 gold_193 inv_193 (by decide)

/-- `B² + B − 1` at level 197, entrywise. -/
def M197 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[2, 3, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0], [1, 4, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 0, 0, 2, 0, 0, 1, 1], [0, 0, 0, 3, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 1], [0, 0, 1, 0, 2, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0], [0, 1, 1, 1, 0, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], [0, 1, 1, 0, 1, 1, 2, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0], [0, 0, 0, 1, 1, 1, 1, 2, 1, 0, 1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 0, 1, 1, 1, 1, 2, 1, 1, 0, 0, 1, 0, 0, 0], [0, 0, 2, 0, 1, 1, 0, 0, 1, 2, 1, 0, 2, 0, 0, 0, 1], [0, 0, 0, 2, 0, 1, 1, 1, 1, 1, 2, 1, 0, 0, 1, 0, 0], [0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 2, 1, 1, 1, 1, 1], [0, 0, 2, 0, 1, 1, 0, 0, 0, 2, 0, 1, 2, 1, 0, 0, 1], [1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 1, 1], [0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 2, 1, 1], [0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 2, 1], [0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 2]]
theorem gold_197 : ∀ i j, goldZ c197.B i j = M197 i j := by decide +kernel
def N197 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[602, 255, 684, -108, -438, -537, -306, 783, -570, 189, -42, -42, 189, -570, 783, -306, -537], [85, 222, -20, -64, 24, -141, -75, 145, -196, 112, 46, 46, 112, -196, 145, -75, -141], [228, -20, 134, 46, -97, -108, 24, 145, -218, 79, -53, -53, 79, -218, 145, 24, -108], [-36, -64, 46, 211, 200, 101, 13, -174, 68, -130, -42, -42, -130, 68, -174, 13, 101], [-146, 24, -97, 200, 244, 2, 35, -174, 134, -31, -64, -64, -31, 134, -174, 35, 2], [-179, -141, -108, 101, 2, 387, -86, -174, 90, -97, 57, -262, -97, 409, -174, 233, 68], [-102, -75, 24, 13, 35, -86, 409, -174, 299, -262, -119, 200, 57, -20, -174, -229, 233], [261, 145, 145, -174, -174, -174, -174, 464, -174, 145, -174, 145, 145, -493, 464, -174, -174], [-190, -196, -218, 68, 134, 90, 299, -174, 288, -119, -9, -9, -119, 288, -493, -20, 409], [63, 112, 79, -130, -31, -97, -262, 145, -119, 68, 233, -86, 68, -119, 145, 57, -97], [-14, 46, -53, -42, -64, 57, -119, -174, -9, 233, 90, 90, -86, -9, 145, 200, -262], [-14, 46, -53, -42, -64, -262, 200, 145, -9, -86, 90, 90, 233, -9, -174, -119, 57], [63, 112, 79, -130, -31, -97, 57, 145, -119, 68, -86, 233, 68, -119, 145, -262, -97], [-190, -196, -218, 68, 134, 409, -20, -493, 288, -119, -9, -9, -119, 288, -174, 299, 90], [261, 145, 145, -174, -174, -174, -174, 464, -493, 145, 145, -174, 145, -174, 464, -174, -174], [-102, -75, 24, 13, 35, 233, -229, -174, -20, 57, 200, -119, -262, 299, -174, 409, -86], [-179, -141, -108, 101, 2, 68, 233, -174, 409, -97, -262, 57, -97, 90, -174, -86, 387]]
theorem inv_197 : ∀ i j, ∑ l, M197 i l * N197 l j = if i = j then (319 : ℤ) else 0 := by decide +kernel
theorem noGolden_197 : NoGolden c197.B := noGolden_of_inv c197.B M197 N197 319 gold_197 inv_197 (by decide)

/-- `B² + B − 1` at level 199, entrywise. -/
def M199 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[6, 1, 1, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 3, 1, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [1, 1, 2, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0], [0, 2, 0, 2, 0, 1, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 2], [0, 0, 1, 0, 2, 1, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0], [3, 2, 1, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 2, 0, 0, 0, 3, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 1, 2, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 0, 2, 1, 0], [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1, 0, 0, 2], [0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 1, 1, 0], [0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 2, 1, 1, 1, 1], [0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 2], [0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1, 2, 1, 0, 2, 1, 0], [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1], [0, 1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 0, 1, 2]]
theorem gold_199 : ∀ i j, goldZ c199.B i j = M199 i j := by decide +kernel
def V199 : Fin 2 → Fin 17 → ℤ := ![![0, 1, -1, -1, -1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 0, 1, 0], ![0, -1, 1, 0, 0, 0, -2, 1, 0, 1, 0, 0, -1, -1, 0, 0, 1]]
def P199 : Fin 2 → Fin 17 := ![15, 16]
def Lm199 : Fin 17 → Fin 17 → ℤ := mkMat 17 [[-5, -71, 6, 34, -21, 72, -13, -6, 45, 0, 0, -16, 1, 1, -16, 0, 0], [-71, -621, 303, 507, 89, 248, -233, 60, 276, 242, -121, 39, -252, -252, -203, 0, 0], [6, 303, -225, -186, 1, -38, 185, -138, -54, -242, 121, -126, 144, 144, 116, 0, 0], [34, 507, -186, -449, -75, -175, 161, -56, -185, -121, 0, 12, 211, 211, 133, 0, 0], [-21, 89, 1, -75, -64, 12, 18, -1, -53, -121, 0, -43, 101, 101, 78, 0, 0], [72, 248, -38, -175, 12, -214, 42, 38, -164, 0, 0, 61, 34, 34, 61, 0, 0], [-26, -466, 370, 322, 36, 84, -237, 114, 234, 242, -242, 62, -140, -140, -180, 0, 0], [-6, 60, -138, -56, -1, 38, 57, 17, -67, 0, 121, 5, -23, -23, 5, 0, 0], [45, 276, -54, -185, -53, -164, 117, -67, -163, -121, 0, 23, 112, 112, 144, 0, 0], [0, 242, -242, -121, -121, 0, 121, 0, -121, -242, 242, -121, 121, 121, 121, 0, 0], [0, -121, 121, 0, 0, 0, -121, 121, 0, 242, 0, 121, -121, -121, -121, 0, 0], [-16, 39, -126, 12, -43, 61, 31, 5, 23, -121, 121, -148, -21, 100, 94, 0, 0], [1, -252, 144, 211, 101, 34, -70, -23, 112, 121, -121, -21, -97, -97, -21, 0, 0], [1, -252, 144, 211, 101, 34, -70, -23, 112, 121, -121, 100, -97, -97, -142, 0, 0], [-16, -203, 116, 133, 78, 61, -90, 5, 144, 121, -121, 94, -21, -142, -148, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Lp199 : Fin 17 → Fin 2 → ℤ := mkRect 17 2 [[0, 0], [121, -121], [-121, 121], [-121, 0], [-121, 0], [0, 0], [0, -242], [121, 121], [-121, 0], [0, 121], [121, 0], [0, 0], [0, -121], [0, -121], [0, 0], [121, 0], [0, 121]]
theorem ker_199 : ∀ t i, ∑ j, M199 i j * V199 t j = 0 := by decide +kernel
theorem pattern_199 : ∀ s t, (V199 s (P199 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_199 : ∀ i j, ∑ l, Lm199 i l * M199 l j + ∑ t, Lp199 i t * (if j = P199 t then 1 else 0) = if i = j then (121 : ℤ) else 0 := by decide +kernel
theorem goldenSector_199 : GoldenSectorSpan c199.B V199 := goldenSectorSpan_of_cert c199.B M199 V199 P199 Lm199 Lp199 121 gold_199 ker_199 pattern_199 left_199 (by decide)

/-- `B² + B − 1` at level 211, entrywise. -/
def M211 : Fin 18 → Fin 18 → ℤ := mkMat 18 [[2, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1], [0, 3, 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0], [1, 0, 2, 2, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], [0, 2, 2, 3, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], [1, 0, 1, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1], [1, 0, 1, 0, 1, 2, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0], [1, 0, 0, 0, 1, 0, 2, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1], [1, 0, 0, 0, 0, 1, 0, 2, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1], [0, 0, 1, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 1, 1, 0, 0, 1], [0, 0, 0, 0, 1, 1, 1, 1, 0, 2, 1, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 2, 1, 0, 1, 0, 1, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 2, 0, 0, 1, 1, 0], [1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 2, 2, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 2, 1, 1, 0, 1], [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 2, 0, 1, 1], [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 2, 1, 0], [1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 2, 0], [1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 2]]
theorem gold_211 : ∀ i j, goldZ c211.B i j = M211 i j := by decide +kernel
def N211 : Fin 18 → Fin 18 → ℤ := mkMat 18 [[-848, 500, 516, -892, 164, 1792, 2034, 758, -320, -2146, -782, 142, 142, -782, -2146, -320, 758, 2034], [1000, 852, -4808, 1616, 120, 3904, 516, -1552, 252, -760, 76, 428, 428, 76, -760, 252, -1552, 516], [516, -2404, -408, 3332, 2188, -2344, -1222, 714, -56, 538, -386, 274, 274, -386, 538, -56, 714, -1222], [-892, 808, 3332, 472, 956, -3004, -540, 2474, -650, -518, 384, -1684, -1684, 384, -518, -650, 2474, -540], [164, 60, 2188, 956, 1880, -848, -1882, 1154, -2696, 274, 2298, -1046, -1046, 2298, 274, -2696, 1154, -1882], [1792, 1952, -2344, -3004, -848, 3860, 340, -2542, 2870, -166, -980, 76, 76, -980, -166, 2870, -2542, 340], [2034, 258, -1222, -540, -1882, 340, 4531, -3675, 3024, 2507, -749, -3169, 3475, -749, -815, -298, -353, -2113], [758, -776, 714, 2474, 1154, -2542, -3675, 1242, -1563, 1550, -155, -2971, 351, 3167, -1772, -1563, 4564, -353], [-320, 126, -56, -650, -2696, 2870, 3024, -1563, 1979, -89, 1836, -1200, 2122, -1486, -89, -1343, -1563, -298], [-2146, -380, 538, -518, 274, -166, 2507, 1550, -89, 2694, 395, -573, 2749, -2927, -628, -89, -1772, -815], [-782, 38, -386, 384, 2298, -980, -749, -155, 1836, 395, 791, -441, -441, 791, -2927, -1486, 3167, -749], [142, 214, 274, -1684, -1046, 76, -3169, -2971, -1200, -573, -441, 1363, 1363, -441, 2749, 2122, 351, 3475], [142, 214, 274, -1684, -1046, 76, 3475, 351, 2122, 2749, -441, 1363, 1363, -441, -573, -1200, -2971, -3169], [-782, 38, -386, 384, 2298, -980, -749, 3167, -1486, -2927, 791, -441, -441, 791, 395, 1836, -155, -749], [-2146, -380, 538, -518, 274, -166, -815, -1772, -89, -628, -2927, 2749, -573, 395, 2694, -89, 1550, 2507], [-320, 126, -56, -650, -2696, 2870, -298, -1563, -1343, -89, -1486, 2122, -1200, 1836, -89, 1979, -1563, 3024], [758, -776, 714, 2474, 1154, -2542, -353, 4564, -1563, -1772, 3167, 351, -2971, -155, 1550, -1563, 1242, -3675], [2034, 258, -1222, -540, -1882, 340, -2113, -353, -298, -815, -749, 3475, -3169, -749, 2507, 3024, -3675, 4531]]
theorem inv_211 : ∀ i j, ∑ l, M211 i l * N211 l j = if i = j then (6644 : ℤ) else 0 := by decide +kernel
theorem noGolden_211 : NoGolden c211.B := noGolden_of_inv c211.B M211 N211 6644 gold_211 inv_211 (by decide)

/-- `B² + B − 1` at level 223, entrywise. -/
def M223 : Fin 19 → Fin 19 → ℤ := mkMat 19 [[3, 1, 2, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [1, 2, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0], [4, 2, 3, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 6, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 1, 3, 2, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 1, 1, 3, 2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 1, 2, 0, 2, 0, 0, 1, 0, 0, 1, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 1, 1, 0, 2, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 1, 0, 0, 0, 0, 2, 2, 1, 0], [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 0, 1, 2, 1, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 1, 0, 2, 0], [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1, 2, 1, 2, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 2, 1, 2, 0, 0, 1, 1], [1, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 1, 0, 0, 2, 1, 1, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 0, 0, 0, 1, 4, 0, 0], [0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 1, 1, 0, 2, 0], [0, 0, 0, 0, 1, 0, 2, 0, 2, 0, 0, 2, 0, 1, 1, 0, 0, 0, 2]]
theorem gold_223 : ∀ i j, goldZ c223.B i j = M223 i j := by decide +kernel
def N223 : Fin 19 → Fin 19 → ℤ := mkMat 19 [[4, 33, -23, -16, 8, 28, -15, -36, -19, -9, 19, 31, 5, 5, 31, 19, -9, -36, -19], [33, 164, -108, -60, 45, 94, -79, -131, -69, -28, 45, 125, 14, 14, 125, 45, -28, -131, -69], [-46, -216, 141, 72, -74, -104, 120, 168, 82, 34, -52, -158, -20, -20, -158, -52, 34, 168, 82], [-16, -60, 36, 17, -27, -16, 39, 39, 17, 6, -5, -38, -5, -5, -38, -5, 6, 39, 17], [8, 45, -37, -27, 4, 50, -6, -51, -35, -12, 26, 47, 7, 7, 47, 26, -12, -51, -35], [28, 94, -52, -16, 50, 6, -71, -49, -16, -5, -5, 50, 6, 6, 50, -5, -5, -49, -16], [-15, -79, 60, 39, -6, -71, 11, 82, 57, 19, -39, -78, -10, -10, -78, -39, 19, 82, 57], [-36, -131, 84, 39, -51, -49, 82, 103, 53, 21, -18, -96, -15, -4, -85, -18, 10, 81, 31], [-19, -69, 41, 17, -35, -16, 57, 53, 18, 11, -2, -50, -12, -1, -28, -2, 0, 31, 7], [-9, -28, 17, 6, -12, -5, 19, 21, 11, 9, -1, -21, -7, 4, -10, -1, -2, 10, 0], [19, 45, -26, -5, 26, -5, -39, -18, -2, -1, -7, 14, -4, 7, 25, -7, -1, -18, -2], [31, 125, -79, -38, 47, 50, -78, -96, -50, -21, 14, 84, 13, 13, 84, 25, -10, -85, -28], [5, 14, -10, -5, 7, 6, -10, -15, -12, -7, -4, 13, 0, 0, 13, 7, 4, -4, -1], [5, 14, -10, -5, 7, 6, -10, -4, -1, 4, 7, 13, 0, 0, 13, -4, -7, -15, -12], [31, 125, -79, -38, 47, 50, -78, -85, -28, -10, 25, 84, 13, 13, 84, 14, -21, -96, -50], [19, 45, -26, -5, 26, -5, -39, -18, -2, -1, -7, 25, 7, -4, 14, -7, -1, -18, -2], [-9, -28, 17, 6, -12, -5, 19, 10, 0, -2, -1, -10, 4, -7, -21, -1, 9, 21, 11], [-36, -131, 84, 39, -51, -49, 82, 81, 31, 10, -18, -85, -4, -15, -96, -18, 21, 103, 53], [-19, -69, 41, 17, -35, -16, 57, 31, 7, 0, -2, -28, -1, -12, -50, -2, 11, 53, 18]]
theorem inv_223 : ∀ i j, ∑ l, M223 i l * N223 l j = if i = j then (11 : ℤ) else 0 := by decide +kernel
theorem noGolden_223 : NoGolden c223.B := noGolden_of_inv c223.B M223 N223 11 gold_223 inv_223 (by decide)

/-- `B² + B − 1` at level 227, entrywise. -/
def M227 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[2, 0, 3, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 2, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 2, 3, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0], [1, 0, 1, 0, 2, 0, 0, 0, 0, 1, 0, 2, 0, 0, 1, 0, 1, 0, 2, 0], [0, 0, 0, 4, 0, 3, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1], [0, 3, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 0, 1, 1, 2, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1], [1, 0, 1, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 1, 1, 1, 1, 0, 1, 1, 0, 1], [0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 1, 2, 0, 0, 1, 0, 1, 0, 2, 0], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 1], [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 2, 0, 2, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 2, 0, 1, 1, 1, 1], [0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 2, 0, 1, 1], [0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 2, 0, 1], [0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 2, 0, 0, 1, 0, 1, 0, 2, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2]]
theorem gold_227 : ∀ i j, goldZ c227.B i j = M227 i j := by decide +kernel
def N227 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[-306, 78, 1155, 624, 3861, 972, 4014, -1248, -738, 1569, 975, -3105, -1953, -2082, 1446, -2082, 1446, -1953, -3105, 975], [26, 1342, 310, -124, 2, -40, -1459, 67, -821, -364, 1209, 349, -228, 184, -712, 184, -712, -228, 349, 1209], [385, 310, -46, 1394, 141, -1734, -1590, -616, 1578, -865, -469, -102, 216, 1207, -59, 1207, -59, 216, -102, -469], [208, -124, 1394, -2621, -1070, 1852, -2984, 536, 2120, -740, -102, 1163, 1977, -157, -1895, -157, -1895, 1977, 1163, -102], [1287, 2, 141, -1070, -1168, 554, 632, 330, -1634, -1547, -337, 1438, 117, 239, 51, 239, 51, 117, 1438, -337], [648, -80, -3468, 3704, 1108, 103, 2956, -168, -1972, 1064, 448, -1048, -1422, -872, 1218, -872, 1218, -1422, -1048, 448], [1338, -1459, -1590, -2984, 632, 1478, -1666, 2529, 2833, -1718, -409, 1141, 2343, 767, -3267, 767, -3267, 2343, 1141, -409], [-416, 67, -616, 536, 330, -84, 2529, -1072, 285, 1118, -2149, -1059, 390, -410, 2161, -410, 2161, 390, -1059, -2149], [-246, -821, 1578, 2120, -1634, -986, 2833, 285, 1238, 548, -398, -58, -2145, -641, 1056, -641, 1056, -2145, -58, -398], [523, -364, -865, -740, -1547, 532, -1718, 1118, 548, 1366, 156, 734, 969, -58, -956, -58, -956, 969, 734, 156], [325, 1209, -469, -102, -337, 224, -409, -2149, -398, 156, 904, 2824, 408, -234, 331, -234, 331, 408, -3149, 904], [-1035, 349, -102, 1163, 1438, -524, 1141, -1059, -58, 734, 2824, -3193, -3204, -377, -2775, -377, 3198, 2769, 2780, -3149], [-651, -228, 216, 1977, 117, -711, 2343, 390, -2145, 969, 408, -3204, -849, 2076, 702, -3897, 702, -849, 2769, 408], [-694, 184, 1207, -157, 239, -436, 767, -410, -641, -58, -234, -377, 2076, 811, 3968, 811, -2005, -3897, -377, -234], [482, -712, -59, -1895, 51, 609, -3267, 2161, 1056, -956, 331, -2775, 702, 3968, 2297, -2005, -3676, 702, 3198, 331], [-694, 184, 1207, -157, 239, -436, 767, -410, -641, -58, -234, -377, -3897, 811, -2005, 811, 3968, 2076, -377, -234], [482, -712, -59, -1895, 51, 609, -3267, 2161, 1056, -956, 331, 3198, 702, -2005, -3676, 3968, 2297, 702, -2775, 331], [-651, -228, 216, 1977, 117, -711, 2343, 390, -2145, 969, 408, 2769, -849, -3897, 702, 2076, 702, -849, -3204, 408], [-1035, 349, -102, 1163, 1438, -524, 1141, -1059, -58, 734, -3149, 2780, 2769, -377, 3198, -377, -2775, -3204, -3193, 2824], [325, 1209, -469, -102, -337, 224, -409, -2149, -398, 156, 904, -3149, 408, -234, 331, -234, 331, 408, 2824, 904]]
theorem inv_227 : ∀ i j, ∑ l, M227 i l * N227 l j = if i = j then (5973 : ℤ) else 0 := by decide +kernel
theorem noGolden_227 : NoGolden c227.B := noGolden_of_inv c227.B M227 N227 5973 gold_227 inv_227 (by decide)

/-- `B² + B − 1` at level 229, entrywise. -/
def M229 : Fin 19 → Fin 19 → ℤ := mkMat 19 [[2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0], [0, 6, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0, 1, 2, 0, 0], [0, 3, 0, 2, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 3, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 2, 1, 0, 0], [0, 1, 0, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1], [1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 2, 1, 2, 0, 0, 0, 1, 1], [1, 0, 2, 0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0], [0, 0, 1, 0, 2, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0], [0, 0, 0, 1, 1, 1, 0, 1, 1, 2, 0, 0, 0, 1, 1, 1, 0, 0, 1], [0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 2, 1], [2, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 1, 0, 0, 0, 1, 0], [2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 2, 0, 0, 0, 0, 2, 0], [0, 0, 0, 1, 0, 1, 2, 0, 0, 1, 1, 1, 0, 2, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 2, 1, 1, 0, 1], [0, 0, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 2, 1, 0, 1], [1, 0, 2, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0], [1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 2, 0], [0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 2]]
theorem gold_229 : ∀ i j, goldZ c229.B i j = M229 i j := by decide +kernel
def N229 : Fin 19 → Fin 19 → ℤ := mkMat 19 [[-1194, 1028, -1029, -1788, -996, -402, 1105, 918, -435, 1446, -798, 225, 225, -798, 1446, -435, 918, 1105, -402], [1028, -798, 302, 1501, 1380, 907, -831, -314, -171, -1414, 203, -17, -17, 203, -1414, -171, -314, -831, 907], [-1029, 302, 16, -204, -1304, -600, 280, 115, 720, 401, -50, 313, 313, -50, 401, 720, 115, 280, -600], [-1788, 1501, -204, -1986, -1722, -1524, 1017, 445, -6, 2150, -127, 214, 214, -127, 2150, -6, 445, 1017, -1524], [-996, 1380, -1304, -1722, -2283, -1557, 1644, 566, 951, 1721, -512, -281, -281, -512, 1721, 951, 566, 1644, -1557], [-402, 907, -600, -1524, -1557, -435, 203, -490, 522, 1017, -1183, -270, -270, 346, 1017, 522, 1039, 1732, -435], [1105, -831, 280, 1017, 1644, 203, -1216, -281, 368, -1392, 654, 126, 126, 654, -1392, -1161, -281, -1216, 1732], [918, -314, 115, 445, 566, -490, -281, -798, 588, 302, 214, -1095, 434, 214, -1227, -941, 731, -281, 1039], [-435, -171, 720, -6, 951, 522, 368, 588, 291, -303, 808, 324, 324, -721, -303, -1238, -941, -1161, 522], [1446, -1414, 401, 2150, 1721, 1017, -1392, 302, -303, -1513, 467, 104, 104, 467, -1513, -303, -1227, -1392, 1017], [-798, 203, -50, -127, -512, -1183, 654, 214, 808, 467, -226, -787, 742, -226, 467, -721, 214, 654, 346], [225, -17, 313, 214, -281, -270, 126, -1095, 324, 104, -787, -853, 676, 742, 104, 324, 434, 126, -270], [225, -17, 313, 214, -281, -270, 126, 434, 324, 104, 742, 676, -853, -787, 104, 324, -1095, 126, -270], [-798, 203, -50, -127, -512, 346, 654, 214, -721, 467, -226, 742, -787, -226, 467, 808, 214, 654, -1183], [1446, -1414, 401, 2150, 1721, 1017, -1392, -1227, -303, -1513, 467, 104, 104, 467, -1513, -303, 302, -1392, 1017], [-435, -171, 720, -6, 951, 522, -1161, -941, -1238, -303, -721, 324, 324, 808, -303, 291, 588, 368, 522], [918, -314, 115, 445, 566, 1039, -281, 731, -941, -1227, 214, 434, -1095, 214, 302, 588, -798, -281, -490], [1105, -831, 280, 1017, 1644, 1732, -1216, -281, -1161, -1392, 654, 126, 126, 654, -1392, 368, -281, -1216, 203], [-402, 907, -600, -1524, -1557, -435, 1732, 1039, 522, 1017, 346, -270, -270, -1183, 1017, 522, -490, 203, -435]]
theorem inv_229 : ∀ i j, ∑ l, M229 i l * N229 l j = if i = j then (1529 : ℤ) else 0 := by decide +kernel
theorem noGolden_229 : NoGolden c229.B := noGolden_of_inv c229.B M229 N229 1529 gold_229 inv_229 (by decide)

/-- `B² + B − 1` at level 233, entrywise. -/
def M233 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 1, 2, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 2, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0], [1, 0, 0, 4, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1], [0, 1, 0, 0, 2, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1], [0, 2, 1, 0, 0, 2, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1], [0, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 1, 1, 1, 1, 2, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0], [0, 1, 1, 0, 1, 1, 0, 1, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0], [0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 1, 1, 0, 1, 1, 1, 0], [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 2, 1, 1, 0, 0, 0, 0, 1], [1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 2, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 2, 0, 1, 0, 1, 0], [0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 1, 1, 1], [0, 1, 1, 0, 1, 1, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 2, 0, 1, 0], [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 1, 1], [0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1], [0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 2]]
theorem gold_233 : ∀ i j, goldZ c233.B i j = M233 i j := by decide +kernel
def N233 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[-4668, 3420, 450, 5169, 2100, -5754, -9879, -3642, 2430, 2034, 1605, -2355, 10185, 10185, -2355, 1605, 2034, 2430, -3642, -9879], [1140, -3862, -2498, 2056, 945, 4432, -1475, -2179, -1607, -705, 4773, 2991, -2168, -2168, 2991, 4773, -705, -1607, -2179, -1475], [150, -2498, -1750, -298, -4566, 2573, -1189, 1561, 1352, 2892, 2760, -3444, -1, -1, -3444, 2760, 2892, 1352, 1561, -1189], [1723, 2056, -298, 2122, 2210, 1506, 637, 3420, -529, -1563, -1783, -1321, -2784, -2784, -1321, -1783, -1563, -529, 3420, 637], [700, 945, -4566, 2210, 296, -5996, -1948, -1717, 4509, 2694, 2078, 131, -1805, -1805, 131, 2078, 2694, 4509, -1717, -1948], [-1918, 4432, 2573, 1506, -5996, 10, 2529, -3829, 2012, 1044, -1805, -683, 1165, 1165, -683, -1805, 1044, 2012, -3829, 2529], [-3293, -1475, -1189, 637, -1948, 2529, 1726, -1035, 7622, 1539, -100, -1519, -5127, 11076, -1519, -100, 1539, -8581, -1035, 1726], [-1214, -2179, 1561, 3420, -1717, -3829, -1035, -3488, 868, 8568, 2507, 3893, -496, -496, 3893, 2507, -7635, 868, -3488, -1035], [810, -1607, 1352, -529, 4509, 2012, 7622, 868, -7822, -10308, -1299, 846, 7556, -8647, 846, -1299, 5895, 8381, 868, -8581], [678, -705, 2892, -1563, 2694, 1044, 1539, 8568, -10308, -7668, -10209, -12, 8205, -7998, -12, 5994, 8535, 5895, -7635, 1539], [535, 4773, 2760, -1783, 2078, -1805, -100, 2507, -1299, -10209, -958, 7160, 8458, -7745, -9043, -958, 5994, -1299, 2507, -100], [-785, 2991, -3444, -1321, 131, -683, -1519, 3893, 846, -12, 7160, -1420, -6656, 9547, -1420, -9043, -12, 846, 3893, -1519], [3395, -2168, -1, -2784, -1805, 1165, -5127, -496, 7556, 8205, 8458, -6656, -18206, 14200, 9547, -7745, -7998, -8647, -496, 11076], [3395, -2168, -1, -2784, -1805, 1165, 11076, -496, -8647, -7998, -7745, 9547, 14200, -18206, -6656, 8458, 8205, 7556, -496, -5127], [-785, 2991, -3444, -1321, 131, -683, -1519, 3893, 846, -12, -9043, -1420, 9547, -6656, -1420, 7160, -12, 846, 3893, -1519], [535, 4773, 2760, -1783, 2078, -1805, -100, 2507, -1299, 5994, -958, -9043, -7745, 8458, 7160, -958, -10209, -1299, 2507, -100], [678, -705, 2892, -1563, 2694, 1044, 1539, -7635, 5895, 8535, 5994, -12, -7998, 8205, -12, -10209, -7668, -10308, 8568, 1539], [810, -1607, 1352, -529, 4509, 2012, -8581, 868, 8381, 5895, -1299, 846, -8647, 7556, 846, -1299, -10308, -7822, 868, 7622], [-1214, -2179, 1561, 3420, -1717, -3829, -1035, -3488, 868, -7635, 2507, 3893, -496, -496, 3893, 2507, 8568, 868, -3488, -1035], [-3293, -1475, -1189, 637, -1948, 2529, 1726, -1035, -8581, 1539, -100, -1519, 11076, -5127, -1519, -100, 1539, 7622, -1035, 1726]]
theorem inv_233 : ∀ i j, ∑ l, M233 i l * N233 l j = if i = j then (16203 : ℤ) else 0 := by decide +kernel
theorem noGolden_233 : NoGolden c233.B := noGolden_of_inv c233.B M233 N233 16203 gold_233 inv_233 (by decide)

/-- `B² + B − 1` at level 239, entrywise. -/
def M239 : Fin 21 → Fin 21 → ℤ := mkMat 21 [[2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 3, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 4, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 2, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 2, 1, 4, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 3, 1, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 0, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1], [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1], [0, 0, 0, 1, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1], [1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0], [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 1, 1, 1, 0, 0, 0, 0, 1], [0, 2, 1, 0, 2, 0, 0, 1, 0, 0, 1, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 4, 1, 0, 0, 0, 0, 0, 0], [0, 0, 2, 1, 1, 1, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 2, 0, 1, 1, 1, 1], [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 2, 1], [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 2, 2, 0, 1], [0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 2, 2, 1, 1], [0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 2, 0, 1, 2, 0], [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 2]]
theorem gold_239 : ∀ i j, goldZ c239.B i j = M239 i j := by decide +kernel
def N239 : Fin 21 → Fin 21 → ℤ := mkMat 21 [[346, 1476, -2148, 420, 450, -4254, 3960, -1812, -810, -3822, -264, 1086, -1008, 444, 3006, -1722, -12, 3288, 3288, -12, -1722], [984, 508, 184, 1036, -848, -1878, 1936, -2120, -40, -1204, -1826, -454, 1038, 312, 366, 60, 362, 670, 670, 362, 60], [-716, 92, -521, 168, -87, -1221, -552, 539, 833, -977, 1087, 381, -421, -36, 1683, -226, -76, 265, 265, -76, -226], [140, 518, 168, 172, 108, -430, 452, -1332, 838, -960, -1110, -74, -306, 904, -254, 434, 702, -464, -464, 702, 434], [150, -424, -87, 108, -75, -359, 52, 213, -221, -253, -223, 353, 791, -430, 389, -336, 2, 431, 431, 2, -336], [-1418, -939, -1221, -430, -359, 452, -1842, 2707, 575, 887, 3042, 1342, 498, -1548, 1970, -996, -865, 92, 92, -865, -996], [1320, 968, -552, 452, 52, -1842, 2202, -1116, -770, -1728, -2176, -596, -88, 132, 1216, -358, 338, 1372, 1372, 338, -358], [-604, -1060, 539, -1332, 213, 2707, -1116, 221, -63, 1459, 1623, -319, 509, -96, -1297, 940, -84, -1459, -1459, -84, 940], [-270, -20, 833, 838, -221, 575, -770, -63, -777, -577, -275, 41, -249, 774, -1163, 676, 32, 43, 43, 32, 676], [-1274, -602, -977, -960, -253, 887, -1728, 1459, -577, 103, 1913, 1421, 435, -786, 1635, -336, -176, 253, 253, -176, -336], [-88, -913, 1087, -1110, -223, 3042, -2176, 1623, -275, 1913, 596, 372, 528, -792, -1600, 368, 19, -1290, -1290, 19, 368], [362, -227, 381, -74, 353, 1342, -596, -319, 41, 1421, 372, -972, -36, -124, -1056, 962, -153, -1154, -1154, -153, 962], [-336, 519, -421, -306, 791, 498, -88, 509, -249, 435, 528, -36, -832, 180, -316, -116, -243, 10, 10, -243, -116], [148, 156, -36, 904, -430, -1548, 132, -96, 774, -786, -792, -124, 180, 620, 652, -182, 142, 252, 252, 142, -182], [1002, 183, 1683, -254, 389, 1970, 1216, -1297, -1163, 1635, -1600, -1056, -316, 652, -2980, 632, 81, -656, -656, 81, 632], [-574, 30, -226, 434, -336, -996, -358, 940, 676, -336, 368, 962, -116, -182, 632, 588, -226, 1226, -732, -226, -1370], [-4, 181, -76, 702, 2, -865, 338, -84, 32, -176, 19, -153, -243, 142, 81, -226, 13, 1333, -625, 13, -226], [1096, 335, 265, -464, 431, 92, 1372, -1459, 43, 253, -1290, -1154, 10, 252, -656, 1226, 1333, 904, -1054, -625, -732], [1096, 335, 265, -464, 431, 92, 1372, -1459, 43, 253, -1290, -1154, 10, 252, -656, -732, -625, -1054, 904, 1333, 1226], [-4, 181, -76, 702, 2, -865, 338, -84, 32, -176, 19, -153, -243, 142, 81, -226, 13, -625, 1333, 13, -226], [-574, 30, -226, 434, -336, -996, -358, 940, 676, -336, 368, 962, -116, -182, 632, -1370, -226, -732, 1226, -226, 588]]
theorem inv_239 : ∀ i j, ∑ l, M239 i l * N239 l j = if i = j then (1958 : ℤ) else 0 := by decide +kernel
theorem noGolden_239 : NoGolden c239.B := noGolden_of_inv c239.B M239 N239 1958 gold_239 inv_239 (by decide)

/-- `B² + B − 1` at level 241, entrywise. -/
def M241 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0], [1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 2, 0], [0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 0, 1], [0, 0, 0, 2, 2, 3, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1], [0, 0, 1, 2, 2, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 1], [0, 0, 0, 3, 0, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 1, 1, 1, 1, 2, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2], [1, 2, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0], [0, 1, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 2, 1, 1, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 0, 1, 1, 1, 0, 0, 1, 2, 1, 0], [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 1, 1, 0, 1, 2, 0, 0, 0, 0], [1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0], [1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 2, 0, 0, 0, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1], [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 1, 0, 0, 1], [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 1, 1, 1, 0, 2, 1, 0, 1], [0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 1, 0, 0, 1, 2, 2, 0], [1, 2, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0], [0, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 2]]
theorem gold_241 : ∀ i j, goldZ c241.B i j = M241 i j := by decide +kernel
def N241 : Fin 20 → Fin 20 → ℤ := mkMat 20 [[214, -539, -992, -690, -1106, 146, 597, 817, -720, -244, 715, -482, 980, 980, -482, 715, -244, -720, 817, 597], [-539, -1808, 56, 1446, 682, -512, -633, 1138, -52, -241, -796, 1828, -727, -727, 1828, -796, -241, -52, 1138, -633], [-992, 56, -3058, -982, 735, 162, 987, 41, 224, 44, 1772, 134, -983, -983, 134, 1772, 44, 224, 41, 987], [-690, 1446, -982, -1996, 2016, 1029, -93, -544, 40, -146, 60, -53, 504, 504, -53, 60, -146, 40, -544, -93], [-1106, 682, 735, 2016, -1370, -976, -96, -52, 215, -695, 143, -240, 914, 914, -240, 143, -695, 215, -52, -96], [146, -512, 162, 1029, -976, 160, -49, 138, 106, 8, 159, 57, -244, -244, 57, 159, 8, 106, 138, -49], [597, -633, 987, -93, -96, -49, -1688, 402, -378, 195, -567, 1883, -24, -24, -2066, -567, 195, -378, 402, 2261], [817, 1138, 41, -544, -52, 138, 402, -2744, 2757, -388, -1788, -790, -13, -13, -790, 2161, -388, -1192, 1205, 402], [-720, -52, 224, 40, 215, 106, -378, 2757, -3080, -964, 47, 1927, -36, -36, -2022, 47, 2985, 869, -1192, -378], [-244, -241, 44, -146, -695, 8, 195, -388, -964, -2728, -10, 2103, 634, 634, -1846, -10, 1221, 2985, -388, 195], [715, -796, 1772, 60, 143, 159, -567, -1788, 47, -10, -2622, -1956, 2100, -1849, 1993, 1327, -10, 47, 2161, -567], [-482, 1828, 134, -53, -240, 57, 1883, -790, 1927, 2103, -1956, -1934, 299, 299, 2015, 1993, -1846, -2022, -790, -2066], [980, -727, -983, 504, 914, -244, -24, -13, -36, 634, 2100, 299, -1028, -1028, 299, -1849, 634, -36, -13, -24], [980, -727, -983, 504, 914, -244, -24, -13, -36, 634, -1849, 299, -1028, -1028, 299, 2100, 634, -36, -13, -24], [-482, 1828, 134, -53, -240, 57, -2066, -790, -2022, -1846, 1993, 2015, 299, 299, -1934, -1956, 2103, 1927, -790, 1883], [715, -796, 1772, 60, 143, 159, -567, 2161, 47, -10, 1327, 1993, -1849, 2100, -1956, -2622, -10, 47, -1788, -567], [-244, -241, 44, -146, -695, 8, 195, -388, 2985, 1221, -10, -1846, 634, 634, 2103, -10, -2728, -964, -388, 195], [-720, -52, 224, 40, 215, 106, -378, -1192, 869, 2985, 47, -2022, -36, -36, 1927, 47, -964, -3080, 2757, -378], [817, 1138, 41, -544, -52, 138, 402, 1205, -1192, -388, 2161, -790, -13, -13, -790, -1788, -388, 2757, -2744, 402], [597, -633, 987, -93, -96, -49, 2261, 402, -378, 195, -567, -2066, -24, -24, 1883, -567, 195, -378, 402, -1688]]
theorem inv_241 : ∀ i j, ∑ l, M241 i l * N241 l j = if i = j then (3949 : ℤ) else 0 := by decide +kernel
theorem noGolden_241 : NoGolden c241.B := noGolden_of_inv c241.B M241 N241 3949 gold_241 inv_241 (by decide)

/-- `B² + B − 1` at level 251, entrywise. -/
def M251 : Fin 22 → Fin 22 → ℤ := mkMat 22 [[2, 3, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1], [0, 0, 4, 1, 0, 2, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 2, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], [1, 1, 0, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0], [0, 0, 2, 0, 0, 2, 0, 3, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 0, 1, 1, 0, 0, 1, 1, 0], [0, 0, 0, 0, 0, 3, 0, 6, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 1, 2, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0], [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 2, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0, 1], [0, 0, 2, 0, 0, 1, 0, 1, 2, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 0, 2, 0, 0], [0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0, 0, 2], [0, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0], [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 0, 2, 1, 0], [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1], [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1], [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 2, 0, 0, 2, 1, 0], [0, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 2, 0], [0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0, 0, 2]]
theorem gold_251 : ∀ i j, goldZ c251.B i j = M251 i j := by decide +kernel
def V251 : Fin 4 → Fin 22 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1]]
def P251 : Fin 4 → Fin 22 := ![18, 19, 20, 21]
def Lm251 : Fin 22 → Fin 22 → ℤ := mkMat 22 [[8341, 559887, -166872, 460029, 183984, 216720, 124881, -207231, -223995, 387198, -121332, 59673, -159270, 533553, -71229, -885669, 228048, -822375, 0, 0, 0, 0], [186629, -366863, 9898, 64205, -212797, -2125, 128819, 27850, -5986, 206402, -178345, 42392, -75813, -203117, 61629, -181416, -30199, 633178, 0, 0, 0, 0], [-55624, 9898, 122219, -31319, -34883, 231999, -125655, -56399, 38333, 136233, 280597, -46367, 141701, -311236, -181636, 46592, -173793, 113681, 0, 0, 0, 0], [153343, 64205, -31319, 58793, 1351, 193532, 465441, -132882, -23036, -372242, -185121, -56212, -463167, 272908, -142476, -119860, 458619, -37536, 0, 0, 0, 0], [61328, -212797, -34883, 1351, 324036, 128665, -30164, -65914, 57275, -233895, -98408, -39008, -11463, 48497, 689, 38925, 94717, 75390, 0, 0, 0, 0], [72240, -2125, 231999, 193532, 128665, -79609, 21063, -50393, -508356, -271020, -548308, 47177, -211432, 494008, 452965, -196695, 592170, -261540, 0, 0, 0, 0], [41627, 128819, -125655, 465441, -30164, 21063, -211741, -46499, -206945, -181909, -114556, 158277, 228084, 57528, 132876, 200526, -260770, -151661, 0, 0, 0, 0], [-69077, 27850, -56399, -132882, -65914, -50393, -46499, 295865, 329569, 176218, 340063, -105184, 164933, -371076, -197751, 147330, -401801, 119489, 0, 0, 0, 0], [-74665, -5986, 38333, -23036, 57275, -508356, -206945, 329569, -5557, 98041, 514919, 188527, 188660, -640873, 403685, 64357, -152090, -161517, 0, 0, 0, 0], [129066, 206402, 136233, -372242, -233895, -271020, -181909, 176218, 98041, -230639, 357641, -43166, 193456, -201082, -14832, 732937, -216550, -160318, 0, 0, 0, 0], [-40444, -178345, 280597, -185121, -98408, -548308, -114556, 340063, 514919, 357641, 302652, -329111, 303181, -66343, -89313, 181617, -680431, 154051, 0, 0, 0, 0], [19891, 42392, -46367, -56212, -39008, 47177, 158277, -105184, 188527, -43166, -329111, 143955, -86307, 345618, -175641, 40454, -57633, 56679, 0, 0, 0, 0], [-106180, -151626, 283402, -926334, -22926, -422864, 456168, 329866, 377320, 386912, 606362, -172614, 202729, -537990, -70, 46020, -372772, 128938, 0, 0, 0, 0], [177851, -203117, -311236, 272908, 48497, 494008, 57528, -371076, -640873, -201082, -66343, 345618, -268995, 398814, 3252, -334349, 691929, 11007, 0, 0, 0, 0], [-23743, 61629, -181636, -142476, 689, 452965, 132876, -197751, 403685, -14832, -89313, -175641, -35, 3252, 222984, 152111, -265647, -130435, 0, 0, 0, 0], [-295223, -181416, 46592, -119860, 38925, -196695, 200526, 147330, 64357, 732937, 181617, 40454, 23010, -334349, 152111, 16184, -470082, 162264, 0, 0, 0, 0], [76016, -30199, -173793, 458619, 94717, 592170, -260770, -401801, -152090, -216550, -680431, -57633, -186386, 691929, -265647, -470082, 1080698, 109915, 0, 0, 0, 0], [-274125, 633178, 113681, -37536, 75390, -261540, -151661, 119489, -161517, -160318, 154051, 56679, 64469, 11007, -130435, 162264, 109915, -114309, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def Lp251 : Fin 22 → Fin 4 → ℤ := mkRect 22 4 [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, -1147751], [0, 0, -1147751, 0], [0, -1147751, 0, 0], [-1147751, 0, 0, 0], [1147751, 0, 0, 0], [0, 1147751, 0, 0], [0, 0, 1147751, 0], [0, 0, 0, 1147751]]
theorem ker_251 : ∀ t i, ∑ j, M251 i j * V251 t j = 0 := by decide +kernel
theorem pattern_251 : ∀ s t, (V251 s (P251 t) = 0 ↔ s ≠ t) := by decide +kernel
theorem left_251 : ∀ i j, ∑ l, Lm251 i l * M251 l j + ∑ t, Lp251 i t * (if j = P251 t then 1 else 0) = if i = j then (1147751 : ℤ) else 0 := by decide +kernel
theorem goldenSector_251 : GoldenSectorSpan c251.B V251 := goldenSectorSpan_of_cert c251.B M251 V251 P251 Lm251 Lp251 1147751 gold_251 ker_251 pattern_251 left_251 (by decide)

/-- `B² + B − 1` at level 257, entrywise. -/
def M257 : Fin 22 → Fin 22 → ℤ := mkMat 22 [[2, 3, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0], [1, 4, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1], [0, 0, 2, 2, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0], [0, 0, 2, 2, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 0], [0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 3, 2, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 0, 1, 0, 1, 1], [1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1], [0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 2, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, 1], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 2, 1, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 1, 0, 0, 1, 1, 2], [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 2, 2, 0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 0, 2, 2, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 2, 1, 0, 1, 0, 1], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 2, 0, 1, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0], [0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 2, 0, 1], [1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 2, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 2, 0, 0, 1, 0, 0, 1, 1, 2]]
theorem gold_257 : ∀ i j, goldZ c257.B i j = M257 i j := by decide +kernel
def N257 : Fin 22 → Fin 22 → ℤ := mkMat 22 [[6994, -1524, -2844, -5154, 3756, 12534, -798, -402, -6177, -1491, 7386, 225, -13932, 5142, 2997, 2997, 5142, -13932, 225, 7386, -1491, -6177], [-508, 6000, 4328, 1402, 3206, 1050, -666, 1732, -842, -2492, -1678, -3163, -1183, 2117, -600, -600, 2117, -1183, -3163, -1678, -2492, -842], [-948, 4328, -1480, 7320, 8596, 3602, -3856, 5472, -974, -1216, -3878, -5044, -6650, 3316, 3360, 3360, 3316, -6650, -5044, -3878, -1216, -974], [-1718, 1402, 7320, -3658, -3306, -1414, 2414, -2206, -1205, 1017, 1754, -39, 3932, -512, -3933, -3933, -512, 3932, -39, 1754, 1017, -1205], [1252, 3206, 8596, -3306, 610, 324, 2612, -3746, -5055, -2855, -2360, -380, 1721, 6803, -2217, -2217, 6803, 1721, -380, -2360, -2855, -5055], [4178, 1050, 3602, -1414, 324, 6110, -2250, 4570, -3229, -4703, 2788, -435, -7200, 5230, -105, -105, 5230, -7200, -435, 2788, -4703, -3229], [-266, -666, -3856, 2414, 2612, -2250, -1282, 4416, 1127, 599, -468, 5, -2206, -1150, 1963, 1963, -1150, -2206, 5, -468, 599, 1127], [-134, 1732, 5472, -2206, -3746, 4570, 4416, -6188, -1678, -732, 192, -853, 3701, 1809, -3966, -3966, 1809, 3701, -853, 192, -732, -1678], [-2059, -842, -974, -1205, -5055, -3229, 1127, -1678, 115, 2480, 49, -193, 6451, -3020, -864, -864, 1721, 1710, 4548, 49, 2480, 115], [-497, -2492, -1216, 1017, -2855, -4703, 599, -732, 2480, 1743, -1623, 3877, 7606, -5143, -699, -699, -402, 2865, -864, -1623, 1743, 2480], [2462, -1678, -3878, 1754, -2360, 2788, -468, 192, 49, -1623, 3690, 1237, -3394, -50, 5857, -3625, -50, -3394, 1237, 3690, -1623, 49], [75, -3163, -5044, -39, -380, -435, 5, -853, -193, 3877, 1237, 159, 16, -3383, 3635, -1106, -3383, 16, 4900, 1237, -864, 4548], [-4644, -1183, -6650, 3932, 1721, -7200, -2206, 3701, 6451, 7606, -3394, 16, 8112, -3680, -1304, 3437, -8421, 3371, 16, -3394, 2865, 1710], [1714, 2117, 3316, -512, 6803, 5230, -1150, 1809, -3020, -5143, -50, -3383, -3680, 566, 3107, -1634, 5307, -8421, -3383, -50, -402, 1721], [999, -600, 3360, -3933, -2217, -105, 1963, -3966, -864, -699, 5857, 3635, -1304, 3107, -4681, 4801, -1634, 3437, -1106, -3625, -699, -864], [999, -600, 3360, -3933, -2217, -105, 1963, -3966, -864, -699, -3625, -1106, 3437, -1634, 4801, -4681, 3107, -1304, 3635, 5857, -699, -864], [1714, 2117, 3316, -512, 6803, 5230, -1150, 1809, 1721, -402, -50, -3383, -8421, 5307, -1634, 3107, 566, -3680, -3383, -50, -5143, -3020], [-4644, -1183, -6650, 3932, 1721, -7200, -2206, 3701, 1710, 2865, -3394, 16, 3371, -8421, 3437, -1304, -3680, 8112, 16, -3394, 7606, 6451], [75, -3163, -5044, -39, -380, -435, 5, -853, 4548, -864, 1237, 4900, 16, -3383, -1106, 3635, -3383, 16, 159, 1237, 3877, -193], [2462, -1678, -3878, 1754, -2360, 2788, -468, 192, 49, -1623, 3690, 1237, -3394, -50, -3625, 5857, -50, -3394, 1237, 3690, -1623, 49], [-497, -2492, -1216, 1017, -2855, -4703, 599, -732, 2480, 1743, -1623, -864, 2865, -402, -699, -699, -5143, 7606, 3877, -1623, 1743, 2480], [-2059, -842, -974, -1205, -5055, -3229, 1127, -1678, 115, 2480, 49, 4548, 1710, 1721, -864, -864, -3020, 6451, -193, 49, 2480, 115]]
theorem inv_257 : ∀ i j, ∑ l, M257 i l * N257 l j = if i = j then (9482 : ℤ) else 0 := by decide +kernel
theorem noGolden_257 : NoGolden c257.B := noGolden_of_inv c257.B M257 N257 9482 gold_257 inv_257 (by decide)

/-- `B² + B − 1` at level 263, entrywise. -/
def M263 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[2, 3, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 3, 0, 0, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 1, 1, 0, 0, 2, 0], [1, 1, 0, 1, 4, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1], [1, 1, 0, 0, 1, 0, 2, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 2, 3, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 1, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 1, 0, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, 0, 0, 2, 3, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 2, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 2, 0, 2, 0, 0, 2, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 2], [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 1, 1, 0, 2, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 2, 0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 2, 1, 1, 0], [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 0, 1, 1, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 2, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 2, 0, 1, 2, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 2, 1, 1], [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 0, 1, 2, 0], [0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 1, 0, 2]]
theorem gold_263 : ∀ i j, goldZ c263.B i j = M263 i j := by decide +kernel
def N263 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[-27532, -18576, -40389, -64644, 57027, -23559, 158964, -71211, -142656, -8313, 32160, -7389, -34515, 22905, 19869, 24456, 25182, 9375, 9375, 25182, 24456, 19869, 22905], [-6192, 71558, 75628, -61982, -5002, 17141, -54172, -12086, 128736, 62967, -60251, -33470, 62472, -53336, 39834, 13566, -52038, -34229, -34229, -52038, 13566, 39834, -53336], [-13463, 75628, -70518, -73015, 16206, 59040, -64908, 30506, 41550, 24005, 50409, -34196, -23625, -283, 28262, -31886, 13896, -12328, -12328, 13896, -31886, 28262, -283], [-21548, -61982, -73015, 19165, 7054, -3341, 98024, -9138, -134648, -20611, 13878, 125007, -82750, 79599, 7857, -72520, 62230, 1257, 1257, 62230, -72520, 7857, 79599], [19009, -5002, 16206, 7054, 19264, 13841, -52280, 17746, 68258, 3325, -2743, -27508, -6949, -31765, -11800, 2907, -11151, 23169, 23169, -11151, 2907, -11800, -31765], [-7853, 17141, 59040, -3341, 13841, -10975, -15276, 8627, -22118, -40906, -20112, -16838, 29021, -514, -18587, 19550, -22547, 33443, 33443, -22547, 19550, -18587, -514], [52988, -54172, -64908, 98024, -52280, -15276, 476, 41814, -101890, -60750, 41554, 65904, -32513, 69831, -41280, -32777, 46401, 4810, 4810, 46401, -32777, -41280, 69831], [-23737, -12086, 30506, -9138, 17746, 8627, 41814, -14836, 6867, -39663, -2985, -12394, 51340, -23306, 9111, 17383, -12031, -5717, -5717, -12031, 17383, 9111, -23306], [-47552, 128736, 41550, -134648, 68258, -22118, -101890, 6867, 65013, 64232, -17626, -94454, 90225, -9765, 64243, 39075, -65271, -45108, -45108, -65271, 39075, 64243, -9765], [-2771, 62967, 24005, -20611, 3325, -40906, -60750, -39663, 64232, -20996, -5284, -11162, 106857, -14121, -5761, 12554, -20391, 4568, 4568, -20391, 12554, -5761, -14121], [21440, -120502, 100818, 27756, -5486, -40224, 83108, -5970, -35252, -10568, -19067, 8484, -22096, -17630, 1114, 34686, -31688, 28768, 28768, -31688, 34686, 1114, -17630], [-2463, -33470, -34196, 125007, -27508, -16838, 65904, -12394, -94454, -11162, 4242, 66828, -26463, 41132, -52434, -811, 40131, -23064, -23064, 40131, -811, -52434, 41132], [-11505, 62472, -23625, -82750, -6949, 29021, -32513, 51340, 90225, 106857, -11048, -26463, -57725, -45581, 26425, -5002, -28410, 15370, 15370, -28410, -5002, 26425, -45581], [7635, -53336, -283, 79599, -31765, -514, 69831, -23306, -9765, -14121, -8815, 41132, -45581, -130105, -108292, -22107, 31474, -54557, 87794, 31474, -22107, 34059, 154597], [6623, 39834, 28262, 7857, -11800, -18587, -41280, 9111, 64243, -5761, 557, -52434, 26425, -108292, -76953, 103150, -25033, 15898, 15898, -25033, -39201, 65398, 34059], [8152, 13566, -31886, -72520, 2907, 19550, -32777, 17383, 39075, 12554, 17343, -811, -5002, -22107, 103150, -59793, -80462, 740, 740, 61889, 82558, -39201, -22107], [8394, -52038, 13896, 62230, -11151, -22547, 46401, -12031, -65271, -20391, -15844, 40131, -28410, 31474, -25033, -80462, -32909, -635, -635, 109442, 61889, -25033, 31474], [3125, -34229, -12328, 1257, 23169, 33443, 4810, -5717, -45108, 4568, 14384, -23064, 15370, -54557, 15898, 740, -635, -15991, -15991, -635, 740, 15898, 87794], [3125, -34229, -12328, 1257, 23169, 33443, 4810, -5717, -45108, 4568, 14384, -23064, 15370, 87794, 15898, 740, -635, -15991, -15991, -635, 740, 15898, -54557], [8394, -52038, 13896, 62230, -11151, -22547, 46401, -12031, -65271, -20391, -15844, 40131, -28410, 31474, -25033, 61889, 109442, -635, -635, -32909, -80462, -25033, 31474], [8152, 13566, -31886, -72520, 2907, 19550, -32777, 17383, 39075, 12554, 17343, -811, -5002, -22107, -39201, 82558, 61889, 740, 740, -80462, -59793, 103150, -22107], [6623, 39834, 28262, 7857, -11800, -18587, -41280, 9111, 64243, -5761, 557, -52434, 26425, 34059, 65398, -39201, -25033, 15898, 15898, -25033, 103150, -76953, -108292], [7635, -53336, -283, 79599, -31765, -514, 69831, -23306, -9765, -14121, -8815, 41132, -45581, 154597, 34059, -22107, 31474, 87794, -54557, 31474, -22107, -108292, -130105]]
theorem inv_263 : ∀ i j, ∑ l, M263 i l * N263 l j = if i = j then (142351 : ℤ) else 0 := by decide +kernel
theorem noGolden_263 : NoGolden c263.B := noGolden_of_inv c263.B M263 N263 142351 gold_263 inv_263 (by decide)

/-- `B² + B − 1` at level 269, entrywise. -/
def M269 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[2, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3], [0, 2, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], [0, 2, 4, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 0, 0, 1, 0, 0, 0, 2, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], [0, 1, 2, 0, 0, 4, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 2, 0, 1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0], [0, 0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 1, 0, 0, 2, 1, 0, 0, 1, 2, 0, 0, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1], [0, 0, 0, 2, 3, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1], [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 1, 0, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0], [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 2, 0, 0, 2, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 1, 1, 0], [0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 1, 0, 0, 2, 2, 0, 0, 1, 0, 1], [0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 2, 1, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 2, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 1], [0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 2, 1, 0], [0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0], [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 2]]
theorem gold_269 : ∀ i j, goldZ c269.B i j = M269 i j := by decide +kernel
def N269 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[6385000, -2365950, -101160, 6367500, 4242300, -3412710, 12617370, 8054790, 11357760, 4191975, -5157090, -6880185, 54765, -8498670, -2582595, -4991265, 1953585, 1953585, -4991265, -2582595, -8498670, 54765, -6880185], [-788650, -1248900, 1019960, -488140, -108310, 513135, 300890, -1108870, -1453610, -1101060, 270090, 1339180, -312910, 1585195, 460720, -80205, -749720, -749720, -80205, 460720, 1585195, -312910, 1339180], [-33720, 1019960, 202990, -118870, -214350, -84990, -645440, -544185, 49650, 409790, 282080, -171175, 1195, -536210, -61615, 219930, 531945, 531945, 219930, -61615, -536210, 1195, -171175], [2122500, -488140, -118870, 406820, 287030, -996560, 2925655, 1787540, 2241180, 878280, -27020, -2561640, 568520, -2388885, 10215, -820560, 828670, 828670, -820560, 10215, -2388885, 568520, -2561640], [1414100, -108310, -214350, 287030, 956600, -776780, 2039550, 1406940, 2646200, 1109170, -348495, -1968685, 415125, -1743625, -627180, -746255, 610320, 610320, -746255, -627180, -1743625, 415125, -1968685], [-1137570, 513135, -84990, -996560, -776780, 784450, -2336910, -142960, -2033640, -856090, 1016550, 1565615, 3285, 1513255, 339665, 805515, -1056125, -1056125, 805515, 339665, 1513255, 3285, 1565615], [4205790, 300890, -645440, 2925655, 2039550, -2336910, 4895700, 4557340, 6437130, 2159010, -2961820, -5285295, 611475, -3994170, -1347240, -1675920, 1048230, 1048230, -1675920, -1347240, -3994170, 611475, -5285295], [2684930, -1108870, -544185, 1787540, 1406940, -142960, 4557340, 1552800, 3993700, 1268670, -1807590, -3319265, -168260, -2664545, -580925, -1509435, 1563800, 1563800, -1509435, -580925, -2664545, -168260, -3319265], [3785920, -1453610, 49650, 2241180, 2646200, -2033640, 6437130, 3993700, 5967265, 2064190, -3900560, -4818015, 750735, -4767085, -222160, -2087760, 1391100, 1391100, -2087760, -222160, -4767085, 750735, -4818015], [1397325, -1101060, 409790, 878280, 1109170, -856090, 2159010, 1268670, 2064190, 1798210, -1913410, -2296430, 584250, -1623945, -171230, -457395, 503235, 503235, -457395, -171230, -1623945, 584250, -2296430], [-1719030, 270090, 282080, -27020, -348495, 1016550, -2961820, -1807590, -3900560, -1913410, 161080, 2675735, -642635, 2544010, 1185620, 803865, -947005, -947005, 803865, 1185620, 2544010, -642635, 2675735], [-2293395, 1339180, -171175, -2561640, -1968685, 1565615, -5285295, -3319265, -4818015, -2296430, 2675735, 2801289, -950701, 3965023, 1586801, 2212613, 57669, -1863294, 1572292, 306159, 3324702, 329941, 4081931], [18255, -312910, 1195, 568520, 415125, 3285, 611475, -168260, 750735, 584250, -642635, -950701, -323371, -298192, 373171, 38738, -248956, 1031686, -601583, -907471, -938513, 957271, 329941], [-2832890, 1585195, -536210, -2388885, -1743625, 1513255, -3994170, -2664545, -4767085, -1623945, 2544010, 3965023, -298192, 3447231, 725292, 2055181, -373597, -1013918, 774539, 1365613, 2166589, -938513, 3324702], [-860865, 460720, -61615, 10215, -627180, 339665, -1347240, -580925, -222160, -171230, 1185620, 1586801, 373171, 725292, -998496, 1383752, -1347174, 573789, -1177532, 282146, 1365613, -907471, 306159], [-1663755, -80205, 219930, -820560, -746255, 805515, -1675920, -1509435, -2087760, -457395, 803865, 2212613, 38738, 2055181, 1383752, 72486, -90292, -730613, 1993449, -1177532, 774539, -601583, 1572292], [651195, -749720, 531945, 828670, 610320, -1056125, 1048230, 1563800, 1391100, 503235, -947005, 57669, -248956, -373597, -1347174, -90292, -680266, 600376, -730613, 573789, -1013918, 1031686, -1863294], [651195, -749720, 531945, 828670, 610320, -1056125, 1048230, 1563800, 1391100, 503235, -947005, -1863294, 1031686, -1013918, 573789, -730613, 600376, -680266, -90292, -1347174, -373597, -248956, 57669], [-1663755, -80205, 219930, -820560, -746255, 805515, -1675920, -1509435, -2087760, -457395, 803865, 1572292, -601583, 774539, -1177532, 1993449, -730613, -90292, 72486, 1383752, 2055181, 38738, 2212613], [-860865, 460720, -61615, 10215, -627180, 339665, -1347240, -580925, -222160, -171230, 1185620, 306159, -907471, 1365613, 282146, -1177532, 573789, -1347174, 1383752, -998496, 725292, 373171, 1586801], [-2832890, 1585195, -536210, -2388885, -1743625, 1513255, -3994170, -2664545, -4767085, -1623945, 2544010, 3324702, -938513, 2166589, 1365613, 774539, -1013918, -373597, 2055181, 725292, 3447231, -298192, 3965023], [18255, -312910, 1195, 568520, 415125, 3285, 611475, -168260, 750735, 584250, -642635, 329941, 957271, -938513, -907471, -601583, 1031686, -248956, 38738, 373171, -298192, -323371, -950701], [-2293395, 1339180, -171175, -2561640, -1968685, 1565615, -5285295, -3319265, -4818015, -2296430, 2675735, 4081931, 329941, 3324702, 306159, 1572292, -1863294, 57669, 2212613, 1586801, 3965023, -950701, 2801289]]
theorem inv_269 : ∀ i j, ∑ l, M269 i l * N269 l j = if i = j then (3201605 : ℤ) else 0 := by decide +kernel
theorem noGolden_269 : NoGolden c269.B := noGolden_of_inv c269.B M269 N269 3201605 gold_269 inv_269 (by decide)

/-- `B² + B − 1` at level 271, entrywise. -/
def M271 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[2, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0], [0, 2, 1, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 1, 2, 0, 0, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 2, 0, 0, 0], [0, 0, 0, 2, 3, 0, 0, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], [1, 2, 2, 0, 0, 0, 3, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 6, 1, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 1, 1, 1, 1, 0, 1, 2, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 1, 2, 1, 0, 0, 1, 3, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0], [1, 0, 1, 0, 0, 1, 1, 3, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 0, 1, 0, 1, 1, 1], [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 1, 1, 2, 1, 1, 0, 1], [1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 1, 1, 0, 2, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 1, 1, 0, 2, 1, 1], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 1, 1, 1, 1, 0, 0], [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0, 1, 1, 0, 2, 0, 1, 0, 2], [1, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 2, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 1, 1, 0, 2, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1], [0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 2, 0, 0, 1, 2]]
theorem gold_271 : ∀ i j, goldZ c271.B i j = M271 i j := by decide +kernel
def N271 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[36925, -1729, -1432, -6976, 18072, -3698, -9869, -904, 988, -24114, 1956, 17488, -1476, 207, 3892, -14764, -7317, -7317, -14764, 3892, 207, -1476, 17488], [-1729, 21250, 54107, -55959, -3202, 1285, -16843, 28642, 29335, 18115, -85098, 2968, -6679, 24660, 34450, -14247, -33464, -33464, -14247, 34450, 24660, -6679, 2968], [-1432, 54107, 193730, -205944, -45574, -71480, -88442, 54822, 118402, 112132, -213688, 16564, -7614, 28686, 109305, -15259, -82359, -82359, -15259, 109305, 28686, -7614, 16564], [-6976, -55959, -205944, 212947, 48542, 67351, 106049, -66101, -92457, -133058, 231669, -4952, -9517, -46466, -107252, 22988, 94807, 94807, 22988, -107252, -46466, -9517, -4952], [36144, -6404, -91148, 97084, 32713, 13440, 32162, -9528, -46114, -45520, 64810, 7544, -1168, -16832, -61756, -3500, 39532, 39532, -3500, -61756, -16832, -1168, 7544], [-3698, 1285, -71480, 67351, 6720, 19138, 21239, -26633, -25621, -30945, 85633, -3291, -2631, -8483, -40273, 1065, 34758, 34758, 1065, -40273, -8483, -2631, -3291], [-9869, -16843, -88442, 106049, 16081, 21239, 50730, -35070, -56740, -48776, 118534, -14797, 3892, -14709, -53539, 15640, 37706, 37706, 15640, -53539, -14709, 3892, -14797], [-904, 28642, 54822, -66101, -4764, -26633, -35070, 30391, 25111, 27641, -68070, 2022, 3628, 16487, 35913, -10606, -27337, -27337, -10606, 35913, 16487, 3628, 2022], [988, 29335, 118402, -92457, -23057, -25621, -56740, 25111, 82784, 39422, -117284, -1696, -4479, 35682, 63270, -8450, -72129, -72129, -8450, 63270, 35682, -4479, -1696], [-24114, 18115, 112132, -133058, -22760, -30945, -48776, 27641, 39422, 80958, -105800, -2334, 7874, 18016, 68308, -4644, -40988, -40988, -4644, 68308, 18016, 7874, -2334], [1956, -85098, -213688, 231669, 32405, 85633, 118534, -68070, -117284, -105800, 246464, -9000, -3225, -54430, -129351, 29115, 106170, 106170, 29115, -129351, -54430, -3225, -9000], [17488, 2968, 16564, -4952, 3772, -3291, -14797, 2022, -1696, -2334, -9000, 37453, 27454, -11640, -23608, 6301, -7658, -7658, 6301, 34461, -11640, -30615, -20616], [-1476, -6679, -7614, -9517, -584, -2631, 3892, 3628, -4479, 7874, -3225, 27454, 39840, -4171, -717, -30164, -19197, 38872, 27905, -717, -4171, -18229, -30615], [207, 24660, 28686, -46466, -8416, -8483, -14709, 16487, 35682, 18016, -54430, -11640, -4171, 18643, -2378, 2814, -25280, -25280, 2814, 55691, 18643, -4171, -11640], [3892, 34450, 109305, -107252, -30878, -40273, -53539, 35913, 63270, 68308, -129351, -23608, -717, -2378, 66097, -11893, -59853, -59853, -11893, 66097, 55691, -717, 34461], [-14764, -14247, -15259, 22988, -1750, 1065, 15640, -10606, -8450, -4644, 29115, 6301, -30164, 2814, -11893, -2092, 9095, 9095, -2092, -11893, 2814, 27905, 6301], [-7317, -33464, -82359, 94807, 19766, 34758, 37706, -27337, -72129, -40988, 106170, -7658, -19197, -25280, -59853, 9095, 90726, 32657, 9095, -59853, -25280, 38872, -7658], [-7317, -33464, -82359, 94807, 19766, 34758, 37706, -27337, -72129, -40988, 106170, -7658, 38872, -25280, -59853, 9095, 32657, 90726, 9095, -59853, -25280, -19197, -7658], [-14764, -14247, -15259, 22988, -1750, 1065, 15640, -10606, -8450, -4644, 29115, 6301, 27905, 2814, -11893, -2092, 9095, 9095, -2092, -11893, 2814, -30164, 6301], [3892, 34450, 109305, -107252, -30878, -40273, -53539, 35913, 63270, 68308, -129351, 34461, -717, 55691, 66097, -11893, -59853, -59853, -11893, 66097, -2378, -717, -23608], [207, 24660, 28686, -46466, -8416, -8483, -14709, 16487, 35682, 18016, -54430, -11640, -4171, 18643, 55691, 2814, -25280, -25280, 2814, -2378, 18643, -4171, -11640], [-1476, -6679, -7614, -9517, -584, -2631, 3892, 3628, -4479, 7874, -3225, -30615, -18229, -4171, -717, 27905, 38872, -19197, -30164, -717, -4171, 39840, 27454], [17488, 2968, 16564, -4952, 3772, -3291, -14797, 2022, -1696, -2334, -9000, -20616, -30615, -11640, 34461, 6301, -7658, -7658, 6301, -23608, -11640, 27454, 37453]]
theorem inv_271 : ∀ i j, ∑ l, M271 i l * N271 l j = if i = j then (58069 : ℤ) else 0 := by decide +kernel
theorem noGolden_271 : NoGolden c271.B := noGolden_of_inv c271.B M271 N271 58069 gold_271 inv_271 (by decide)

/-- `B² + B − 1` at level 277, entrywise. -/
def M277 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[2, 1, 0, 0, 0, 1, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 1, 0, 0], [1, 2, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0], [0, 0, 3, 0, 1, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 1, 0], [0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2], [0, 0, 1, 1, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 2], [1, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0], [0, 1, 0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0], [1, 0, 0, 0, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0], [0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 2, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 2, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1], [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 2, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 2, 0, 1, 1, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 2, 1, 0, 0, 1, 1, 0, 0], [0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0], [2, 1, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 2, 0, 0, 1, 0], [0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0], [1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0], [0, 0, 1, 2, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 2, 1], [0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4]]
theorem gold_277 : ∀ i j, goldZ c277.B i j = M277 i j := by decide +kernel
def N277 : Fin 23 → Fin 23 → ℤ := mkMat 23 [[-13338, -27561, 11808, 4185, 225, 43818, -6936, 29463, 11115, -21555, -13767, -27594, 1809, 1809, -27594, -13767, -21555, 11115, 29463, -6936, 43818, 225, 4185], [-27561, -17232, 35106, 15570, -21225, -20829, 43323, -34524, 45765, -18420, 31146, -23238, -6507, -6507, -23238, 31146, -18420, 45765, -34524, 43323, -20829, -21225, 15570], [11808, 35106, -22083, -24195, 45765, 5142, -10104, -14823, -9840, 20190, -26208, -9906, 17781, 17781, -9906, -26208, 20190, -9840, -14823, -10104, 5142, 45765, -24195], [4185, 15570, -24195, 44005, 19035, 2865, -63355, -7860, 19310, -27110, 46315, 32840, 10785, 10785, -12755, -44875, 18485, -26285, -7860, 27835, 2865, 19035, -47185], [225, -21225, 45765, 19035, 3965, -7200, 7870, -4835, 22610, 12270, 20630, -26670, -53840, -8245, -26670, -24965, 12270, -22985, 40760, 53465, -7200, -41630, 19035], [43818, -20829, 5142, 2865, -7200, 75102, 3096, -12678, 54675, 5835, 2832, 7584, -3174, -3174, 7584, 2832, 5835, -82110, -12678, 3096, -61683, -7200, 2865], [-6936, 43323, -10104, -63355, 7870, 3096, 50418, 39011, 5780, 12050, -7959, -5858, -47977, 43213, 39737, -7959, -33545, -39815, -6584, -86367, 3096, 53465, 27835], [29463, -34524, -14823, -7860, -4835, -12678, 39011, 95177, 43840, -10995, 63607, -14361, 30431, -15164, -14361, -27583, -10995, -47350, -87203, -6584, -12678, 40760, -7860], [11115, 45765, -9840, 19310, 22610, 54675, 5780, 43840, 59130, 40760, 34270, 68590, -24305, 21290, -22600, -56920, -4835, -77655, -47350, -39815, -82110, -22985, -26285], [-21555, -18420, 20190, -27110, 12270, 5835, 12050, -10995, 40760, 46480, -6650, -34810, -21720, -21720, 56380, 38945, -44710, -4835, -10995, -33545, 5835, 12270, 18485], [-13767, 31146, -26208, 46315, 20630, 2832, -7959, 63607, 34270, -6650, 60582, 12314, 58261, -32929, -33281, -76203, 38945, -56920, -27583, -7959, 2832, -24965, -44875], [-27594, -23238, -9906, 32840, -26670, 7584, -5858, -14361, 68590, -34810, 12314, 49978, 15372, 15372, -41212, -33281, 56380, -22600, -14361, 39737, 7584, -26670, -12755], [1809, -6507, 17781, 10785, -53840, -3174, -47977, 30431, -24305, -21720, 58261, 15372, 35843, -9752, 15372, -32929, -21720, 21290, -15164, 43213, -3174, -8245, 10785], [1809, -6507, 17781, 10785, -8245, -3174, 43213, -15164, 21290, -21720, -32929, 15372, -9752, 35843, 15372, 58261, -21720, -24305, 30431, -47977, -3174, -53840, 10785], [-27594, -23238, -9906, -12755, -26670, 7584, 39737, -14361, -22600, 56380, -33281, -41212, 15372, 15372, 49978, 12314, -34810, 68590, -14361, -5858, 7584, -26670, 32840], [-13767, 31146, -26208, -44875, -24965, 2832, -7959, -27583, -56920, 38945, -76203, -33281, -32929, 58261, 12314, 60582, -6650, 34270, 63607, -7959, 2832, 20630, 46315], [-21555, -18420, 20190, 18485, 12270, 5835, -33545, -10995, -4835, -44710, 38945, 56380, -21720, -21720, -34810, -6650, 46480, 40760, -10995, 12050, 5835, 12270, -27110], [11115, 45765, -9840, -26285, -22985, -82110, -39815, -47350, -77655, -4835, -56920, -22600, 21290, -24305, 68590, 34270, 40760, 59130, 43840, 5780, 54675, 22610, 19310], [29463, -34524, -14823, -7860, 40760, -12678, -6584, -87203, -47350, -10995, -27583, -14361, -15164, 30431, -14361, 63607, -10995, 43840, 95177, 39011, -12678, -4835, -7860], [-6936, 43323, -10104, 27835, 53465, 3096, -86367, -6584, -39815, -33545, -7959, 39737, 43213, -47977, -5858, -7959, 12050, 5780, 39011, 50418, 3096, 7870, -63355], [43818, -20829, 5142, 2865, -7200, -61683, 3096, -12678, -82110, 5835, 2832, 7584, -3174, -3174, 7584, 2832, 5835, 54675, -12678, 3096, 75102, -7200, 2865], [225, -21225, 45765, 19035, -41630, -7200, 53465, 40760, -22985, 12270, -24965, -26670, -8245, -53840, -26670, 20630, 12270, 22610, -4835, 7870, -7200, 3965, 19035], [4185, 15570, -24195, -47185, 19035, 2865, 27835, -7860, -26285, 18485, -44875, -12755, 10785, 10785, 32840, 46315, -27110, 19310, -7860, -63355, 2865, 19035, 44005]]
theorem inv_277 : ∀ i j, ∑ l, M277 i l * N277 l j = if i = j then (136785 : ℤ) else 0 := by decide +kernel
theorem noGolden_277 : NoGolden c277.B := noGolden_of_inv c277.B M277 N277 136785 gold_277 inv_277 (by decide)

/-- `B² + B − 1` at level 281, entrywise. -/
def M281 : Fin 24 → Fin 24 → ℤ := mkMat 24 [[2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 3, 0, 0, 0, 0, 0], [0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0], [1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [0, 1, 0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1], [0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1], [0, 0, 0, 0, 2, 1, 2, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1], [0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1], [0, 2, 0, 2, 0, 0, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2], [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0], [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 0, 0, 0, 1], [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 2, 1, 1, 1, 1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 2, 1, 1, 1, 0, 1, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 0, 0, 1, 1, 0], [1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 2, 0, 0, 0, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 2, 0, 0, 0, 0], [0, 2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0], [0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 0], [0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 2, 0], [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2]]
theorem gold_281 : ∀ i j, goldZ c281.B i j = M281 i j := by decide +kernel
def N281 : Fin 24 → Fin 24 → ℤ := mkMat 24 [[-588796, 932154, 963801, -517404, 507378, -605052, 233412, 1123290, -876972, -33426, 69039, 402240, 538200, -521133, -909543, 251331, -386196, -386196, 251331, -909543, -521133, 538200, 402240, 69039], [310718, -604392, -519890, 264795, -239126, 266016, -114584, -694064, 511690, 115140, -33877, -201770, -324607, 351530, 456349, -50773, 168127, 168127, -50773, 456349, 351530, -324607, -201770, -33877], [321267, -519890, -421242, 288434, -246298, 345964, -155658, -617504, 527926, 29494, -56251, -195995, -286976, 271087, 481220, -110646, 134445, 134445, -110646, 481220, 271087, -286976, -195995, -56251], [-172468, 264795, 288434, -90516, 152034, -181288, 137162, 354852, -295842, -19984, 29142, 84043, 141320, -141798, -311737, 28251, -34680, -34680, 28251, -311737, -141798, 141320, 84043, 29142], [169126, -239126, -246298, 152034, -154910, 85748, 16822, -331240, 283825, 784, -26353, -129577, -84180, 145951, 251144, -45977, 33740, 33740, -45977, 251144, 145951, -84180, -129577, -26353], [-201684, 266016, 345964, -181288, 85748, -200890, 108441, 378370, -397438, 19616, 77553, 141848, 240122, -168418, -313145, 28702, -104959, -104959, 28702, -313145, -168418, 240122, 141848, 77553], [77804, -114584, -155658, 137162, 16822, 108441, -24010, -243372, 31518, -4210, 762, -10887, -116861, 30550, 107528, 25, 87057, 87057, 25, 107528, 30550, -116861, -10887, 762], [374430, -694064, -617504, 354852, -331240, 378370, -243372, -724468, 670596, 25303, -83762, -181651, -327764, 336493, 650840, -65678, 88201, 88201, -65678, 650840, 336493, -327764, -181651, -83762], [-292324, 511690, 527926, -295842, 283825, -397438, 31518, 670596, -503808, -38508, 90269, 267237, 320422, -296249, -474130, 28361, -171597, -171597, 28361, -474130, -296249, 320422, 267237, 90269], [-11142, 115140, 29494, -19984, 784, 19616, -4210, 25303, -38508, 29340, 5668, 10002, 39064, -72245, -22052, -3605, -16618, -16618, -3605, -22052, -72245, 39064, 10002, 5668], [23013, -33877, -56251, 29142, -26353, 77553, 762, -83762, 90269, 5668, -133042, -59859, -66217, -107687, 35280, 149548, 37590, 37590, -139323, 35280, 181184, -66217, -59859, 155829], [134080, -201770, -195995, 84043, -129577, 141848, -10887, -181651, 267237, 10002, -59859, 85286, -121844, -184423, 332984, 108353, 38404, 38404, -180518, 44113, 393319, -121844, -203585, -59859], [179400, -324607, -286976, 141320, -84180, 240122, -116861, -327764, 320422, 39064, -66217, -121844, -161994, 23928, 269041, -35912, 71723, 71723, -35912, 269041, 312799, -161994, -121844, -66217], [-173711, 351530, 271087, -141798, 145951, -168418, 30550, 336493, -296249, -72245, -107687, -184423, 23928, 132454, -377924, -106268, 58149, -230722, 182603, -89053, -445288, 312799, 393319, 181184], [-303181, 456349, 481220, -311737, 251144, -313145, 107528, 650840, -474130, -22052, 35280, 332984, 269041, -377924, -425928, 62571, -288747, 124, 62571, -425928, -89053, 269041, 44113, 35280], [83777, -50773, -110646, 28251, -45977, 28702, 25, -65678, 28361, -3605, 149548, 108353, -35912, -106268, 62571, -28454, -82926, 205945, -28454, 62571, 182603, -35912, -180518, -139323], [-128732, 168127, 134445, -34680, 33740, -104959, 87057, 88201, -171597, -16618, 37590, 38404, 71723, 58149, -288747, -82926, 7010, 7010, 205945, 124, -230722, 71723, 38404, 37590], [-128732, 168127, 134445, -34680, 33740, -104959, 87057, 88201, -171597, -16618, 37590, 38404, 71723, -230722, 124, 205945, 7010, 7010, -82926, -288747, 58149, 71723, 38404, 37590], [83777, -50773, -110646, 28251, -45977, 28702, 25, -65678, 28361, -3605, -139323, -180518, -35912, 182603, 62571, -28454, 205945, -82926, -28454, 62571, -106268, -35912, 108353, 149548], [-303181, 456349, 481220, -311737, 251144, -313145, 107528, 650840, -474130, -22052, 35280, 44113, 269041, -89053, -425928, 62571, 124, -288747, 62571, -425928, -377924, 269041, 332984, 35280], [-173711, 351530, 271087, -141798, 145951, -168418, 30550, 336493, -296249, -72245, 181184, 393319, 312799, -445288, -89053, 182603, -230722, 58149, -106268, -377924, 132454, 23928, -184423, -107687], [179400, -324607, -286976, 141320, -84180, 240122, -116861, -327764, 320422, 39064, -66217, -121844, -161994, 312799, 269041, -35912, 71723, 71723, -35912, 269041, 23928, -161994, -121844, -66217], [134080, -201770, -195995, 84043, -129577, 141848, -10887, -181651, 267237, 10002, -59859, -203585, -121844, 393319, 44113, -180518, 38404, 38404, 108353, 332984, -184423, -121844, 85286, -59859], [23013, -33877, -56251, 29142, -26353, 77553, 762, -83762, 90269, 5668, 155829, -59859, -66217, 181184, 35280, -139323, 37590, 37590, 149548, 35280, -107687, -66217, -59859, -133042]]
theorem inv_281 : ∀ i j, ∑ l, M281 i l * N281 l j = if i = j then (288871 : ℤ) else 0 := by decide +kernel
theorem noGolden_281 : NoGolden c281.B := noGolden_of_inv c281.B M281 N281 288871 gold_281 inv_281 (by decide)

/-- `B² + B − 1` at level 283, entrywise. -/
def M283 : Fin 24 → Fin 24 → ℤ := mkMat 24 [[6, 0, 1, 1, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], [1, 0, 2, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1], [1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 1, 0, 0, 0], [3, 0, 1, 1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 2, 0, 0, 0, 3, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0], [0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 0, 0, 1, 0, 2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1], [0, 0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0], [0, 0, 1, 0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 2, 1, 2, 1, 0, 0, 1, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 2, 1, 2, 1, 0, 0, 0, 1, 0, 0, 1], [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 0, 1, 0, 1, 0, 0, 1], [0, 0, 0, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 1, 0, 0, 2, 0, 0, 1, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 2, 1, 0, 2, 1, 1], [0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 1, 1], [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0], [0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0], [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 2]]
theorem gold_283 : ∀ i j, goldZ c283.B i j = M283 i j := by decide +kernel
def N283 : Fin 24 → Fin 24 → ℤ := mkMat 24 [[-2220, -2958, 5667, -4805, 6019, 2444, -1813, 1993, 948, 2686, -2429, -482, -1307, -2869, 1454, 1454, -2869, -1307, -482, -2429, 2686, 948, 1993, -1813], [-5916, -9063, 16040, -12956, 10804, 8692, -1472, 7702, 2950, 6492, -9106, -2374, -2000, -8160, 2422, 2422, -8160, -2000, -2374, -9106, 6492, 2950, 7702, -1472], [5667, 8020, -17818, 10639, -8941, -4090, -691, -7940, -4024, -9535, 7570, 5755, 4721, 11871, -4211, -4211, 11871, 4721, 5755, 7570, -9535, -4024, -7940, -691], [-4805, -6478, 10639, -20854, 13015, 9880, -6257, -163, -218, 3115, -4816, 4127, 5557, -2187, 398, 398, -2187, 5557, 4127, -4816, 3115, -218, -163, -6257], [6019, 5402, -8941, 13015, -13396, -6818, 5942, -1285, -482, -3232, 3940, -2330, -812, 2510, -1637, -1637, 2510, -812, -2330, 3940, -3232, -482, -1285, 5942], [2444, 4346, -4090, 9880, -6818, -5707, 3489, -812, 288, 816, 2664, -2627, -3232, 475, -834, -834, 475, -3232, -2627, 2664, 816, 288, -812, 3489], [-1813, -736, -691, -6257, 5942, 3489, -14265, 3214, -20502, -13297, -18874, 10991, -16278, 10628, 5480, -5718, -6169, 22915, -5806, 20319, 9099, 18691, -7984, 8131], [1993, 3851, -7940, -163, -1285, -812, 3214, -7764, 5898, -86, 12564, 1608, 15930, 46, -3782, 1817, 11244, -6466, 7207, -4233, -11284, -10899, -2165, -7984], [948, 1475, -4024, -218, -482, 288, -20502, 5898, -34362, -24572, -35099, 16337, -34307, 19263, 7823, -8974, -14331, 38480, -11658, 37688, 20220, 32826, -10899, 18691], [2686, 3246, -9535, 3115, -3232, 816, -13297, -86, -24572, -21096, -20128, 11761, -17884, 18185, 4435, -6763, -4211, 26908, -5036, 30263, 6899, 20220, -11284, 9099], [-2429, -4553, 7570, -4816, 3940, 2664, -18874, 12564, -35099, -20128, -43316, 12542, -41589, 14412, 9374, -7423, -24781, 36797, -15453, 35070, 30263, 37688, -4233, 20319], [-482, -1187, 5755, 4127, -2330, -2627, 10991, 1608, 16337, 11761, 12542, -10657, 9517, -9546, -1934, 3665, 1652, -18478, 541, -15453, -5036, -11658, 7207, -5806], [-1307, -1000, 4721, 5557, -812, -3232, -16278, 15930, -34307, -17884, -41589, 9517, -44878, 11519, 9880, -6917, -22075, 33508, -18478, 36797, 26908, 38480, -6466, 22915], [-2869, -4080, 11871, -2187, 2510, 475, 10628, 46, 19263, 18185, 14412, -9546, 11519, -17279, -2242, 8956, -482, -22075, 1652, -24781, -4211, -14331, 11244, -6169], [1454, 1211, -4211, 398, -1637, -834, 5480, -3782, 7823, 4435, 9374, -1934, 9880, -2242, -4574, 1025, 8956, -6917, 3665, -7423, -6763, -8974, 1817, -5718], [1454, 1211, -4211, 398, -1637, -834, -5718, 1817, -8974, -6763, -7423, 3665, -6917, 8956, 1025, -4574, -2242, 9880, -1934, 9374, 4435, 7823, -3782, 5480], [-2869, -4080, 11871, -2187, 2510, 475, -6169, 11244, -14331, -4211, -24781, 1652, -22075, -482, 8956, -2242, -17279, 11519, -9546, 14412, 18185, 19263, 46, 10628], [-1307, -1000, 4721, 5557, -812, -3232, 22915, -6466, 38480, 26908, 36797, -18478, 33508, -22075, -6917, 9880, 11519, -44878, 9517, -41589, -17884, -34307, 15930, -16278], [-482, -1187, 5755, 4127, -2330, -2627, -5806, 7207, -11658, -5036, -15453, 541, -18478, 1652, 3665, -1934, -9546, 9517, -10657, 12542, 11761, 16337, 1608, 10991], [-2429, -4553, 7570, -4816, 3940, 2664, 20319, -4233, 37688, 30263, 35070, -15453, 36797, -24781, -7423, 9374, 14412, -41589, 12542, -43316, -20128, -35099, 12564, -18874], [2686, 3246, -9535, 3115, -3232, 816, 9099, -11284, 20220, 6899, 30263, -5036, 26908, -4211, -6763, 4435, 18185, -17884, 11761, -20128, -21096, -24572, -86, -13297], [948, 1475, -4024, -218, -482, 288, 18691, -10899, 32826, 20220, 37688, -11658, 38480, -14331, -8974, 7823, 19263, -34307, 16337, -35099, -24572, -34362, 5898, -20502], [1993, 3851, -7940, -163, -1285, -812, -7984, -2165, -10899, -11284, -4233, 7207, -6466, 11244, 1817, -3782, 46, 15930, 1608, 12564, -86, 5898, -7764, 3214], [-1813, -736, -691, -6257, 5942, 3489, 8131, -7984, 18691, 9099, 20319, -5806, 22915, -6169, -5718, 5480, 10628, -16278, 10991, -18874, -13297, -20502, 3214, -14265]]
theorem inv_283 : ∀ i j, ∑ l, M283 i l * N283 l j = if i = j then (5599 : ℤ) else 0 := by decide +kernel
theorem noGolden_283 : NoGolden c283.B := noGolden_of_inv c283.B M283 N283 5599 gold_283 inv_283 (by decide)

/-- `B² + B − 1` at level 293, entrywise. -/
def M293 : Fin 25 → Fin 25 → ℤ := mkMat 25 [[2, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0], [0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1], [1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1], [0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 2, 2, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0], [0, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 6, 3, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 3, 2, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 0, 1, 0, 1, 0, 0, 0, 2, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 1], [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1], [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 0, 0, 1, 2, 0, 0, 0], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0], [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1], [0, 1, 0, 2, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 1, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 1, 0, 1, 1, 0, 0, 0], [0, 1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 2, 0, 1, 0, 0, 0, 1], [0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 0, 2, 0, 0, 0, 0, 1], [0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 2, 1, 0, 0, 0], [0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 0, 0, 1, 2, 0, 0, 0], [1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1], [0, 0, 1, 0, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0], [0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 2]]
theorem gold_293 : ∀ i j, goldZ c293.B i j = M293 i j := by decide +kernel
def N293 : Fin 25 → Fin 25 → ℤ := mkMat 25 [[10568, 174792, -57231, 21738, 33156, 52362, 42528, -142536, -145704, -35649, 41307, 92952, -46440, -7533, -118941, 57, 86220, 86220, 57, -118941, -7533, -46440, 92952, 41307, -35649], [58264, 136490, -61840, -57066, 79598, -8325, 9924, -87030, -97238, 7702, 55926, -27344, -27069, -51511, -60938, 22882, 100773, 100773, 22882, -60938, -51511, -27069, -27344, 55926, 7702], [-19077, -61840, 72536, 7284, -79528, 27304, -19160, 71656, 38590, -20546, -3815, -17191, 25995, 10749, 46400, -3661, -50004, -50004, -3661, 46400, 10749, 25995, -17191, -3815, -20546], [7246, -57066, 7284, -13957, 74560, -30270, 6932, -24924, 23256, 16128, -30677, -10888, 11706, -36947, 9484, 34883, 16590, 16590, 34883, 9484, -36947, 11706, -10888, -30677, 16128], [11052, 79598, -79528, 74560, -22482, 72338, 81446, -181498, -155439, 33200, 80566, 28712, -23164, 45366, -111857, -13946, 27909, 27909, -13946, -111857, 45366, -23164, 28712, 80566, 33200], [17454, -8325, 27304, -30270, 72338, -72004, -16630, 52186, 35840, -29874, -19809, -31106, -1285, 2840, 77178, -1692, -28389, -28389, -1692, 77178, 2840, -1285, -31106, -19809, -29874], [14176, 9924, -19160, 6932, 81446, -16630, 5788, 16447, -27608, 28162, -6510, -4596, 4501, -49003, -25276, -8996, 32870, 32870, -8996, -25276, -49003, 4501, -4596, -6510, 28162], [-47512, -87030, 71656, -24924, -181498, 52186, 16447, 38634, 123642, -58034, -25694, 11684, 6811, 86374, 79642, 32518, -107292, -107292, 32518, 79642, 86374, 6811, 11684, -25694, -58034], [-48568, -97238, 38590, 23256, -155439, 35840, -27608, 123642, 8692, -58441, 24840, 29273, 64979, 25434, 77805, -5025, -102639, -102639, -5025, 77805, 25434, 64979, 29273, 24840, -58441], [-11883, 7702, -20546, 16128, 33200, -29874, 28162, -58034, -58441, 29042, -67186, 22156, 4248, 13928, -25353, -702, 2565, 2565, -702, -25353, 13928, 4248, 22156, 82623, 29042], [13769, 55926, -3815, -30677, 80566, -19809, -6510, -25694, 24840, -67186, -83785, -86766, -110405, -28796, -99328, 6184, 58071, 58071, 6184, 50481, -28796, 39404, 63043, 66024, 82623], [30984, -27344, -17191, -10888, 28712, -31106, -4596, 11684, 29273, 22156, -86766, 52516, 77387, 72041, 16447, -73093, -3738, -3738, 76716, 16447, -77768, -72422, -97293, 63043, 22156], [-15480, -27069, 25995, 11706, -23164, -1285, 4501, 6811, 64979, 4248, -110405, 77387, 90026, 87243, 85428, -77086, 51185, -98624, 72723, -64381, -62566, -59783, -72422, 39404, 4248], [-2511, -51511, 10749, -36947, 45366, 2840, -49003, 86374, 25434, 13928, -28796, 72041, 87243, 30439, 84581, 14148, 17448, 17448, 14148, -65228, -119370, -62566, -77768, -28796, 13928], [-39647, -60938, 46400, 9484, -111857, 77178, -25276, 79642, 77805, -25353, -99328, 16447, 85428, 84581, 44948, -82674, -43635, -43635, 67135, 44948, -65228, -64381, 16447, 50481, -25353], [19, 22882, -3661, 34883, -13946, -1692, -8996, 32518, -5025, -702, 6184, -73093, -77086, 14148, -82674, -11383, -21789, -21789, -11383, 67135, 14148, 72723, 76716, 6184, -702], [28740, 100773, -50004, 16590, 27909, -28389, 32870, -107292, -102639, 2565, 58071, -3738, 51185, 17448, -43635, -21789, 62328, 62328, -21789, -43635, 17448, -98624, -3738, 58071, 2565], [28740, 100773, -50004, 16590, 27909, -28389, 32870, -107292, -102639, 2565, 58071, -3738, -98624, 17448, -43635, -21789, 62328, 62328, -21789, -43635, 17448, 51185, -3738, 58071, 2565], [19, 22882, -3661, 34883, -13946, -1692, -8996, 32518, -5025, -702, 6184, 76716, 72723, 14148, 67135, -11383, -21789, -21789, -11383, -82674, 14148, -77086, -73093, 6184, -702], [-39647, -60938, 46400, 9484, -111857, 77178, -25276, 79642, 77805, -25353, 50481, 16447, -64381, -65228, 44948, 67135, -43635, -43635, -82674, 44948, 84581, 85428, 16447, -99328, -25353], [-2511, -51511, 10749, -36947, 45366, 2840, -49003, 86374, 25434, 13928, -28796, -77768, -62566, -119370, -65228, 14148, 17448, 17448, 14148, 84581, 30439, 87243, 72041, -28796, 13928], [-15480, -27069, 25995, 11706, -23164, -1285, 4501, 6811, 64979, 4248, 39404, -72422, -59783, -62566, -64381, 72723, -98624, 51185, -77086, 85428, 87243, 90026, 77387, -110405, 4248], [30984, -27344, -17191, -10888, 28712, -31106, -4596, 11684, 29273, 22156, 63043, -97293, -72422, -77768, 16447, 76716, -3738, -3738, -73093, 16447, 72041, 77387, 52516, -86766, 22156], [13769, 55926, -3815, -30677, 80566, -19809, -6510, -25694, 24840, 82623, 66024, 63043, 39404, -28796, 50481, 6184, 58071, 58071, 6184, -99328, -28796, -110405, -86766, -83785, -67186], [-11883, 7702, -20546, 16128, 33200, -29874, 28162, -58034, -58441, 29042, 82623, 22156, 4248, 13928, -25353, -702, 2565, 2565, -702, -25353, 13928, 4248, 22156, -67186, 29042]]
theorem inv_293 : ∀ i j, ∑ l, M293 i l * N293 l j = if i = j then (149809 : ℤ) else 0 := by decide +kernel
theorem noGolden_293 : NoGolden c293.B := noGolden_of_inv c293.B M293 N293 149809 gold_293 inv_293 (by decide)

theorem trSq_sub_nine_nonneg_11 : 0 ≤ trBSq c11 - 9 := by decide +kernel
theorem trSq_gt_nine_11 : 9 < trBSq c11 := by decide +kernel
theorem qeTwo_nonneg_11 (a : ℝ) : 0 ≤ qeTwo (toM c11.B) (massR c11) a :=
  qeTwo_nonneg_of_cert c11 (by decide +kernel) trSq_sub_nine_nonneg_11 a
theorem trSq_sub_nine_nonneg_13 : 0 ≤ trBSq c13 - 9 := by decide +kernel
theorem qeTwo_nonneg_13 (a : ℝ) : 0 ≤ qeTwo (toM c13.B) (massR c13) a :=
  qeTwo_nonneg_of_cert c13 (by decide +kernel) trSq_sub_nine_nonneg_13 a
theorem trSq_sub_nine_nonneg_17 : 0 ≤ trBSq c17 - 9 := by decide +kernel
theorem trSq_gt_nine_17 : 9 < trBSq c17 := by decide +kernel
theorem qeTwo_nonneg_17 (a : ℝ) : 0 ≤ qeTwo (toM c17.B) (massR c17) a :=
  qeTwo_nonneg_of_cert c17 (by decide +kernel) trSq_sub_nine_nonneg_17 a
theorem trSq_sub_nine_nonneg_19 : 0 ≤ trBSq c19 - 9 := by decide +kernel
theorem qeTwo_nonneg_19 (a : ℝ) : 0 ≤ qeTwo (toM c19.B) (massR c19) a :=
  qeTwo_nonneg_of_cert c19 (by decide +kernel) trSq_sub_nine_nonneg_19 a
theorem trSq_sub_nine_nonneg_23 : 0 ≤ trBSq c23 - 9 := by decide +kernel
theorem trSq_gt_nine_23 : 9 < trBSq c23 := by decide +kernel
theorem qeTwo_nonneg_23 (a : ℝ) : 0 ≤ qeTwo (toM c23.B) (massR c23) a :=
  qeTwo_nonneg_of_cert c23 (by decide +kernel) trSq_sub_nine_nonneg_23 a
theorem trSq_sub_nine_nonneg_29 : 0 ≤ trBSq c29 - 9 := by decide +kernel
theorem trSq_gt_nine_29 : 9 < trBSq c29 := by decide +kernel
theorem qeTwo_nonneg_29 (a : ℝ) : 0 ≤ qeTwo (toM c29.B) (massR c29) a :=
  qeTwo_nonneg_of_cert c29 (by decide +kernel) trSq_sub_nine_nonneg_29 a
theorem trSq_sub_nine_nonneg_31 : 0 ≤ trBSq c31 - 9 := by decide +kernel
theorem trSq_gt_nine_31 : 9 < trBSq c31 := by decide +kernel
theorem qeTwo_nonneg_31 (a : ℝ) : 0 ≤ qeTwo (toM c31.B) (massR c31) a :=
  qeTwo_nonneg_of_cert c31 (by decide +kernel) trSq_sub_nine_nonneg_31 a
theorem trSq_sub_nine_nonneg_37 : 0 ≤ trBSq c37 - 9 := by decide +kernel
theorem trSq_gt_nine_37 : 9 < trBSq c37 := by decide +kernel
theorem qeTwo_nonneg_37 (a : ℝ) : 0 ≤ qeTwo (toM c37.B) (massR c37) a :=
  qeTwo_nonneg_of_cert c37 (by decide +kernel) trSq_sub_nine_nonneg_37 a
theorem trSq_sub_nine_nonneg_41 : 0 ≤ trBSq c41 - 9 := by decide +kernel
theorem trSq_gt_nine_41 : 9 < trBSq c41 := by decide +kernel
theorem qeTwo_nonneg_41 (a : ℝ) : 0 ≤ qeTwo (toM c41.B) (massR c41) a :=
  qeTwo_nonneg_of_cert c41 (by decide +kernel) trSq_sub_nine_nonneg_41 a
theorem trSq_sub_nine_nonneg_43 : 0 ≤ trBSq c43 - 9 := by decide +kernel
theorem trSq_gt_nine_43 : 9 < trBSq c43 := by decide +kernel
theorem qeTwo_nonneg_43 (a : ℝ) : 0 ≤ qeTwo (toM c43.B) (massR c43) a :=
  qeTwo_nonneg_of_cert c43 (by decide +kernel) trSq_sub_nine_nonneg_43 a
theorem trSq_sub_nine_nonneg_47 : 0 ≤ trBSq c47 - 9 := by decide +kernel
theorem trSq_gt_nine_47 : 9 < trBSq c47 := by decide +kernel
theorem qeTwo_nonneg_47 (a : ℝ) : 0 ≤ qeTwo (toM c47.B) (massR c47) a :=
  qeTwo_nonneg_of_cert c47 (by decide +kernel) trSq_sub_nine_nonneg_47 a
theorem trSq_sub_nine_nonneg_53 : 0 ≤ trBSq c53 - 9 := by decide +kernel
theorem trSq_gt_nine_53 : 9 < trBSq c53 := by decide +kernel
theorem qeTwo_nonneg_53 (a : ℝ) : 0 ≤ qeTwo (toM c53.B) (massR c53) a :=
  qeTwo_nonneg_of_cert c53 (by decide +kernel) trSq_sub_nine_nonneg_53 a
theorem trSq_sub_nine_nonneg_59 : 0 ≤ trBSq c59 - 9 := by decide +kernel
theorem trSq_gt_nine_59 : 9 < trBSq c59 := by decide +kernel
theorem qeTwo_nonneg_59 (a : ℝ) : 0 ≤ qeTwo (toM c59.B) (massR c59) a :=
  qeTwo_nonneg_of_cert c59 (by decide +kernel) trSq_sub_nine_nonneg_59 a
theorem trSq_sub_nine_nonneg_61 : 0 ≤ trBSq c61 - 9 := by decide +kernel
theorem trSq_gt_nine_61 : 9 < trBSq c61 := by decide +kernel
theorem qeTwo_nonneg_61 (a : ℝ) : 0 ≤ qeTwo (toM c61.B) (massR c61) a :=
  qeTwo_nonneg_of_cert c61 (by decide +kernel) trSq_sub_nine_nonneg_61 a
theorem trSq_sub_nine_nonneg_67 : 0 ≤ trBSq c67 - 9 := by decide +kernel
theorem trSq_gt_nine_67 : 9 < trBSq c67 := by decide +kernel
theorem qeTwo_nonneg_67 (a : ℝ) : 0 ≤ qeTwo (toM c67.B) (massR c67) a :=
  qeTwo_nonneg_of_cert c67 (by decide +kernel) trSq_sub_nine_nonneg_67 a
theorem trSq_sub_nine_nonneg_71 : 0 ≤ trBSq c71 - 9 := by decide +kernel
theorem trSq_gt_nine_71 : 9 < trBSq c71 := by decide +kernel
theorem qeTwo_nonneg_71 (a : ℝ) : 0 ≤ qeTwo (toM c71.B) (massR c71) a :=
  qeTwo_nonneg_of_cert c71 (by decide +kernel) trSq_sub_nine_nonneg_71 a
theorem trSq_sub_nine_nonneg_73 : 0 ≤ trBSq c73 - 9 := by decide +kernel
theorem trSq_gt_nine_73 : 9 < trBSq c73 := by decide +kernel
theorem qeTwo_nonneg_73 (a : ℝ) : 0 ≤ qeTwo (toM c73.B) (massR c73) a :=
  qeTwo_nonneg_of_cert c73 (by decide +kernel) trSq_sub_nine_nonneg_73 a
theorem trSq_sub_nine_nonneg_79 : 0 ≤ trBSq c79 - 9 := by decide +kernel
theorem trSq_gt_nine_79 : 9 < trBSq c79 := by decide +kernel
theorem qeTwo_nonneg_79 (a : ℝ) : 0 ≤ qeTwo (toM c79.B) (massR c79) a :=
  qeTwo_nonneg_of_cert c79 (by decide +kernel) trSq_sub_nine_nonneg_79 a
theorem trSq_sub_nine_nonneg_83 : 0 ≤ trBSq c83 - 9 := by decide +kernel
theorem trSq_gt_nine_83 : 9 < trBSq c83 := by decide +kernel
theorem qeTwo_nonneg_83 (a : ℝ) : 0 ≤ qeTwo (toM c83.B) (massR c83) a :=
  qeTwo_nonneg_of_cert c83 (by decide +kernel) trSq_sub_nine_nonneg_83 a
theorem trSq_sub_nine_nonneg_89 : 0 ≤ trBSq c89 - 9 := by decide +kernel
theorem trSq_gt_nine_89 : 9 < trBSq c89 := by decide +kernel
theorem qeTwo_nonneg_89 (a : ℝ) : 0 ≤ qeTwo (toM c89.B) (massR c89) a :=
  qeTwo_nonneg_of_cert c89 (by decide +kernel) trSq_sub_nine_nonneg_89 a
theorem trSq_sub_nine_nonneg_97 : 0 ≤ trBSq c97 - 9 := by decide +kernel
theorem trSq_gt_nine_97 : 9 < trBSq c97 := by decide +kernel
theorem qeTwo_nonneg_97 (a : ℝ) : 0 ≤ qeTwo (toM c97.B) (massR c97) a :=
  qeTwo_nonneg_of_cert c97 (by decide +kernel) trSq_sub_nine_nonneg_97 a
theorem trSq_sub_nine_nonneg_101 : 0 ≤ trBSq c101 - 9 := by decide +kernel
theorem trSq_gt_nine_101 : 9 < trBSq c101 := by decide +kernel
theorem qeTwo_nonneg_101 (a : ℝ) : 0 ≤ qeTwo (toM c101.B) (massR c101) a :=
  qeTwo_nonneg_of_cert c101 (by decide +kernel) trSq_sub_nine_nonneg_101 a
theorem trSq_sub_nine_nonneg_103 : 0 ≤ trBSq c103 - 9 := by decide +kernel
theorem trSq_gt_nine_103 : 9 < trBSq c103 := by decide +kernel
theorem qeTwo_nonneg_103 (a : ℝ) : 0 ≤ qeTwo (toM c103.B) (massR c103) a :=
  qeTwo_nonneg_of_cert c103 (by decide +kernel) trSq_sub_nine_nonneg_103 a
theorem trSq_sub_nine_nonneg_107 : 0 ≤ trBSq c107 - 9 := by decide +kernel
theorem trSq_gt_nine_107 : 9 < trBSq c107 := by decide +kernel
theorem qeTwo_nonneg_107 (a : ℝ) : 0 ≤ qeTwo (toM c107.B) (massR c107) a :=
  qeTwo_nonneg_of_cert c107 (by decide +kernel) trSq_sub_nine_nonneg_107 a
theorem trSq_sub_nine_nonneg_109 : 0 ≤ trBSq c109 - 9 := by decide +kernel
theorem trSq_gt_nine_109 : 9 < trBSq c109 := by decide +kernel
theorem qeTwo_nonneg_109 (a : ℝ) : 0 ≤ qeTwo (toM c109.B) (massR c109) a :=
  qeTwo_nonneg_of_cert c109 (by decide +kernel) trSq_sub_nine_nonneg_109 a
theorem trSq_sub_nine_nonneg_113 : 0 ≤ trBSq c113 - 9 := by decide +kernel
theorem trSq_gt_nine_113 : 9 < trBSq c113 := by decide +kernel
theorem qeTwo_nonneg_113 (a : ℝ) : 0 ≤ qeTwo (toM c113.B) (massR c113) a :=
  qeTwo_nonneg_of_cert c113 (by decide +kernel) trSq_sub_nine_nonneg_113 a
theorem trSq_sub_nine_nonneg_127 : 0 ≤ trBSq c127 - 9 := by decide +kernel
theorem trSq_gt_nine_127 : 9 < trBSq c127 := by decide +kernel
theorem qeTwo_nonneg_127 (a : ℝ) : 0 ≤ qeTwo (toM c127.B) (massR c127) a :=
  qeTwo_nonneg_of_cert c127 (by decide +kernel) trSq_sub_nine_nonneg_127 a
theorem trSq_sub_nine_nonneg_131 : 0 ≤ trBSq c131 - 9 := by decide +kernel
theorem trSq_gt_nine_131 : 9 < trBSq c131 := by decide +kernel
theorem qeTwo_nonneg_131 (a : ℝ) : 0 ≤ qeTwo (toM c131.B) (massR c131) a :=
  qeTwo_nonneg_of_cert c131 (by decide +kernel) trSq_sub_nine_nonneg_131 a
theorem trSq_sub_nine_nonneg_137 : 0 ≤ trBSq c137 - 9 := by decide +kernel
theorem trSq_gt_nine_137 : 9 < trBSq c137 := by decide +kernel
theorem qeTwo_nonneg_137 (a : ℝ) : 0 ≤ qeTwo (toM c137.B) (massR c137) a :=
  qeTwo_nonneg_of_cert c137 (by decide +kernel) trSq_sub_nine_nonneg_137 a
theorem trSq_sub_nine_nonneg_139 : 0 ≤ trBSq c139 - 9 := by decide +kernel
theorem trSq_gt_nine_139 : 9 < trBSq c139 := by decide +kernel
theorem qeTwo_nonneg_139 (a : ℝ) : 0 ≤ qeTwo (toM c139.B) (massR c139) a :=
  qeTwo_nonneg_of_cert c139 (by decide +kernel) trSq_sub_nine_nonneg_139 a
theorem trSq_sub_nine_nonneg_149 : 0 ≤ trBSq c149 - 9 := by decide +kernel
theorem trSq_gt_nine_149 : 9 < trBSq c149 := by decide +kernel
theorem qeTwo_nonneg_149 (a : ℝ) : 0 ≤ qeTwo (toM c149.B) (massR c149) a :=
  qeTwo_nonneg_of_cert c149 (by decide +kernel) trSq_sub_nine_nonneg_149 a
theorem trSq_sub_nine_nonneg_151 : 0 ≤ trBSq c151 - 9 := by decide +kernel
theorem trSq_gt_nine_151 : 9 < trBSq c151 := by decide +kernel
theorem qeTwo_nonneg_151 (a : ℝ) : 0 ≤ qeTwo (toM c151.B) (massR c151) a :=
  qeTwo_nonneg_of_cert c151 (by decide +kernel) trSq_sub_nine_nonneg_151 a
theorem trSq_sub_nine_nonneg_157 : 0 ≤ trBSq c157 - 9 := by decide +kernel
theorem trSq_gt_nine_157 : 9 < trBSq c157 := by decide +kernel
theorem qeTwo_nonneg_157 (a : ℝ) : 0 ≤ qeTwo (toM c157.B) (massR c157) a :=
  qeTwo_nonneg_of_cert c157 (by decide +kernel) trSq_sub_nine_nonneg_157 a
theorem trSq_sub_nine_nonneg_163 : 0 ≤ trBSq c163 - 9 := by decide +kernel
theorem trSq_gt_nine_163 : 9 < trBSq c163 := by decide +kernel
theorem qeTwo_nonneg_163 (a : ℝ) : 0 ≤ qeTwo (toM c163.B) (massR c163) a :=
  qeTwo_nonneg_of_cert c163 (by decide +kernel) trSq_sub_nine_nonneg_163 a
theorem trSq_sub_nine_nonneg_167 : 0 ≤ trBSq c167 - 9 := by decide +kernel
theorem trSq_gt_nine_167 : 9 < trBSq c167 := by decide +kernel
theorem qeTwo_nonneg_167 (a : ℝ) : 0 ≤ qeTwo (toM c167.B) (massR c167) a :=
  qeTwo_nonneg_of_cert c167 (by decide +kernel) trSq_sub_nine_nonneg_167 a
theorem trSq_sub_nine_nonneg_173 : 0 ≤ trBSq c173 - 9 := by decide +kernel
theorem trSq_gt_nine_173 : 9 < trBSq c173 := by decide +kernel
theorem qeTwo_nonneg_173 (a : ℝ) : 0 ≤ qeTwo (toM c173.B) (massR c173) a :=
  qeTwo_nonneg_of_cert c173 (by decide +kernel) trSq_sub_nine_nonneg_173 a
theorem trSq_sub_nine_nonneg_179 : 0 ≤ trBSq c179 - 9 := by decide +kernel
theorem trSq_gt_nine_179 : 9 < trBSq c179 := by decide +kernel
theorem qeTwo_nonneg_179 (a : ℝ) : 0 ≤ qeTwo (toM c179.B) (massR c179) a :=
  qeTwo_nonneg_of_cert c179 (by decide +kernel) trSq_sub_nine_nonneg_179 a
theorem trSq_sub_nine_nonneg_181 : 0 ≤ trBSq c181 - 9 := by decide +kernel
theorem trSq_gt_nine_181 : 9 < trBSq c181 := by decide +kernel
theorem qeTwo_nonneg_181 (a : ℝ) : 0 ≤ qeTwo (toM c181.B) (massR c181) a :=
  qeTwo_nonneg_of_cert c181 (by decide +kernel) trSq_sub_nine_nonneg_181 a
theorem trSq_sub_nine_nonneg_191 : 0 ≤ trBSq c191 - 9 := by decide +kernel
theorem trSq_gt_nine_191 : 9 < trBSq c191 := by decide +kernel
theorem qeTwo_nonneg_191 (a : ℝ) : 0 ≤ qeTwo (toM c191.B) (massR c191) a :=
  qeTwo_nonneg_of_cert c191 (by decide +kernel) trSq_sub_nine_nonneg_191 a
theorem trSq_sub_nine_nonneg_193 : 0 ≤ trBSq c193 - 9 := by decide +kernel
theorem trSq_gt_nine_193 : 9 < trBSq c193 := by decide +kernel
theorem qeTwo_nonneg_193 (a : ℝ) : 0 ≤ qeTwo (toM c193.B) (massR c193) a :=
  qeTwo_nonneg_of_cert c193 (by decide +kernel) trSq_sub_nine_nonneg_193 a
theorem trSq_sub_nine_nonneg_197 : 0 ≤ trBSq c197 - 9 := by decide +kernel
theorem trSq_gt_nine_197 : 9 < trBSq c197 := by decide +kernel
theorem qeTwo_nonneg_197 (a : ℝ) : 0 ≤ qeTwo (toM c197.B) (massR c197) a :=
  qeTwo_nonneg_of_cert c197 (by decide +kernel) trSq_sub_nine_nonneg_197 a
theorem trSq_sub_nine_nonneg_199 : 0 ≤ trBSq c199 - 9 := by decide +kernel
theorem trSq_gt_nine_199 : 9 < trBSq c199 := by decide +kernel
theorem qeTwo_nonneg_199 (a : ℝ) : 0 ≤ qeTwo (toM c199.B) (massR c199) a :=
  qeTwo_nonneg_of_cert c199 (by decide +kernel) trSq_sub_nine_nonneg_199 a
theorem trSq_sub_nine_nonneg_211 : 0 ≤ trBSq c211 - 9 := by decide +kernel
theorem trSq_gt_nine_211 : 9 < trBSq c211 := by decide +kernel
theorem qeTwo_nonneg_211 (a : ℝ) : 0 ≤ qeTwo (toM c211.B) (massR c211) a :=
  qeTwo_nonneg_of_cert c211 (by decide +kernel) trSq_sub_nine_nonneg_211 a
theorem trSq_sub_nine_nonneg_223 : 0 ≤ trBSq c223 - 9 := by decide +kernel
theorem trSq_gt_nine_223 : 9 < trBSq c223 := by decide +kernel
theorem qeTwo_nonneg_223 (a : ℝ) : 0 ≤ qeTwo (toM c223.B) (massR c223) a :=
  qeTwo_nonneg_of_cert c223 (by decide +kernel) trSq_sub_nine_nonneg_223 a
theorem trSq_sub_nine_nonneg_227 : 0 ≤ trBSq c227 - 9 := by decide +kernel
theorem trSq_gt_nine_227 : 9 < trBSq c227 := by decide +kernel
theorem qeTwo_nonneg_227 (a : ℝ) : 0 ≤ qeTwo (toM c227.B) (massR c227) a :=
  qeTwo_nonneg_of_cert c227 (by decide +kernel) trSq_sub_nine_nonneg_227 a
theorem trSq_sub_nine_nonneg_229 : 0 ≤ trBSq c229 - 9 := by decide +kernel
theorem trSq_gt_nine_229 : 9 < trBSq c229 := by decide +kernel
theorem qeTwo_nonneg_229 (a : ℝ) : 0 ≤ qeTwo (toM c229.B) (massR c229) a :=
  qeTwo_nonneg_of_cert c229 (by decide +kernel) trSq_sub_nine_nonneg_229 a
theorem trSq_sub_nine_nonneg_233 : 0 ≤ trBSq c233 - 9 := by decide +kernel
theorem trSq_gt_nine_233 : 9 < trBSq c233 := by decide +kernel
theorem qeTwo_nonneg_233 (a : ℝ) : 0 ≤ qeTwo (toM c233.B) (massR c233) a :=
  qeTwo_nonneg_of_cert c233 (by decide +kernel) trSq_sub_nine_nonneg_233 a
theorem trSq_sub_nine_nonneg_239 : 0 ≤ trBSq c239 - 9 := by decide +kernel
theorem trSq_gt_nine_239 : 9 < trBSq c239 := by decide +kernel
theorem qeTwo_nonneg_239 (a : ℝ) : 0 ≤ qeTwo (toM c239.B) (massR c239) a :=
  qeTwo_nonneg_of_cert c239 (by decide +kernel) trSq_sub_nine_nonneg_239 a
theorem trSq_sub_nine_nonneg_241 : 0 ≤ trBSq c241 - 9 := by decide +kernel
theorem trSq_gt_nine_241 : 9 < trBSq c241 := by decide +kernel
theorem qeTwo_nonneg_241 (a : ℝ) : 0 ≤ qeTwo (toM c241.B) (massR c241) a :=
  qeTwo_nonneg_of_cert c241 (by decide +kernel) trSq_sub_nine_nonneg_241 a
theorem trSq_sub_nine_nonneg_251 : 0 ≤ trBSq c251 - 9 := by decide +kernel
theorem trSq_gt_nine_251 : 9 < trBSq c251 := by decide +kernel
theorem qeTwo_nonneg_251 (a : ℝ) : 0 ≤ qeTwo (toM c251.B) (massR c251) a :=
  qeTwo_nonneg_of_cert c251 (by decide +kernel) trSq_sub_nine_nonneg_251 a
theorem trSq_sub_nine_nonneg_257 : 0 ≤ trBSq c257 - 9 := by decide +kernel
theorem trSq_gt_nine_257 : 9 < trBSq c257 := by decide +kernel
theorem qeTwo_nonneg_257 (a : ℝ) : 0 ≤ qeTwo (toM c257.B) (massR c257) a :=
  qeTwo_nonneg_of_cert c257 (by decide +kernel) trSq_sub_nine_nonneg_257 a
theorem trSq_sub_nine_nonneg_263 : 0 ≤ trBSq c263 - 9 := by decide +kernel
theorem trSq_gt_nine_263 : 9 < trBSq c263 := by decide +kernel
theorem qeTwo_nonneg_263 (a : ℝ) : 0 ≤ qeTwo (toM c263.B) (massR c263) a :=
  qeTwo_nonneg_of_cert c263 (by decide +kernel) trSq_sub_nine_nonneg_263 a
theorem trSq_sub_nine_nonneg_269 : 0 ≤ trBSq c269 - 9 := by decide +kernel
theorem trSq_gt_nine_269 : 9 < trBSq c269 := by decide +kernel
theorem qeTwo_nonneg_269 (a : ℝ) : 0 ≤ qeTwo (toM c269.B) (massR c269) a :=
  qeTwo_nonneg_of_cert c269 (by decide +kernel) trSq_sub_nine_nonneg_269 a
theorem trSq_sub_nine_nonneg_271 : 0 ≤ trBSq c271 - 9 := by decide +kernel
theorem trSq_gt_nine_271 : 9 < trBSq c271 := by decide +kernel
theorem qeTwo_nonneg_271 (a : ℝ) : 0 ≤ qeTwo (toM c271.B) (massR c271) a :=
  qeTwo_nonneg_of_cert c271 (by decide +kernel) trSq_sub_nine_nonneg_271 a
theorem trSq_sub_nine_nonneg_277 : 0 ≤ trBSq c277 - 9 := by decide +kernel
theorem trSq_gt_nine_277 : 9 < trBSq c277 := by decide +kernel
theorem qeTwo_nonneg_277 (a : ℝ) : 0 ≤ qeTwo (toM c277.B) (massR c277) a :=
  qeTwo_nonneg_of_cert c277 (by decide +kernel) trSq_sub_nine_nonneg_277 a
theorem trSq_sub_nine_nonneg_281 : 0 ≤ trBSq c281 - 9 := by decide +kernel
theorem trSq_gt_nine_281 : 9 < trBSq c281 := by decide +kernel
theorem qeTwo_nonneg_281 (a : ℝ) : 0 ≤ qeTwo (toM c281.B) (massR c281) a :=
  qeTwo_nonneg_of_cert c281 (by decide +kernel) trSq_sub_nine_nonneg_281 a
theorem trSq_sub_nine_nonneg_283 : 0 ≤ trBSq c283 - 9 := by decide +kernel
theorem trSq_gt_nine_283 : 9 < trBSq c283 := by decide +kernel
theorem qeTwo_nonneg_283 (a : ℝ) : 0 ≤ qeTwo (toM c283.B) (massR c283) a :=
  qeTwo_nonneg_of_cert c283 (by decide +kernel) trSq_sub_nine_nonneg_283 a
theorem trSq_sub_nine_nonneg_293 : 0 ≤ trBSq c293 - 9 := by decide +kernel
theorem trSq_gt_nine_293 : 9 < trBSq c293 := by decide +kernel
theorem qeTwo_nonneg_293 (a : ℝ) : 0 ≤ qeTwo (toM c293.B) (massR c293) a :=
  qeTwo_nonneg_of_cert c293 (by decide +kernel) trSq_sub_nine_nonneg_293 a

/-! ## §5 Readouts -/

/-- At level 251 the golden sector has dimension 4. -/
theorem finrank_goldenSector_251 : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR c251.B))) = 4 :=
  finrank_goldenSector _ _ goldenSector_251

/-- At level 23 the golden sector has dimension 2. -/
theorem finrank_goldenSector_23 : Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (goldR c23.B))) = 2 :=
  finrank_goldenSector _ _ goldenSector_23

/-- At level 13 (no cusp form) the Hecke-2 part of `Tr Z² − e²` is `0`. -/
theorem qeTwo_13 (a : ℝ) : qeTwo (toM c13.B) (massR c13) a = 0 := by
  rw [qeTwo_cert c13 (by decide +kernel) a]
  have : trBSq c13 = 9 := by decide +kernel
  rw [this]; norm_num

/-- At level 19 the Hecke-2 part of `Tr Z² − e²` is also `0`: the cusp form there has Hecke-2 eigenvalue `0`. -/
theorem qeTwo_19 (a : ℝ) : qeTwo (toM c19.B) (massR c19) a = 0 := by
  rw [qeTwo_cert c19 (by decide +kernel) a]
  have : trBSq c19 = 9 := by decide +kernel
  rw [this]; norm_num

end RH.LevelJoin.Phi4Cert

#print axioms RH.LevelJoin.Phi4Cert.gold_mulVec_eq_zero
#print axioms RH.LevelJoin.Phi4Cert.noGolden_of_inv
#print axioms RH.LevelJoin.Phi4Cert.goldenSectorSpan_of_cert
#print axioms RH.LevelJoin.Phi4Cert.finrank_goldenSector
#print axioms RH.LevelJoin.Phi4Cert.trace_symm_sq
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_eq
#print axioms RH.LevelJoin.Phi4Cert.goldenSector_251
#print axioms RH.LevelJoin.Phi4Cert.finrank_goldenSector_251
#print axioms RH.LevelJoin.Phi4Cert.goldenSector_23
#print axioms RH.LevelJoin.Phi4Cert.noGolden_293
#print axioms RH.LevelJoin.Phi4Cert.noGolden_269
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_nonneg_293
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_13
#print axioms RH.LevelJoin.Phi4Cert.qeTwo_19
