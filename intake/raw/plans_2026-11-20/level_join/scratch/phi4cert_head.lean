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

