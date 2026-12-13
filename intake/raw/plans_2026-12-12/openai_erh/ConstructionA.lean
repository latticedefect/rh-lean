import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Construction A of a binary code, with a certified basis

A binary code of length `n` is given by `k` generator rows `gen`. Its words are the combinations `v ᵥ* gen`, and `rowCode gen`
is the set of them. Construction A, `constrA gen`, is the group of integer vectors whose reduction mod 2 is a word.

- `rowCode_orth`: if the generators are pairwise orthogonal (`gen genᵀ = 0`), every two words are orthogonal.
- `constrA_even_dot`: then every two vectors of `constrA gen` have an even dot product.
- `constrA_iso`: suppose `n` integer vectors `B` reduce to words (`red B = W gen`), have dot products `2G`, and rebuild the
  coordinates (`Ginv G = 1`, `Bᵀ Ginv B = 2`). Then `constrA gen`, with half the dot product, is isometric to `ℤⁿ` with the
  form `G`.
- `gram_even`: if `G = U + Uᵀ`, the form `G` is even.
- `det_isUnit`: if `Ginv G = 1`, `det G = ±1`, so the lattice is unimodular.
-/

set_option autoImplicit false

namespace RH.OpenAIERH.Tensor

open Matrix

variable {n k : ℕ}

/-- The binary code spanned by the rows of `gen`: the words `v ᵥ* gen`. -/
def rowCode (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : Submodule (ZMod 2) (Fin n → ZMod 2) :=
  LinearMap.range (Matrix.vecMulLinear gen)

/-- Reduction mod 2 of an integer vector of length `n`. -/
def redN (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ZMod 2) := AddMonoidHom.compLeft (Int.castAddHom (ZMod 2)) (Fin n)

/-- Construction A of the code: the integer vectors whose reduction mod 2 is a word. -/
def constrA (gen : Matrix (Fin k) (Fin n) (ZMod 2)) : AddSubgroup (Fin n → ℤ) :=
  (rowCode gen).toAddSubgroup.comap (redN n)

/-- Pairwise orthogonal generators give a self-orthogonal code. -/
theorem rowCode_orth (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0) {u v : Fin n → ZMod 2}
    (hu : u ∈ rowCode gen) (hv : v ∈ rowCode gen) : u ⬝ᵥ v = 0 := by
  obtain ⟨a, rfl⟩ := LinearMap.mem_range.1 hu
  obtain ⟨b, rfl⟩ := LinearMap.mem_range.1 hv
  simp only [Matrix.vecMulLinear_apply]
  rw [← Matrix.mulVec_transpose gen b, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, horth, Matrix.zero_mulVec,
    dotProduct_zero]

/-- Two vectors of Construction A of a self-orthogonal code have an even dot product. -/
theorem constrA_even_dot (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (horth : gen * genᵀ = 0) {y y' : Fin n → ℤ}
    (hy : y ∈ constrA gen) (hy' : y' ∈ constrA gen) : (2 : ℤ) ∣ y ⬝ᵥ y' := by
  have h := rowCode_orth gen horth (show redN n y ∈ rowCode gen from hy) (show redN n y' ∈ rowCode gen from hy')
  have hc : ((y ⬝ᵥ y' : ℤ) : ZMod 2) = (redN n y) ⬝ᵥ (redN n y') := by
    simp [dotProduct, redN]
  rw [h] at hc
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 hc

/-- Construction A with a certified basis `B` is isometric to `ℤⁿ` with the form `G`. -/
theorem constrA_iso (gen : Matrix (Fin k) (Fin n) (ZMod 2)) (B G Ginv : Matrix (Fin n) (Fin n) ℤ)
    (W : Matrix (Fin n) (Fin k) (ZMod 2)) (horth : gen * genᵀ = 0)
    (hW : B.map (Int.cast : ℤ → ZMod 2) = W * gen) (hgram : B * Bᵀ = (2 : ℤ) • G) (hinv : Ginv * G = 1)
    (hrecon : Bᵀ * Ginv * B = (2 : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    ∃ e : (Fin n → ℤ) ≃+ constrA gen,
      ∀ c c', (e c : Fin n → ℤ) ⬝ᵥ (e c' : Fin n → ℤ) = 2 * (c ⬝ᵥ (G *ᵥ c')) := by
  have hrow : ∀ i, B i ∈ constrA gen := by
    intro i
    show redN n (B i) ∈ rowCode gen
    refine LinearMap.mem_range.2 ⟨W i, ?_⟩
    funext x
    have h := congrFun (congrFun hW i) x
    rw [Matrix.vecMulLinear_apply]
    show (W * gen) i x = redN n (B i) x
    rw [← h]
    simp [redN]
  have hmem : ∀ c : Fin n → ℤ, c ᵥ* B ∈ constrA gen := by
    intro c
    have h : c ᵥ* B = ∑ i, c i • B i := by
      funext x
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
    rw [h]
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (hrow i) _
  have hgr : ∀ c c' : Fin n → ℤ, (c ᵥ* B) ⬝ᵥ (c' ᵥ* B) = 2 * (c ⬝ᵥ (G *ᵥ c')) := by
    intro c c'
    rw [← Matrix.mulVec_transpose B c', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hgram,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hinj : ∀ c c' : Fin n → ℤ, c ᵥ* B = c' ᵥ* B → c = c' := by
    intro c c' h
    have hd : (c - c') ᵥ* B = 0 := by
      rw [Matrix.sub_vecMul]
      exact sub_eq_zero.2 h
    have h2 : (2 : ℤ) • (G *ᵥ (c - c')) = 0 := by
      have := congrArg (B *ᵥ ·) hd
      simp only [Matrix.mulVec_zero] at this
      rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hgram, Matrix.smul_mulVec] at this
      exact this
    have h3 : G *ᵥ (c - c') = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have h4 : c - c' = 0 := by
      have := congrArg (Ginv *ᵥ ·) h3
      simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    exact sub_eq_zero.1 h4
  have hsurj : ∀ y ∈ constrA gen, ∃ c : Fin n → ℤ, c ᵥ* B = y := by
    intro y hy
    have hev : ∀ i, (2 : ℤ) ∣ (B *ᵥ y) i := fun i => constrA_even_dot gen horth (hrow i) hy
    choose d hd using hev
    refine ⟨Ginv *ᵥ d, ?_⟩
    have h2d : (2 : ℤ) • d = B *ᵥ y := by
      funext i
      simp [hd i]
    have key : (2 : ℤ) • (Bᵀ *ᵥ (Ginv *ᵥ d)) = (2 : ℤ) • y := by
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        hrecon, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [← Matrix.mulVec_transpose]
    exact smul_right_injective (Fin n → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) key
  let f : (Fin n → ℤ) →+ constrA gen :=
    { toFun := fun c => ⟨c ᵥ* B, hmem c⟩
      map_zero' := by ext; simp
      map_add' := by intro a b; ext; simp [Matrix.add_vecMul] }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => hinj a b (congrArg Subtype.val h), fun y => by
      obtain ⟨c, hc⟩ := hsurj y.1 y.2
      exact ⟨c, Subtype.ext hc⟩⟩
  exact ⟨AddEquiv.ofBijective f hbij, fun c c' => hgr c c'⟩

/-- A form `U + Uᵀ` is even. -/
theorem gram_even (G U : Matrix (Fin n) (Fin n) ℤ) (hU : G = U + Uᵀ) (c : Fin n → ℤ) : (2 : ℤ) ∣ c ⬝ᵥ (G *ᵥ c) := by
  subst hU
  have h : c ⬝ᵥ (Uᵀ *ᵥ c) = c ⬝ᵥ (U *ᵥ c) := by
    rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec]
  rw [Matrix.add_mulVec, dotProduct_add, h]
  exact ⟨c ⬝ᵥ (U *ᵥ c), by ring⟩

/-- A form with an integral inverse has determinant `±1`. -/
theorem det_isUnit (G Ginv : Matrix (Fin n) (Fin n) ℤ) (hinv : Ginv * G = 1) : IsUnit G.det := by
  have h := congrArg Matrix.det hinv
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at h
  exact IsUnit.of_mul_eq_one _ h

end RH.OpenAIERH.Tensor
