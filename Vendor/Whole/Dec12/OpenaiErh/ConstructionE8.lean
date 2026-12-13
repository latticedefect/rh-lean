import Vendor.Whole.Dec12.OpenaiErh.CodeTensor
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

/-!
# E8 from the rung-3 code

The rung-3 code is the code of the 3-bit cube. Its coordinates are the 8 points `x`, read as their bits. Its words are
`x ↦ a·x + b` mod 2, which is `RM(1, 3)`, the extended Hamming code.
- `code_row_word`: row `a` of the code tensor `code ℚ 3` is `−1` exactly where the word `(a, 0)` is `1`.

Construction A of the code, `cA`, is the group of integer vectors whose reduction mod 2 is a word. With half the dot product
as its form, it is the E8 root lattice:
- `rootB_mem`, `phi_mem`: the eight vectors `rootB i` lie in `cA`, so every integer combination `phi c` does.
- `self_orth`, `even_dot`: the code is self-orthogonal, so any two vectors of `cA` have an even dot product.
- `gram_rootB`: half the dot products of the eight vectors are Mathlib's Cartan matrix `CartanMatrix.E₈`.
- `phi_injective`, `phi_surjective`: they are a basis of `cA`.
- `constructionA_e8`: `cA` with half the dot product is isometric to `ℤ⁸` with the form `E₈`, whose determinant is `1`
  (Mathlib's `CartanMatrix.E₈_det`).
-/

set_option autoImplicit false

namespace RH.OpenAIERH.Tensor

open Matrix

/-- Bit `k` of the point `x` of the 3-bit cube. -/
def bitOf (k : Fin 3) (x : Fin 8) : ZMod 2 := ((x.val / 2 ^ k.val % 2 : ℕ) : ZMod 2)

/-- The words of the rung-3 code: `(a, b) ↦ (x ↦ a·x + b)`, linear over `ZMod 2`. -/
def rmWord : ((Fin 3 → ZMod 2) × ZMod 2) →ₗ[ZMod 2] (Fin 8 → ZMod 2) where
  toFun p := fun x => ∑ k, p.1 k * bitOf k x + p.2
  map_add' p q := by
    funext x
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c p := by
    funext x
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum,
      mul_assoc]

/-- The rung-3 code `RM(1, 3)`, the range of `rmWord`. -/
def rmCode : Submodule (ZMod 2) (Fin 8 → ZMod 2) := LinearMap.range rmWord

/-- Reduction mod 2 of an integer vector. -/
def red : (Fin 8 → ℤ) →+ (Fin 8 → ZMod 2) := AddMonoidHom.compLeft (Int.castAddHom (ZMod 2)) (Fin 8)

/-- Construction A of the rung-3 code: the integer vectors whose reduction mod 2 is a word. -/
def cA : AddSubgroup (Fin 8 → ℤ) := rmCode.toAddSubgroup.comap red

/-- The eight vectors, one per row. Each is a vector of `cA` with dot square `4`. -/
def rootB : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-1,  0,  0, -1,  0, -1,  1,  0;
      0,  2,  0,  0,  0,  0,  0,  0;
      2,  0,  0,  0,  0,  0,  0,  0;
     -1, -1, -1,  1,  0,  0,  0,  0;
      0,  0,  2,  0,  0,  0,  0,  0;
      0,  0, -1, -1, -1,  1,  0,  0;
      0,  0,  0,  0,  2,  0,  0,  0;
      0,  0,  0,  0, -1, -1, -1,  1]

/-- The inverse of `CartanMatrix.E₈`, which is integral. -/
def e8Inv : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 4,  5,  7, 10,  8,  6,  4,  2;
      5,  8, 10, 15, 12,  9,  6,  3;
      7, 10, 14, 20, 16, 12,  8,  4;
     10, 15, 20, 30, 24, 18, 12,  6;
      8, 12, 16, 24, 20, 15, 10,  5;
      6,  9, 12, 18, 15, 12,  8,  4;
      4,  6,  8, 12, 10,  8,  6,  3;
      2,  3,  4,  6,  5,  4,  3,  2]

/-- The integer combination `Σ c_i · rootB i`. -/
def phi (c : Fin 8 → ℤ) : Fin 8 → ℤ := c ᵥ* rootB

/-- Half the dot products of the eight vectors are the Cartan matrix of E8. -/
theorem gram_rootB : rootB * rootBᵀ = (2 : ℤ) • CartanMatrix.E₈ := by
  decide +kernel

/-- `e8Inv` is the inverse of `CartanMatrix.E₈`. -/
theorem e8Inv_mul : e8Inv * CartanMatrix.E₈ = 1 := by
  decide +kernel

/-- `rootBᵀ e8Inv rootB = 2`: the eight vectors reconstruct every coordinate. -/
theorem rootB_recon : rootBᵀ * e8Inv * rootB = (2 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  decide +kernel

/-- Each of the eight vectors lies in `cA`. -/
theorem rootB_mem (i : Fin 8) : rootB i ∈ cA := by
  simp only [cA, AddSubgroup.mem_comap, Submodule.mem_toAddSubgroup, rmCode, LinearMap.mem_range]
  revert i
  decide +kernel

/-- Every integer combination of the eight vectors lies in `cA`. -/
theorem phi_mem (c : Fin 8 → ℤ) : phi c ∈ cA := by
  have h : phi c = ∑ i, c i • rootB i := by
    funext x
    simp [phi, Matrix.vecMul, dotProduct, Finset.sum_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _ (rootB_mem i) _

/-- The rung-3 code is self-orthogonal. -/
theorem self_orth (p q : (Fin 3 → ZMod 2) × ZMod 2) : ∑ x, rmWord p x * rmWord q x = 0 := by
  revert p q
  decide +kernel

/-- Any two vectors of `cA` have an even dot product. -/
theorem even_dot {y y' : Fin 8 → ℤ} (hy : y ∈ cA) (hy' : y' ∈ cA) : (2 : ℤ) ∣ y ⬝ᵥ y' := by
  obtain ⟨p, hp⟩ := LinearMap.mem_range.1 (show red y ∈ rmCode from hy)
  obtain ⟨q, hq⟩ := LinearMap.mem_range.1 (show red y' ∈ rmCode from hy')
  have h : ((y ⬝ᵥ y' : ℤ) : ZMod 2) = ∑ x, rmWord p x * rmWord q x := by
    rw [hp, hq]
    simp [dotProduct, red]
  rw [self_orth] at h
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h

/-- The form: `phi c · phi c' = 2 cᵀ E₈ c'`. -/
theorem gram_phi (c c' : Fin 8 → ℤ) : phi c ⬝ᵥ phi c' = 2 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c')) := by
  unfold phi
  rw [← Matrix.mulVec_transpose rootB c', ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, gram_rootB,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- The combinations of the eight vectors are distinct. -/
theorem phi_injective : Function.Injective phi := by
  intro c c' h
  have hd : phi (c - c') = 0 := by
    simp only [phi, Matrix.sub_vecMul]
    exact sub_eq_zero.2 h
  have h2 : (2 : ℤ) • (CartanMatrix.E₈ *ᵥ (c - c')) = 0 := by
    have := congrArg (rootB *ᵥ ·) hd
    simp only [phi, Matrix.mulVec_zero] at this
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, gram_rootB, Matrix.smul_mulVec] at this
    exact this
  have h3 : CartanMatrix.E₈ *ᵥ (c - c') = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h4 : c - c' = 0 := by
    have := congrArg (e8Inv *ᵥ ·) h3
    simp only [Matrix.mulVec_mulVec, e8Inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    exact this
  exact sub_eq_zero.1 h4

/-- Every vector of `cA` is an integer combination of the eight vectors. -/
theorem phi_surjective {y : Fin 8 → ℤ} (hy : y ∈ cA) : ∃ c, phi c = y := by
  have hev : ∀ i, (2 : ℤ) ∣ (rootB *ᵥ y) i := fun i => even_dot (rootB_mem i) hy
  choose d hd using hev
  refine ⟨e8Inv *ᵥ d, ?_⟩
  have h2d : (2 : ℤ) • d = rootB *ᵥ y := by
    funext i
    simp [hd i]
  have key : (2 : ℤ) • (rootBᵀ *ᵥ (e8Inv *ᵥ d)) = (2 : ℤ) • y := by
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, h2d, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      rootB_recon, Matrix.smul_mulVec, Matrix.one_mulVec]
  unfold phi
  rw [← Matrix.mulVec_transpose]
  exact smul_right_injective (Fin 8 → ℤ) (two_ne_zero : (2 : ℤ) ≠ 0) key

/-- **E8 from the code.** Construction A of the rung-3 code, with half the dot product, is isometric to `ℤ⁸` with the
Cartan form of E8. That form has determinant `1`. -/
theorem constructionA_e8 :
    ∃ e : (Fin 8 → ℤ) ≃+ cA, (∀ c c', (e c : Fin 8 → ℤ) ⬝ᵥ (e c' : Fin 8 → ℤ) = 2 * (c ⬝ᵥ (CartanMatrix.E₈ *ᵥ c'))) ∧
      CartanMatrix.E₈.det = 1 := by
  let f : (Fin 8 → ℤ) →+ cA :=
    { toFun := fun c => ⟨phi c, phi_mem c⟩
      map_zero' := by ext; simp [phi]
      map_add' := by intro a b; ext; simp [phi, Matrix.add_vecMul] }
  have hbij : Function.Bijective f :=
    ⟨fun a b h => phi_injective (congrArg Subtype.val h), fun y => by
      obtain ⟨c, hc⟩ := phi_surjective y.2
      exact ⟨c, Subtype.ext hc⟩⟩
  exact ⟨AddEquiv.ofBijective f hbij, fun c c' => gram_phi c c', CartanMatrix.E₈_det⟩

/-- The point `x` as a point of the cube. -/
def cubeOf (x : Fin 8) : Cube 3 := fun k => ⟨x.val / 2 ^ k.val % 2, Nat.mod_lt _ two_pos⟩

/-- The point `a` as a vector over `ZMod 2`. -/
def vecOf (a : Fin 8) : Fin 3 → ZMod 2 := fun k => bitOf k a

/-- Row `a` of the code tensor at rung 3 is `−1` exactly where the word `(a, 0)` is `1`. -/
theorem code_row_word (a x : Fin 8) :
    code ℚ 3 (cubeOf a, cubeOf x) = if rmWord (vecOf a, 0) x = 1 then -1 else 1 := by
  set N : ℕ := ∑ k : Fin 3, (a.val / 2 ^ k.val % 2) * (x.val / 2 ^ k.val % 2) with hNdef
  have h1 : code ℚ 3 (cubeOf a, cubeOf x) = (-1) ^ N := by
    simp [code, cubeOf, hNdef]
  have h2 : rmWord (vecOf a, 0) x = (N : ZMod 2) := by
    simp [rmWord, vecOf, bitOf, hNdef]
  rw [h1, h2]
  rcases Nat.even_or_odd N with h | h
  · rw [Even.neg_one_pow h, if_neg]
    rw [ZMod.natCast_eq_one_iff_odd]
    exact Nat.not_odd_iff_even.2 h
  · rw [Odd.neg_one_pow h, if_pos ((ZMod.natCast_eq_one_iff_odd).2 h)]

end RH.OpenAIERH.Tensor
