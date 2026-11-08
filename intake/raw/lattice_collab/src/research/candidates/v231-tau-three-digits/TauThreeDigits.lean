import PageQuadratic
import ProductBlindness

/-!
# V231 three-digit carry law on the original octavians (structural only)

Unchanged original objects: `DesertOctavian.star`, `normSq`, `octConj`,
`Generations.octB`, `latticeVec`, `physicalVec` (`k/12`), `latticeN`, the V228
polarization `V228.polar u v = normSq (u + v) - normSq u - normSq v`, the V228
identity coordinate `V228.e0` (equal to the V224 `V224.e0`, `e0_eq_v224`) and the
supplier `latticeProduct` / `physical_latticeProduct` (`LatticeClosure`).

New definitions:
* `assoc a b c = (a ⋆ b) ⋆ c - a ⋆ (b ⋆ c)` (the associator vector);
* `mmul M P` for `2 × 2` matrices over `Fin 8 → R`, entries
  `(M P)ᵢⱼ = Mᵢ₀ ⋆ P₀ⱼ + Mᵢ₁ ⋆ P₁ⱼ` (literal left-to-right factor order);
* `A x = !![x, e0; e0, 0]` (the digit matrix);
* `Phi M = polar (assoc M₀₀ M₀₁ M₁₀) M₁₁`.

Results, over every commutative ring unless stated:
* (1) `tau_three_digits`: `-Phi (A a (A b A c)) = normSq b * normSq (assoc a b c)`,
  with the orientation `phi_right_orient`:
  `Phi (A a (A b A c)) = normSq b * polar (assoc a b c) (a ⋆ (b ⋆ c))`, and the
  carry vector `carry_vector_right`:
  `assoc (a ⋆ (b ⋆ c)) (a ⋆ b) (b ⋆ c) = (b ⋆ c) ⋆ ((assoc a b c ⋆ b) ⋆ a)`.
* (2) the other bracketing `tau_other_bracket`:
  `Phi ((A a A b) A c) = normSq b * normSq (assoc a b c)`, with orientation
  `phi_left_orient` (`polar (assoc a b c) ((a ⋆ b) ⋆ c)`), and the matrix
  difference `mmul_bracket_sub`: `(A a A b) A c - A a (A b A c) = !![assoc a b c, 0; 0, 0]`.
* (3) over `ℝ`: `0 ≤ -Phi`, with equality iff `b = 0 ∨ assoc a b c = 0`; on the
  original octavians `P c = physicalVec (latticeVec c)`, `-Phi` is the integer
  `latticeN d * latticeN (assocC c d e)` (`assocC` the coefficient associator
  built with `latticeProduct`), i.e. an integer multiple of `12 ^ 0`: no power
  of `12` remains in the physical normalization.
* (4) controls: `assoc a b c = 0` forces both carries to vanish; in particular
  when two digits coincide, or one digit is a scalar multiple of `e0`.

No normalization constant: the identity holds with the weighted `normSq` and its
polarization `polar = 2 · weightedInner` exactly as written.

This module is structural only: it moves no RH node and supplies no signed
bound, growing-height statement or RH implication. General length is not
addressed.
-/

namespace DesertOctavian.V231

open DesertOctavian
open DesertOctavian.V228

section Ring

variable {R : Type*} [CommRing R]

/-! ## Definitions -/

/-- The associator `(a ⋆ b) ⋆ c - a ⋆ (b ⋆ c)` of the original product. -/
def assoc (a b c : Fin 8 → R) : Fin 8 → R := star (star a b) c - star a (star b c)

/-- The `2 × 2` matrix product over the original product, literal factor order. -/
def mmul (M P : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : Matrix (Fin 2) (Fin 2) (Fin 8 → R) :=
  Matrix.of fun i j => star (M i 0) (P 0 j) + star (M i 1) (P 1 j)

/-- The digit matrix `[[x, e0], [e0, 0]]`. -/
def A (x : Fin 8 → R) : Matrix (Fin 2) (Fin 2) (Fin 8 → R) := !![x, e0; e0, 0]

/-- The carry functional `Phi M = polar (assoc M₀₀ M₀₁ M₁₀) M₁₁`. -/
def Phi (M : Matrix (Fin 2) (Fin 2) (Fin 8 → R)) : R :=
  polar (assoc (M 0 0) (M 0 1) (M 1 0)) (M 1 1)

theorem Phi_of (p q r s : Fin 8 → R) : Phi !![p, q; r, s] = polar (assoc p q r) s := rfl

/-- The V228 identity coordinate equals the V224 one. -/
theorem e0_eq_v224 : (V224.e0 : Fin 8 → R) = (e0 : Fin 8 → R) := by
  funext i
  fin_cases i <;> simp [V224.e0, V228.e0]

/-! ## Linear algebra of `star` and `polar` -/

theorem star_zero_left (w : Fin 8 → R) : star (0 : Fin 8 → R) w = 0 := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_zero_right (x : Fin 8 → R) : star x (0 : Fin 8 → R) = 0 := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_neg_left (x w : Fin 8 → R) : star (-x) w = -star x w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_neg_right (x w : Fin 8 → R) : star x (-w) = -star x w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_sub_left (x y w : Fin 8 → R) : star (x - y) w = star x w - star y w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_sub_right (x v w : Fin 8 → R) : star x (v - w) = star x v - star x w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem polar_comm (u v : Fin 8 → R) : polar u v = polar v u := by
  simp only [polar, add_comm u v]
  ring

theorem polar_add_left (x y w : Fin 8 → R) : polar (x + y) w = polar x w + polar y w := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.add_apply]
  ring

theorem polar_add_right (w x y : Fin 8 → R) : polar w (x + y) = polar w x + polar w y := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.add_apply]
  ring

theorem polar_sub_left (x y w : Fin 8 → R) : polar (x - y) w = polar x w - polar y w := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.sub_apply]
  ring

theorem polar_sub_right (w x y : Fin 8 → R) : polar w (x - y) = polar w x - polar w y := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.sub_apply]
  ring

theorem polar_neg_left (x w : Fin 8 → R) : polar (-x) w = -polar x w := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.neg_apply]
  ring

theorem polar_smul_right (r : R) (w x : Fin 8 → R) : polar w (r • x) = r * polar w x := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.smul_apply, smul_eq_mul]
  ring

theorem polar_zero_left (w : Fin 8 → R) : polar (0 : Fin 8 → R) w = 0 := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, Pi.zero_apply]
  ring

theorem polar_self (u : Fin 8 → R) : polar u u = 2 * normSq u := by
  simp only [polar, normSq, Pi.add_apply]
  ring

/-- Right adjoint `B(x a, y) = B(x, y ā)`. -/
theorem polar_star_adjoint_right (x a y : Fin 8 → R) :
    polar (star x a) y = polar x (star y (octConj a)) := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, star, octConj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Conjugation reverses the product. -/
theorem octConj_star (x y : Fin 8 → R) :
    octConj (star x y) = star (octConj y) (octConj x) := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- A vector with zero identity coordinate is skew against conjugation. -/
theorem polar_octConj_of_re_zero {X : Fin 8 → R} (hX : X 0 = 0) (w : Fin 8 → R) :
    polar X (octConj w) = -polar X w := by
  simp only [polar_eq_two_weightedInner, V133.weightedInner, octConj,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hX]
  ring

/-- Linearized V224 page quadratic: `a ⋆ b + b ⋆ a = 2a₀ b + 2b₀ a - B(a,b) e0`. -/
theorem star_anticomm (a b : Fin 8 → R) :
    star a b + star b a = (2 * a 0) • b + (2 * b 0) • a - polar a b • (e0 : Fin 8 → R) := by
  have hab := V224.star_quadratic (a + b)
  have ha := V224.star_quadratic a
  have hb := V224.star_quadratic b
  rw [e0_eq_v224] at hab ha hb
  rw [star_add_left, star_add_right, star_add_right] at hab
  funext i
  have h1 := congrFun hab i
  have h2 := congrFun ha i
  have h3 := congrFun hb i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
  rw [polar]
  linear_combination h1 - h2 - h3

/-! ## Alternative-algebra identities of the original product

Only `[x, y, x z] = [x, y, z] x` is checked on coordinates (one coordinate per
lemma); every other identity is derived from it, from the V224 page quadratic,
from `star_octConj_left`, the V228 right cancellation and polar lemmas, and
from conjugation. -/

theorem assoc_re (x y z : Fin 8 → R) : assoc x y z 0 = 0 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem octConj_eq (x : Fin 8 → R) : octConj x = (2 * x 0) • (e0 : Fin 8 → R) - x := by
  funext i
  fin_cases i
  · simp [octConj, e0]
    ring
  all_goals simp [octConj, e0]

theorem octConj_sub (x y : Fin 8 → R) : octConj (x - y) = octConj x - octConj y := by
  funext i
  fin_cases i <;>
    simp [octConj] <;> ring

/-- `w z̄ + z w̄ = B(z, w) e0`. -/
theorem star_octConj_sum (z w : Fin 8 → R) :
    star w (octConj z) + star z (octConj w) = polar z w • (e0 : Fin 8 → R) := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, polar, normSq, e0, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem star_sq (x : Fin 8 → R) :
    star x x = (2 * x 0) • x - normSq x • (e0 : Fin 8 → R) := by
  rw [V224.star_quadratic, e0_eq_v224]

/-- Left alternative law in the form `x (x y) = 2x₀ (x y) - N(x) y`. -/
theorem star_star_self_left (x y : Fin 8 → R) :
    star x (star x y) = (2 * x 0) • star x y - normSq x • y := by
  have h := star_octConj_left x y
  rw [octConj_eq, star_sub_left, star_smul_left, star_e0_left] at h
  rw [← h]
  abel

/-- Right alternative law in the form `(y x) x = 2x₀ (y x) - N(x) y`. -/
theorem star_star_self_right (y x : Fin 8 → R) :
    star (star y x) x = (2 * x 0) • star y x - normSq x • y := by
  have h := star_star_octConj_right y x
  rw [octConj_eq, star_sub_right, star_smul_right, star_e0_right] at h
  rw [← h]
  abel

theorem assoc_self_left (x y : Fin 8 → R) : assoc x x y = 0 := by
  rw [assoc, star_sq, star_sub_left, star_smul_left, star_smul_left, star_e0_left,
    star_star_self_left, sub_self]

theorem assoc_self_right (x y : Fin 8 → R) : assoc x y y = 0 := by
  rw [assoc, star_sq, star_sub_right, star_smul_right, star_smul_right, star_e0_right,
    star_star_self_right, sub_self]

theorem assoc_add_left (x y u v : Fin 8 → R) : assoc (x + y) u v = assoc x u v + assoc y u v := by
  simp only [assoc, star_add_left]
  abel

theorem assoc_add_mid (x u u' v : Fin 8 → R) :
    assoc x (u + u') v = assoc x u v + assoc x u' v := by
  simp only [assoc, star_add_left, star_add_right]
  abel

theorem assoc_add_right (x u v v' : Fin 8 → R) :
    assoc x u (v + v') = assoc x u v + assoc x u v' := by
  simp only [assoc, star_add_right]
  abel

theorem assoc_swap12 (x y z : Fin 8 → R) : assoc y x z = -assoc x y z := by
  have h := assoc_self_left (x + y) z
  rw [assoc_add_left, assoc_add_mid, assoc_add_mid] at h
  linear_combination h - assoc_self_left x z - assoc_self_left y z

theorem assoc_swap23 (x y z : Fin 8 → R) : assoc x z y = -assoc x y z := by
  have h := assoc_self_right x (y + z)
  rw [assoc_add_mid, assoc_add_right, assoc_add_right] at h
  linear_combination h - assoc_self_right x y - assoc_self_right x z

theorem assoc_cyclic (x y z : Fin 8 → R) : assoc x y z = assoc y z x := by
  rw [assoc_swap23 y x z, assoc_swap12 x y z, neg_neg]

theorem assoc_flexible (x y : Fin 8 → R) : assoc x y x = 0 := by
  rw [assoc_swap23, assoc_self_left, neg_zero]

theorem assoc_swap13 (x y z : Fin 8 → R) : assoc z y x = -assoc x y z := by
  rw [assoc_cyclic z y x, assoc_swap12 x y z]

/-- Conjugation reverses the associator: `conj [x,y,z] = -[z̄, ȳ, x̄]`. -/
theorem octConj_assoc (x y z : Fin 8 → R) :
    octConj (assoc x y z) = -assoc (octConj z) (octConj y) (octConj x) := by
  rw [assoc, assoc, octConj_sub, octConj_star, octConj_star, octConj_star, octConj_star,
    neg_sub]

theorem assoc_mul_left_right_0 (x y z : Fin 8 → R) :
    assoc x y (star x z) 0 = star (assoc x y z) x 0 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_1 (x y z : Fin 8 → R) :
    assoc x y (star x z) 1 = star (assoc x y z) x 1 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_2 (x y z : Fin 8 → R) :
    assoc x y (star x z) 2 = star (assoc x y z) x 2 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_3 (x y z : Fin 8 → R) :
    assoc x y (star x z) 3 = star (assoc x y z) x 3 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_4 (x y z : Fin 8 → R) :
    assoc x y (star x z) 4 = star (assoc x y z) x 4 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_5 (x y z : Fin 8 → R) :
    assoc x y (star x z) 5 = star (assoc x y z) x 5 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_6 (x y z : Fin 8 → R) :
    assoc x y (star x z) 6 = star (assoc x y z) x 6 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem assoc_mul_left_right_7 (x y z : Fin 8 → R) :
    assoc x y (star x z) 7 = star (assoc x y z) x 7 := by
  simp only [assoc, star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- `[x, y, x z] = [x, y, z] x` (checked one coordinate at a time). -/
theorem assoc_mul_left_right (x y z : Fin 8 → R) :
    assoc x y (star x z) = star (assoc x y z) x := by
  funext i
  fin_cases i
  · exact assoc_mul_left_right_0 x y z
  · exact assoc_mul_left_right_1 x y z
  · exact assoc_mul_left_right_2 x y z
  · exact assoc_mul_left_right_3 x y z
  · exact assoc_mul_left_right_4 x y z
  · exact assoc_mul_left_right_5 x y z
  · exact assoc_mul_left_right_6 x y z
  · exact assoc_mul_left_right_7 x y z

/-- `[z x, y, x] = -x [x, y, z]` (conjugate of `assoc_mul_left_right`). -/
theorem assoc_mul_first_last (x y z : Fin 8 → R) :
    assoc (star z x) y x = -star x (assoc x y z) := by
  have h := congrArg octConj
    (assoc_mul_left_right (octConj x) (octConj y) (octConj z))
  simp only [octConj_assoc, octConj_star, octConj_involutive] at h
  rw [assoc_swap13 x y z, star_neg_right, star_neg_right, neg_neg] at h
  rw [← h, neg_neg]

/-- `[x, y, z x] = x [x, y, z]`. -/
theorem assoc_mul_right_right (x y z : Fin 8 → R) :
    assoc x y (star z x) = star x (assoc x y z) := by
  rw [← assoc_cyclic (star z x) x y, assoc_swap23 (star z x) y x, assoc_mul_first_last, neg_neg]

/-- `[z x, x, y] = x [x, y, z]`. -/
theorem assoc_mul_first_mid (x y z : Fin 8 → R) :
    assoc (star z x) x y = star x (assoc x y z) := by
  rw [assoc_cyclic (star z x) x y, assoc_mul_right_right]

/-- `[x z, x, y] = [y, z, x] x`. -/
theorem assoc_mul_first_mid' (x y z : Fin 8 → R) :
    assoc (star x z) x y = star (assoc y z x) x := by
  rw [assoc_cyclic (star x z) x y, assoc_mul_left_right, ← assoc_cyclic x y z]

/-- Linearized multiplicativity: `B(p q, r s) + B(p s, r q) = B(p, r) B(q, s)`. -/
theorem polar_star_linearized (p q r s : Fin 8 → R) :
    polar (star p q) (star r s) + polar (star p s) (star r q) = polar p r * polar q s := by
  have h := polar_star_right_both p r (q + s)
  rw [star_add_right, star_add_right, polar_add_left, polar_add_right, polar_add_right,
    polar_star_right_both, polar_star_right_both] at h
  have hn : normSq (q + s) = polar q s + normSq q + normSq s := by
    rw [polar]; ring
  rw [hn] at h
  linear_combination h

/-- The associator form `B([x,y,z], w)` is alternating in its last two slots. -/
theorem polar_assoc_swap (x y z w : Fin 8 → R) :
    polar (assoc x y z) w = -polar (assoc x y w) z := by
  have h1 := polar_star_adjoint_right (star x y) z w
  have h2 := polar_star_adjoint_right (star x y) w z
  have h3 := polar_star_adjoint x (star y z) w
  have h4 := polar_star_adjoint x (star y w) z
  have h5 := polar_star_linearized y z (octConj x) w
  have h7 : polar (star x y) e0 = polar y (octConj x) := by
    rw [polar_star_adjoint, star_e0_right]
  have h8 : polar (star x y) (star w (octConj z)) + polar (star x y) (star z (octConj w)) =
      polar z w * polar y (octConj x) := by
    rw [← polar_add_right, star_octConj_sum, polar_smul_right, h7]
  rw [assoc, assoc, polar_sub_left, polar_sub_left]
  linear_combination h1 + h2 - h3 - h4 + h8 - h5

/-! ## Orthogonality of the associator -/

section Orth

variable (a b c : Fin 8 → R)

theorem polar_assoc_first : polar (assoc a b c) a = 0 := by
  rw [polar_assoc_swap, assoc_flexible, polar_zero_left, neg_zero]

theorem polar_assoc_second : polar (assoc a b c) b = 0 := by
  rw [polar_assoc_swap, assoc_self_right, polar_zero_left, neg_zero]

theorem polar_assoc_third : polar (assoc a b c) c = 0 := by
  rw [assoc_cyclic, assoc_cyclic, polar_assoc_swap, assoc_flexible, polar_zero_left, neg_zero]

theorem polar_star_e0_right' (x y : Fin 8 → R) : polar (star x y) y = polar x e0 * normSq y := by
  have h := polar_star_right_both x e0 y
  rwa [star_e0_left] at h

theorem polar_star_e0_left' (x y : Fin 8 → R) : polar (star x y) x = normSq x * polar y e0 := by
  have h := polar_star_left_both x y e0
  rwa [star_e0_right] at h

theorem polar_assoc_bc : polar (assoc a b c) (star b c) = 0 := by
  have h1 : polar (star (star a b) c) (star b c) = polar a e0 * normSq b * normSq c := by
    rw [polar_star_right_both, polar_star_e0_right']
  have h2 : polar (star a (star b c)) (star b c) = polar a e0 * normSq b * normSq c := by
    rw [polar_star_e0_right', normSq_star]
    ring
  rw [assoc, polar_sub_left, h1, h2, sub_self]

theorem polar_assoc_ab : polar (assoc a b c) (star a b) = 0 := by
  have h1 : polar (star (star a b) c) (star a b) = normSq a * normSq b * polar c e0 := by
    rw [polar_star_e0_left', normSq_star]
  have h2 : polar (star a (star b c)) (star a b) = normSq a * normSq b * polar c e0 := by
    rw [polar_star_left_both, polar_star_e0_left']
    ring
  rw [assoc, polar_sub_left, h1, h2, sub_self]

theorem polar_assoc_ac : polar (assoc a b c) (star a c) = 0 := by
  have h1 : polar (star (star a b) c) (star a c) = normSq a * polar b e0 * normSq c := by
    rw [polar_star_right_both, polar_star_e0_left']
  have h2 : polar (star a (star b c)) (star a c) = normSq a * polar b e0 * normSq c := by
    rw [polar_star_left_both, polar_star_e0_right']
    ring
  rw [assoc, polar_sub_left, h1, h2, sub_self]

/-- `B([a,b,c], a (b c)) = -N([a,b,c])`. -/
theorem polar_assoc_right_product :
    polar (assoc a b c) (star a (star b c)) = -normSq (assoc a b c) := by
  have hN : normSq (star (star a b) c) = normSq (star a (star b c)) := by
    rw [normSq_star, normSq_star, normSq_star, normSq_star]
    ring
  have h : polar (assoc a b c) (star a (star b c)) =
      normSq (star (star a b) c) - normSq (assoc a b c) - normSq (star a (star b c)) := by
    rw [polar, assoc, sub_add_cancel]
  rw [h, hN]
  ring

/-- `B([a,b,c], (a b) c) = N([a,b,c])`. -/
theorem polar_assoc_left_product :
    polar (assoc a b c) (star (star a b) c) = normSq (assoc a b c) := by
  have hsplit : star (star a b) c = assoc a b c + star a (star b c) := by
    rw [assoc, sub_add_cancel]
  rw [hsplit, polar_add_right, polar_self, polar_assoc_right_product]
  ring

/-- `B([a,b,c], b (a c)) = -B([a,b,c], a (b c))`. -/
theorem polar_assoc_bac :
    polar (assoc a b c) (star b (star a c)) = -polar (assoc a b c) (star a (star b c)) := by
  have hsum : star a (star b c) + star b (star a c) = star (star a b + star b a) c := by
    have h1 : star (star a b) c = star a (star b c) + assoc a b c := by
      rw [assoc]; abel
    have h2 : star (star b a) c = star b (star a c) + assoc b a c := by
      rw [assoc]; abel
    rw [star_add_left, h1, h2, assoc_swap12 a b c]
    abel
  have hexp : star (star a b + star b a) c =
      (2 * a 0) • star b c + (2 * b 0) • star a c - polar a b • c := by
    rw [star_anticomm, star_sub_left, star_add_left, star_smul_left, star_smul_left,
      star_smul_left, star_e0_left]
  have hzero : polar (assoc a b c) (star (star a b + star b a) c) = 0 := by
    rw [hexp, polar_sub_right, polar_add_right, polar_smul_right, polar_smul_right,
      polar_smul_right, polar_assoc_bc, polar_assoc_ac, polar_assoc_third]
    ring
  have h := congrArg (polar (assoc a b c)) hsum
  rw [polar_add_right, hzero] at h
  linear_combination h

/-- `B([a,b,c], (a c) b) = -B([a,b,c], (a b) c)`. -/
theorem polar_assoc_acb :
    polar (assoc a b c) (star (star a c) b) = -polar (assoc a b c) (star (star a b) c) := by
  have hsum : star (star a c) b + star (star a b) c = star a (star c b + star b c) := by
    have h1 : star (star a c) b = star a (star c b) + assoc a c b := by
      rw [assoc]; abel
    have h2 : star (star a b) c = star a (star b c) + assoc a b c := by
      rw [assoc]; abel
    rw [star_add_right, h1, h2, assoc_swap23 a b c]
    abel
  have hexp : star a (star c b + star b c) =
      (2 * c 0) • star a b + (2 * b 0) • star a c - polar c b • a := by
    rw [star_anticomm, star_sub_right, star_add_right, star_smul_right, star_smul_right,
      star_smul_right, star_e0_right]
  have hzero : polar (assoc a b c) (star a (star c b + star b c)) = 0 := by
    rw [hexp, polar_sub_right, polar_add_right, polar_smul_right, polar_smul_right,
      polar_smul_right, polar_assoc_ab, polar_assoc_ac, polar_assoc_first]
    ring
  have h := congrArg (polar (assoc a b c)) hsum
  rw [polar_add_right, hzero] at h
  linear_combination h

end Orth

/-! ## The matrix products -/

theorem mmul_digits (b c : Fin 8 → R) :
    mmul (A b) (A c) = !![star b c + e0, b; c, e0] := by
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [mmul, A, star_e0_left, star_e0_right, star_zero_right]

theorem mmul_right_eq (a b c : Fin 8 → R) :
    mmul (A a) (mmul (A b) (A c)) =
      !![star a (star b c) + a + c, star a b + e0; star b c + e0, b] := by
  rw [mmul_digits]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [mmul, A, star_e0_left, star_e0_right, star_zero_left, star_add_right, add_assoc]

theorem mmul_left_eq (a b c : Fin 8 → R) :
    mmul (mmul (A a) (A b)) (A c) =
      !![star (star a b) c + a + c, star a b + e0; star b c + e0, b] := by
  rw [mmul_digits]
  ext i j : 2
  fin_cases i <;> fin_cases j <;>
    simp [mmul, A, star_e0_left, star_e0_right, star_zero_right, star_add_left,
      add_comm, add_left_comm]

/-- The two bracketings differ exactly by the associator in the corner. -/
theorem mmul_bracket_sub (a b c : Fin 8 → R) :
    mmul (mmul (A a) (A b)) (A c) - mmul (A a) (mmul (A b) (A c)) =
      !![assoc a b c, 0; 0, 0] := by
  rw [mmul_left_eq, mmul_right_eq]
  ext i j : 2
  fin_cases i <;> fin_cases j <;> simp [assoc]

theorem assoc_e0_mid_right (x u v : Fin 8 → R) : assoc x (u + e0) (v + e0) = assoc x u v := by
  simp only [assoc, star_add_left, star_add_right, star_e0_left, star_e0_right]
  abel

/-! ## The three terms -/

section Terms

variable (a b c : Fin 8 → R)

theorem term_a_zero : polar (assoc a (star a b) (star b c)) b = 0 := by
  rw [polar_assoc_swap, assoc_swap23, assoc_mul_left_right, assoc_self_right, star_zero_left,
    neg_zero, polar_zero_left, neg_zero]

theorem term_c_reduce : assoc c (star a b) b = star b (assoc b c a) := by
  rw [← assoc_cyclic b c (star a b), assoc_mul_right_right]

theorem term_c_zero : polar (assoc c (star a b) (star b c)) b = 0 := by
  rw [polar_assoc_swap, term_c_reduce, polar_star_left_both, polar_assoc_swap, assoc_self_right,
    polar_zero_left, neg_zero, mul_zero, neg_zero]

/-- The carry vector of the right bracketing:
`[a (b c), a b, b c] = (b c) ((([a,b,c]) b) a)`. -/
theorem carry_vector_right :
    assoc (star a (star b c)) (star a b) (star b c) =
      star (star b c) (star (star (assoc a b c) b) a) := by
  have h1 : assoc (star b c) (star a b) a = -star (star (assoc a b c) b) a := by
    rw [← assoc_cyclic a (star b c) (star a b), assoc_mul_left_right,
      ← assoc_cyclic b a (star b c), assoc_mul_left_right, assoc_swap12 a b c, star_neg_left,
      star_neg_left]
  rw [assoc_mul_first_last, h1, star_neg_right, neg_neg]

/-- The carry vector of the left bracketing:
`[(a b) c, a b, b c] = (c (b [a,b,c])) (a b)`. -/
theorem carry_vector_left :
    assoc (star (star a b) c) (star a b) (star b c) =
      star (star c (star b (assoc a b c))) (star a b) := by
  rw [assoc_mul_first_mid', assoc_mul_first_mid, term_c_reduce, ← assoc_cyclic a b c]

theorem term_main_right :
    polar (assoc (star a (star b c)) (star a b) (star b c)) b =
      normSq b * polar (assoc a b c) (star a (star b c)) := by
  have hv : star (octConj (star b c)) b = normSq b • octConj c := by
    have h := star_star_octConj_right (octConj c) (octConj b)
    rw [octConj_involutive, normSq_octConj] at h
    rw [octConj_star, h]
  have hw : star (star (octConj c) (octConj a)) (octConj b) =
      octConj (star b (star a c)) := by
    rw [octConj_star, octConj_star]
  rw [carry_vector_right, polar_star_adjoint, hv, polar_smul_right,
    polar_star_adjoint_right, polar_star_adjoint_right, hw,
    polar_octConj_of_re_zero (assoc_re a b c), polar_assoc_bac]
  ring

theorem term_main_left :
    polar (assoc (star (star a b) c) (star a b) (star b c)) b =
      normSq b * polar (assoc a b c) (star (star a b) c) := by
  have hu : star b (octConj (star a b)) = normSq b • octConj a := by
    rw [octConj_star, star_octConj_right]
  have hw : star (octConj b) (star (octConj c) (octConj a)) =
      octConj (star (star a c) b) := by
    rw [octConj_star, octConj_star]
  rw [carry_vector_left, polar_star_adjoint_right, hu, polar_smul_right,
    polar_star_adjoint, polar_star_adjoint, hw,
    polar_octConj_of_re_zero (assoc_re a b c), polar_assoc_acb]
  ring

end Terms

/-! ## (1), (2) The three-digit carry law -/

section Main

variable (a b c : Fin 8 → R)

theorem phi_right_terms :
    Phi (mmul (A a) (mmul (A b) (A c))) =
      polar (assoc (star a (star b c)) (star a b) (star b c)) b +
        polar (assoc a (star a b) (star b c)) b +
          polar (assoc c (star a b) (star b c)) b := by
  rw [mmul_right_eq, Phi_of, assoc_e0_mid_right, assoc_add_left, assoc_add_left, polar_add_left,
    polar_add_left]

theorem phi_left_terms :
    Phi (mmul (mmul (A a) (A b)) (A c)) =
      polar (assoc (star (star a b) c) (star a b) (star b c)) b +
        polar (assoc a (star a b) (star b c)) b +
          polar (assoc c (star a b) (star b c)) b := by
  rw [mmul_left_eq, Phi_of, assoc_e0_mid_right, assoc_add_left, assoc_add_left, polar_add_left,
    polar_add_left]

/-- Orientation of the right-bracketed carry against the associator vector. -/
theorem phi_right_orient :
    Phi (mmul (A a) (mmul (A b) (A c))) =
      normSq b * polar (assoc a b c) (star a (star b c)) := by
  rw [phi_right_terms, term_main_right, term_a_zero, term_c_zero]
  ring

/-- Orientation of the left-bracketed carry against the associator vector. -/
theorem phi_left_orient :
    Phi (mmul (mmul (A a) (A b)) (A c)) =
      normSq b * polar (assoc a b c) (star (star a b) c) := by
  rw [phi_left_terms, term_main_left, term_a_zero, term_c_zero]
  ring

/-- (1) TauThreeDigits: `-Phi(A a (A b A c)) = N(b) N([a,b,c])`. -/
theorem tau_three_digits :
    -Phi (mmul (A a) (mmul (A b) (A c))) = normSq b * normSq (assoc a b c) := by
  rw [phi_right_orient, polar_assoc_right_product]
  ring

/-- (2) The other bracketing: `Phi((A a A b) A c) = N(b) N([a,b,c])`. -/
theorem tau_other_bracket :
    Phi (mmul (mmul (A a) (A b)) (A c)) = normSq b * normSq (assoc a b c) := by
  rw [phi_left_orient, polar_assoc_left_product]

/-- The two bracketings are opposite. -/
theorem phi_bracket_neg :
    Phi (mmul (mmul (A a) (A b)) (A c)) = -Phi (mmul (A a) (mmul (A b) (A c))) := by
  rw [tau_other_bracket, tau_three_digits]

/-! ## (4) Controls -/

theorem carry_zero_of_assoc_zero (h : assoc a b c = 0) :
    Phi (mmul (A a) (mmul (A b) (A c))) = 0 ∧ Phi (mmul (mmul (A a) (A b)) (A c)) = 0 := by
  rw [phi_right_orient, phi_left_orient, h, polar_zero_left, polar_zero_left, mul_zero]
  exact ⟨rfl, rfl⟩

theorem assoc_scalar_left (r : R) : assoc (r • (e0 : Fin 8 → R)) b c = 0 := by
  simp only [assoc, star_smul_left, star_e0_left, sub_self]

theorem assoc_scalar_mid (r : R) : assoc a (r • (e0 : Fin 8 → R)) c = 0 := by
  simp only [assoc, star_smul_left, star_smul_right, star_e0_left, star_e0_right, sub_self]

theorem assoc_scalar_right (r : R) : assoc a b (r • (e0 : Fin 8 → R)) = 0 := by
  simp only [assoc, star_smul_right, star_e0_right, sub_self]

/-- The carry vanishes when two digits coincide or one digit is a scalar multiple of `e0`. -/
theorem carry_zero_controls
    (h : a = b ∨ b = c ∨ a = c ∨ (∃ r : R, a = r • e0) ∨ (∃ r : R, b = r • e0) ∨
      (∃ r : R, c = r • e0)) :
    Phi (mmul (A a) (mmul (A b) (A c))) = 0 ∧ Phi (mmul (mmul (A a) (A b)) (A c)) = 0 := by
  apply carry_zero_of_assoc_zero
  rcases h with h | h | h | ⟨r, h⟩ | ⟨r, h⟩ | ⟨r, h⟩
  · rw [h, assoc_self_left]
  · rw [h, assoc_self_right]
  · rw [h, assoc_flexible]
  · rw [h, assoc_scalar_left]
  · rw [h, assoc_scalar_mid]
  · rw [h, assoc_scalar_right]

end Main

end Ring

/-! ## (3) Real positivity -/

section Real

variable (a b c : VecR)

theorem tau_three_digits_nonneg : 0 ≤ -Phi (mmul (A a) (mmul (A b) (A c))) := by
  rw [tau_three_digits]
  exact mul_nonneg (normSq_nonneg b) (normSq_nonneg _)

theorem tau_three_digits_eq_zero_iff :
    -Phi (mmul (A a) (mmul (A b) (A c))) = 0 ↔ b = 0 ∨ assoc a b c = 0 := by
  rw [tau_three_digits, mul_eq_zero, normSq_eq_zero_iff, normSq_eq_zero_iff]

theorem tau_other_bracket_nonneg : 0 ≤ Phi (mmul (mmul (A a) (A b)) (A c)) := by
  rw [tau_other_bracket]
  exact mul_nonneg (normSq_nonneg b) (normSq_nonneg _)

theorem tau_other_bracket_eq_zero_iff :
    Phi (mmul (mmul (A a) (A b)) (A c)) = 0 ↔ b = 0 ∨ assoc a b c = 0 := by
  rw [tau_other_bracket, mul_eq_zero, normSq_eq_zero_iff, normSq_eq_zero_iff]

end Real

/-! ## (3) The original octavians: integral normalization -/

section Octavian

/-- The coefficient associator built with the original lattice product. -/
def assocC (c d e : VecZ) : VecZ :=
  latticeProduct (latticeProduct c d) e - latticeProduct c (latticeProduct d e)

theorem latticeVec_sub (c d : VecZ) : latticeVec (c - d) = latticeVec c - latticeVec d := by
  funext i
  simp only [latticeVec, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem physicalVec_sub (k l : VecZ) : physicalVec (k - l) = physicalVec k - physicalVec l := by
  funext i
  simp only [physicalVec, castZ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Int.cast_sub]
  ring

/-- The associator of three original octavians is the original octavian `assocC`. -/
theorem assoc_phys (c d e : VecZ) :
    assoc (physicalVec (latticeVec c)) (physicalVec (latticeVec d))
        (physicalVec (latticeVec e)) =
      physicalVec (latticeVec (assocC c d e)) := by
  rw [assoc, physical_latticeProduct, physical_latticeProduct, physical_latticeProduct,
    physical_latticeProduct, assocC, latticeVec_sub, physicalVec_sub]

theorem latticeN_eq_zero_iff (c : VecZ) : latticeN c = 0 ↔ c = 0 := by
  constructor
  · intro h
    have h' : normSq (physicalVec (latticeVec c)) = 0 := by
      rw [latticeN_eval, h, Int.cast_zero]
    rw [normSq_eq_zero_iff] at h'
    apply phys_injective
    rw [h']
    funext i
    simp [physicalVec, castZ, latticeVec]
  · rintro rfl
    simp [latticeN]

/-- (3) On the original octavians `P c = physicalVec (latticeVec c)`, the three-digit
carry is the integer `latticeN d * latticeN (assocC c d e)` (`= 12 ^ 0 *` that integer). -/
theorem tau_three_digits_octavian (c d e : VecZ) :
    -Phi (mmul (A (physicalVec (latticeVec c)))
        (mmul (A (physicalVec (latticeVec d))) (A (physicalVec (latticeVec e))))) =
      ((latticeN d * latticeN (assocC c d e) : ℤ) : ℝ) := by
  rw [tau_three_digits, assoc_phys, latticeN_eval, latticeN_eval, Int.cast_mul]

theorem tau_other_bracket_octavian (c d e : VecZ) :
    Phi (mmul (mmul (A (physicalVec (latticeVec c))) (A (physicalVec (latticeVec d))))
        (A (physicalVec (latticeVec e)))) =
      ((latticeN d * latticeN (assocC c d e) : ℤ) : ℝ) := by
  rw [tau_other_bracket, assoc_phys, latticeN_eval, latticeN_eval, Int.cast_mul]

theorem tau_octavian_integer_nonneg (c d e : VecZ) :
    0 ≤ latticeN d * latticeN (assocC c d e) := by
  have h := tau_three_digits_nonneg (physicalVec (latticeVec c)) (physicalVec (latticeVec d))
    (physicalVec (latticeVec e))
  rw [tau_three_digits_octavian] at h
  exact_mod_cast h

theorem tau_octavian_integer_eq_zero_iff (c d e : VecZ) :
    latticeN d * latticeN (assocC c d e) = 0 ↔ d = 0 ∨ assocC c d e = 0 := by
  rw [mul_eq_zero, latticeN_eq_zero_iff, latticeN_eq_zero_iff]

end Octavian

end DesertOctavian.V231
