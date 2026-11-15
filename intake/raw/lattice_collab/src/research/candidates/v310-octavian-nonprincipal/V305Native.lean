import LatticeClosure
import LatticeIntegral

/-!
V310 native foundations for the one-sided multiplication images of the existing coefficient
lattice `VecZ` with the existing `DesertOctavian.latticeProduct` and `DesertOctavian.latticeN`.
Everything is derived through the existing embedding `physicalVec ∘ latticeVec` and the existing
product and norm bridges. Structural facts only.
-/
noncomputable section
namespace DesertOctavian.V305Nonprincipal
open DesertOctavian
open scoped BigOperators

/-- The existing physical embedding `octB/12` of native coefficients. -/
abbrev phys (a : VecZ) : VecR := physicalVec (latticeVec a)

theorem ext8 {α : Type*} {u v : Fin 8 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) (h7 : u 7 = v 7) :
    u = v := by
  funext s
  fin_cases s <;> assumption

/-! ### Raw real algebra (coordinate identities of the existing `star`) -/

def one : VecR := ![1, 0, 0, 0, 0, 0, 0, 0]
def E1 : VecR := ![0, 1, 0, 0, 0, 0, 0, 0]
def E2 : VecR := ![0, 0, 1, 0, 0, 0, 0, 0]
def E4 : VecR := ![0, 0, 0, 0, 1, 0, 0, 0]
def Cr : VecR := ![20, 0, 0, 0, 1, 0, 0, 0]

theorem star_add_left (u v w : VecR) : star (u + v) w = star u w + star v w := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

theorem star_sub_right (u v w : VecR) : star u (v - w) = star u v - star u w := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

theorem star_one_left (v : VecR) : star one v = v := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem star_one_right (u : VecR) : star u one = u := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Literal anti-multiplicativity of the raw conjugation. -/
theorem octConj_star (u v : VecR) : octConj (star u v) = star (octConj v) (octConj u) := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, octConj, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem star_star_octConj (u v : VecR) : star (star v u) (octConj u) = normSq u • v := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, octConj, normSq, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem star_octConj_star (u v : VecR) : star (star v (octConj u)) u = normSq u • v := by
  simpa only [octConj_involutive, normSq_octConj] using star_star_octConj (octConj u) v

theorem normSq_sub_le (A B : VecR) : normSq (A - B) ≤ 2 * normSq A + 2 * normSq B := by
  have h : normSq (A - B) + normSq (A + B) = 2 * normSq A + 2 * normSq B := by
    simp only [normSq, Pi.sub_apply, Pi.add_apply]
    ring
  linarith [normSq_nonneg (A + B)]

theorem star_Cr (y : VecR) : star Cr y = (20 : ℝ) • y + star E4 y := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, Cr, E4, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem normSq_E4 : normSq E4 = 1 := by
  simp only [normSq, E4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The associator `[E4, a, E1]` of the existing raw product, for every real `a`. -/
theorem assoc_E4_E1 (a : VecR) :
    star (star E4 a) E1 - star E4 (star a E1) =
      ![0, 0, -4 * a 7, 2 * a 6, 0, 0, -4 * a 3, 2 * a 2] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, E4, E1, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

/-- The associator `[E4, a, E2]` of the existing raw product, for every real `a`. -/
theorem assoc_E4_E2 (a : VecR) :
    star (star E4 a) E2 - star E4 (star a E2) =
      ![0, 6 * a 7, 0, 2 * a 5, 0, -6 * a 3, 0, -2 * a 1] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, E4, E2, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

/-! ### The embedding `phys` -/

theorem latticeVec_coords (a : VecZ) :
    latticeVec a = ![6 * a 0, 3 * a 1, 2 * a 2, 3 * a 1 - 8 * a 2 + 2 * a 3, 6 * a 2 + 12 * a 4,
      -3 * a 1 + 24 * a 3 + 6 * a 5, 6 * a 0 - 8 * a 2 + 32 * a 3 + 12 * a 6,
      3 * a 1 - 8 * a 2 + 6 * a 3 - 6 * a 5 + 12 * a 7] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [latticeVec_apply, Generations.octB, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

theorem latticeVec_injective : Function.Injective latticeVec := by
  intro a d h
  rw [latticeVec_coords, latticeVec_coords] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega

theorem latticeVec_add (a d : VecZ) : latticeVec (a + d) = latticeVec a + latticeVec d := by
  funext s
  show ∑ t : Fin 8, (a t + d t) * Generations.octB t s =
    ∑ t : Fin 8, a t * Generations.octB t s + ∑ t : Fin 8, d t * Generations.octB t s
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => add_mul _ _ _

theorem latticeVec_zsmul (n : ℤ) (a : VecZ) : latticeVec (n • a) = n • latticeVec a := by
  funext s
  show ∑ t : Fin 8, (n * a t) * Generations.octB t s = n * ∑ t : Fin 8, a t * Generations.octB t s
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_assoc _ _ _

theorem latticeVec_zero : latticeVec 0 = 0 := by
  funext s
  simp [latticeVec]

theorem physicalVec_add (k l : VecZ) : physicalVec (k + l) = physicalVec k + physicalVec l := by
  funext s
  show (1 / 12 : ℝ) * ((k s + l s : ℤ) : ℝ) =
    (1 / 12 : ℝ) * ((k s : ℤ) : ℝ) + (1 / 12 : ℝ) * ((l s : ℤ) : ℝ)
  push_cast
  ring

theorem physicalVec_zsmul (n : ℤ) (k : VecZ) : physicalVec (n • k) = (n : ℝ) • physicalVec k := by
  funext s
  show (1 / 12 : ℝ) * ((n * k s : ℤ) : ℝ) = (n : ℝ) * ((1 / 12 : ℝ) * ((k s : ℤ) : ℝ))
  push_cast
  ring

theorem physicalVec_injective : Function.Injective physicalVec := by
  intro k l h
  funext s
  have hs : (1 / 12 : ℝ) * ((k s : ℤ) : ℝ) = (1 / 12 : ℝ) * ((l s : ℤ) : ℝ) := congrFun h s
  have h2 : ((k s : ℤ) : ℝ) = ((l s : ℤ) : ℝ) := by linarith
  exact_mod_cast h2

theorem phys_apply (a : VecZ) (s : Fin 8) :
    phys a s = (1 / 12 : ℝ) * ((latticeVec a s : ℤ) : ℝ) := rfl

theorem phys_injective : Function.Injective phys :=
  fun _ _ h => latticeVec_injective (physicalVec_injective h)

theorem phys_add (a d : VecZ) : phys (a + d) = phys a + phys d := by
  show physicalVec (latticeVec (a + d)) = physicalVec (latticeVec a) + physicalVec (latticeVec d)
  rw [latticeVec_add, physicalVec_add]

theorem phys_zsmul (n : ℤ) (a : VecZ) : phys (n • a) = (n : ℝ) • phys a := by
  show physicalVec (latticeVec (n • a)) = (n : ℝ) • physicalVec (latticeVec a)
  rw [latticeVec_zsmul, physicalVec_zsmul]

theorem phys_zero : phys 0 = 0 := by
  funext s
  rw [phys_apply, latticeVec_zero]
  simp

theorem phys_sub (a d : VecZ) : phys (a - d) = phys a - phys d := by
  have h := phys_add (a - d) d
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The existing product bridge, in `phys` form. -/
theorem phys_mul (a d : VecZ) : star (phys a) (phys d) = phys (latticeProduct a d) :=
  physical_latticeProduct a d

theorem physicalVec_conjZ (k : VecZ) : physicalVec (conjZ k) = octConj (physicalVec k) := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [physicalVec, castZ, conjZ, octConj, Pi.smul_apply, smul_eq_mul, Int.cast_neg,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem phys_conj (a : VecZ) : phys (conjCoefficients a) = octConj (phys a) := by
  show physicalVec (latticeVec (conjCoefficients a)) = octConj (physicalVec (latticeVec a))
  rw [latticeVec_conj, physicalVec_conjZ]

/-! ### Literal native elements -/

def e : VecZ := ![2, 0, 0, 0, 0, 0, -1, 0]
def i : VecZ := ![0, 1, 0, 0, 0, 0, 0, 0]
def j : VecZ := ![0, 0, 0, 0, 1, 0, 0, 0]
def b : VecZ := ![2, 1, 0, 0, 1, 0, -1, 0]
def c : VecZ := ![40, 0, 0, 0, 1, 0, -20, 0]
def c2 : VecZ := ![2, -1, 0, 0, -1, 0, -1, 0]
def c3 : VecZ := ![40, 0, 0, 0, -1, 0, -20, 0]
def t1 : VecZ := ![0, 4, 0, -6, 0, 26, 16, 15]
def t2 : VecZ := ![0, 0, 6, 24, -3, -96, -60, -56]

theorem phys_e : phys e = one := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [phys_apply, latticeVec_coords] <;>
    simp only [e, one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

theorem phys_j : phys j = E4 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [phys_apply, latticeVec_coords] <;>
    simp only [j, E4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

theorem phys_c : phys c = Cr := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [phys_apply, latticeVec_coords] <;>
    simp only [c, Cr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

theorem phys_t1 : phys t1 = E1 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [phys_apply, latticeVec_coords] <;>
    simp only [t1, E1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

theorem phys_t2 : phys t2 = E2 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [phys_apply, latticeVec_coords] <;>
    simp only [t2, E2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> norm_num

theorem latticeN_e : latticeN e = 1 := by decide
theorem latticeN_j : latticeN j = 1 := by decide
theorem latticeN_b : latticeN b = 3 := by decide
theorem latticeN_c : latticeN c = 401 := by decide
theorem latticeN_c2 : latticeN c2 = 3 := by decide
theorem latticeN_c3 : latticeN c3 = 401 := by decide
theorem latticeN_t1 : latticeN t1 = 2 := by decide
theorem latticeN_t2 : latticeN t2 = 3 := by decide
theorem coprime_3_401 : Nat.Coprime 3 401 := by decide

theorem conj_b : conjCoefficients b = c2 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem conj_c : conjCoefficients c = c3 := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-! ### Native product, norm and conjugation -/

theorem latticeProduct_add_left (a d v : VecZ) :
    latticeProduct (a + d) v = latticeProduct a v + latticeProduct d v := by
  funext k
  show ∑ s : Fin 8, ∑ t : Fin 8, (a s + d s) * v t * Generations.octC s t k =
    ∑ s : Fin 8, ∑ t : Fin 8, a s * v t * Generations.octC s t k +
      ∑ s : Fin 8, ∑ t : Fin 8, d s * v t * Generations.octC s t k
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem latticeProduct_add_right (a v w : VecZ) :
    latticeProduct a (v + w) = latticeProduct a v + latticeProduct a w := by
  funext k
  show ∑ s : Fin 8, ∑ t : Fin 8, a s * (v t + w t) * Generations.octC s t k =
    ∑ s : Fin 8, ∑ t : Fin 8, a s * v t * Generations.octC s t k +
      ∑ s : Fin 8, ∑ t : Fin 8, a s * w t * Generations.octC s t k
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem latticeProduct_smul_left (n : ℤ) (a v : VecZ) :
    latticeProduct (n • a) v = n • latticeProduct a v := by
  funext k
  show ∑ s : Fin 8, ∑ t : Fin 8, (n * a s) * v t * Generations.octC s t k =
    n * ∑ s : Fin 8, ∑ t : Fin 8, a s * v t * Generations.octC s t k
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

theorem latticeProduct_smul_right (n : ℤ) (a v : VecZ) :
    latticeProduct a (n • v) = n • latticeProduct a v := by
  funext k
  show ∑ s : Fin 8, ∑ t : Fin 8, a s * (n * v t) * Generations.octC s t k =
    n * ∑ s : Fin 8, ∑ t : Fin 8, a s * v t * Generations.octC s t k
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Native two-sided unit. -/
theorem latticeProduct_e_right (a : VecZ) : latticeProduct a e = a := by
  apply phys_injective
  rw [← phys_mul, phys_e, star_one_right]

theorem latticeProduct_e_left (a : VecZ) : latticeProduct e a = a := by
  apply phys_injective
  rw [← phys_mul, phys_e, star_one_left]

/-- Native norm composition (local bridge proof from the three existing bridge lemmas). -/
theorem latticeN_mul (a d : VecZ) :
    latticeN (latticeProduct a d) = latticeN a * latticeN d := by
  have h : ((latticeN (latticeProduct a d) : ℤ) : ℝ) =
      ((latticeN a : ℤ) : ℝ) * ((latticeN d : ℤ) : ℝ) := by
    rw [← latticeN_eval (latticeProduct a d), ← physical_latticeProduct, normSq_star,
      latticeN_eval, latticeN_eval]
  exact_mod_cast h

theorem latticeN_nonneg (a : VecZ) : 0 ≤ latticeN a := by
  have h : (0 : ℝ) ≤ ((latticeN a : ℤ) : ℝ) := by
    rw [← latticeN_eval]
    exact normSq_nonneg _
  exact_mod_cast h

theorem latticeN_eq_zero_iff (a : VecZ) : latticeN a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply phys_injective
    have h0 : normSq (phys a) = ((latticeN a : ℤ) : ℝ) := latticeN_eval a
    rw [h, Int.cast_zero] at h0
    rw [(normSq_eq_zero_iff (phys a)).1 h0, phys_zero]
  · intro h
    rw [h]
    simp [latticeN]

theorem latticeN_zsmul (n : ℤ) (a : VecZ) : latticeN (n • a) = n ^ 2 * latticeN a := by
  show latticeN (fun s => n * a s) = n ^ 2 * latticeN a
  simp only [latticeN]
  ring

theorem conj_conj (a : VecZ) : conjCoefficients (conjCoefficients a) = a := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [conjCoefficients, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring

theorem latticeN_conj (a : VecZ) : latticeN (conjCoefficients a) = latticeN a := by
  have h : ((latticeN (conjCoefficients a) : ℤ) : ℝ) = ((latticeN a : ℤ) : ℝ) := by
    rw [← latticeN_eval (conjCoefficients a), ← latticeN_eval a]
    show normSq (phys (conjCoefficients a)) = normSq (phys a)
    rw [phys_conj, normSq_octConj]
  exact_mod_cast h

/-- Native conjugation reverses the native product. -/
theorem conj_mul (a v : VecZ) :
    conjCoefficients (latticeProduct a v) =
      latticeProduct (conjCoefficients v) (conjCoefficients a) := by
  apply phys_injective
  rw [phys_conj, ← phys_mul, ← phys_mul, phys_conj, phys_conj, octConj_star]

/-- `a * (conj a * v) = N(a) • v`. -/
theorem mul_conj_mul (a v : VecZ) :
    latticeProduct a (latticeProduct (conjCoefficients a) v) = latticeN a • v := by
  apply phys_injective
  have h1 : phys (latticeProduct a (latticeProduct (conjCoefficients a) v)) =
      normSq (phys a) • phys v := by
    rw [← phys_mul, ← phys_mul, phys_conj]
    exact star_octConj_right _ _
  have h2 : phys (latticeN a • v) = ((latticeN a : ℤ) : ℝ) • phys v := phys_zsmul _ _
  have h3 : normSq (phys a) = ((latticeN a : ℤ) : ℝ) := latticeN_eval a
  rw [h1, h2, h3]

/-- `conj a * (a * v) = N(a) • v`. -/
theorem conj_mul_mul (a v : VecZ) :
    latticeProduct (conjCoefficients a) (latticeProduct a v) = latticeN a • v := by
  apply phys_injective
  have h1 : phys (latticeProduct (conjCoefficients a) (latticeProduct a v)) =
      normSq (phys a) • phys v := by
    rw [← phys_mul, ← phys_mul, phys_conj]
    exact star_octConj_left _ _
  have h2 : phys (latticeN a • v) = ((latticeN a : ℤ) : ℝ) • phys v := phys_zsmul _ _
  have h3 : normSq (phys a) = ((latticeN a : ℤ) : ℝ) := latticeN_eval a
  rw [h1, h2, h3]

/-- `(v * conj a) * a = N(a) • v`. -/
theorem mul_conj_mul_right (a v : VecZ) :
    latticeProduct (latticeProduct v (conjCoefficients a)) a = latticeN a • v := by
  apply phys_injective
  have h1 : phys (latticeProduct (latticeProduct v (conjCoefficients a)) a) =
      normSq (phys a) • phys v := by
    rw [← phys_mul, ← phys_mul, phys_conj]
    exact star_octConj_star _ _
  have h2 : phys (latticeN a • v) = ((latticeN a : ℤ) : ℝ) • phys v := phys_zsmul _ _
  have h3 : normSq (phys a) = ((latticeN a : ℤ) : ℝ) := latticeN_eval a
  rw [h1, h2, h3]

/-- `(v * a) * conj a = N(a) • v`. -/
theorem mul_mul_conj_right (a v : VecZ) :
    latticeProduct (latticeProduct v a) (conjCoefficients a) = latticeN a • v := by
  apply phys_injective
  have h1 : phys (latticeProduct (latticeProduct v a) (conjCoefficients a)) =
      normSq (phys a) • phys v := by
    rw [← phys_mul, ← phys_mul, phys_conj]
    exact star_star_octConj _ _
  have h2 : phys (latticeN a • v) = ((latticeN a : ℤ) : ℝ) • phys v := phys_zsmul _ _
  have h3 : normSq (phys a) = ((latticeN a : ℤ) : ℝ) := latticeN_eval a
  rw [h1, h2, h3]

/-! ### One-sided multiplication maps and their images (additive sublattices) -/

/-- Left multiplication `v ↦ a * v` as a `ℤ`-linear map of the native lattice. -/
def leftMul (a : VecZ) : VecZ →ₗ[ℤ] VecZ where
  toFun := latticeProduct a
  map_add' := latticeProduct_add_right a
  map_smul' n v := latticeProduct_smul_right n a v

/-- Right multiplication `v ↦ v * a` as a `ℤ`-linear map of the native lattice. -/
def rightMul (a : VecZ) : VecZ →ₗ[ℤ] VecZ where
  toFun v := latticeProduct v a
  map_add' v w := latticeProduct_add_left v w a
  map_smul' n v := latticeProduct_smul_left n v a

theorem leftMul_apply (a v : VecZ) : leftMul a v = latticeProduct a v := rfl
theorem rightMul_apply (a v : VecZ) : rightMul a v = latticeProduct v a := rfl

/-- The additive sublattice `a * VecZ`. -/
def L (a : VecZ) : Submodule ℤ VecZ := LinearMap.range (leftMul a)

/-- The additive sublattice `VecZ * a`. -/
def R (a : VecZ) : Submodule ℤ VecZ := LinearMap.range (rightMul a)

theorem mem_L {a z : VecZ} : z ∈ L a ↔ ∃ v : VecZ, latticeProduct a v = z := LinearMap.mem_range
theorem mem_R {a z : VecZ} : z ∈ R a ↔ ∃ v : VecZ, latticeProduct v a = z := LinearMap.mem_range

theorem self_mem_L (a : VecZ) : a ∈ L a := mem_L.2 ⟨e, latticeProduct_e_right a⟩
theorem self_mem_R (a : VecZ) : a ∈ R a := mem_R.2 ⟨e, latticeProduct_e_left a⟩

/-- Norm-multiple inclusion, left image. -/
theorem norm_smul_mem_L (a v : VecZ) : latticeN a • v ∈ L a := mem_L.2 ⟨_, mul_conj_mul a v⟩

/-- Norm-multiple inclusion, right image. -/
theorem norm_smul_mem_R (a v : VecZ) : latticeN a • v ∈ R a :=
  mem_R.2 ⟨_, mul_conj_mul_right a v⟩

/-- Conjugation exchanges left and right images. -/
theorem conj_mem_R_iff (z a : VecZ) : conjCoefficients z ∈ R (conjCoefficients a) ↔ z ∈ L a := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_R.1 h
    refine mem_L.2 ⟨conjCoefficients y, ?_⟩
    have h2 := congrArg conjCoefficients hy
    rw [conj_mul, conj_conj, conj_conj] at h2
    exact h2
  · intro h
    obtain ⟨y, hy⟩ := mem_L.1 h
    refine mem_R.2 ⟨conjCoefficients y, ?_⟩
    rw [← hy, conj_mul]

theorem conj_mem_L_iff (z a : VecZ) : conjCoefficients z ∈ L (conjCoefficients a) ↔ z ∈ R a := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := mem_L.1 h
    refine mem_R.2 ⟨conjCoefficients y, ?_⟩
    have h2 := congrArg conjCoefficients hy
    rw [conj_mul, conj_conj, conj_conj] at h2
    exact h2
  · intro h
    obtain ⟨y, hy⟩ := mem_R.1 h
    refine mem_L.2 ⟨conjCoefficients y, ?_⟩
    rw [← hy, conj_mul]

end DesertOctavian.V305Nonprincipal
