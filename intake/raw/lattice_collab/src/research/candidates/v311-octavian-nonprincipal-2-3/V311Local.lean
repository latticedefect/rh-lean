import V305AdditiveIndex

/-!
V311 local reductions for the literal native elements `c2`, `c3` of norms `2`, `3` in the
existing coefficient lattice `VecZ` with the existing `DesertOctavian.latticeProduct` and
`DesertOctavian.latticeN`. The embedding `phys`, the unit `e`, the right multiplication map
`rightMul` and its image `R` are the V310 constants of `DesertOctavian.V305Nonprincipal`
(same objects, not copies). Structural facts only.
-/
noncomputable section
namespace DesertOctavian.V311Nonprincipal23
open DesertOctavian
open DesertOctavian.V305Nonprincipal hiding c2 c3 right_right_nonprincipal right_right_index
  right_right_finite physical_right_right_nonprincipal right_right_joint_surjective
open scoped BigOperators

def c2 : VecZ := ![1, 1, 0, 0, 0, 0, 0, 0]
def c3 : VecZ := ![0, 0, 0, 0, 0, 0, 1, 0]
def basisZ (j : Fin 8) : VecZ := Pi.single j 1
def red (p : ℕ) (x : VecZ) : Fin 8 → ZMod p := fun k => (x k : ZMod p)
def F (p : ℕ) (c y : VecZ) : Fin 8 → ZMod p :=
  red p (latticeProduct y (conjCoefficients c))
def KR (x : VecZ) : Prop :=
  (∀ j : Fin 8, F 2 c2 (latticeProduct (basisZ j) x) = 0) ∧
  (∀ j : Fin 8, F 3 c3 (latticeProduct (basisZ j) x) = 0)
def B (v w : VecZ) : ℤ :=
  ∑ i : Fin 8, ∑ j : Fin 8, v i * Generations.octG i j * w j

theorem KR_def (x : VecZ) :
    KR x ↔ (∀ j : Fin 8, F 2 c2 (latticeProduct (basisZ j) x) = 0) ∧
      (∀ j : Fin 8, F 3 c3 (latticeProduct (basisZ j) x) = 0) := Iff.rfl

theorem forall8 (P : Fin 8 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ k, P k := by
  intro k
  fin_cases k <;> assumption

/-! ### Literal constants -/

theorem latticeN_c2 : latticeN c2 = 2 := by decide
theorem latticeN_c3 : latticeN c3 = 3 := by decide
theorem nat_c2 : latticeN c2 = ((2 : ℕ) : ℤ) := by exact_mod_cast latticeN_c2
theorem nat_c3 : latticeN c3 = ((3 : ℕ) : ℤ) := by exact_mod_cast latticeN_c3
theorem coprime_2_3 : Nat.Coprime 2 3 := by decide

theorem conj_c2 : conjCoefficients c2 = ![1, -1, 0, 0, 0, 0, -1, 0] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem conj_c3 : conjCoefficients c3 = ![0, 0, 0, 0, 0, 0, -1, 0] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem latticeVec_c2 : latticeVec c2 = ![6, 3, 0, 3, 0, -3, 6, 3] := by
  rw [latticeVec_coords]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem latticeVec_c3 : latticeVec c3 = ![0, 0, 0, 0, 0, 0, 12, 0] := by
  rw [latticeVec_coords]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem basisZ_0 : basisZ 0 = ![1, 0, 0, 0, 0, 0, 0, 0] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem basisZ_1 : basisZ 1 = ![0, 1, 0, 0, 0, 0, 0, 0] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

theorem basisZ_2 : basisZ 2 = ![0, 0, 1, 0, 0, 0, 0, 0] := by
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide

/-! ### The bilinear form `B` of the original Gram matrix -/

theorem B_eq_polar (v w : VecZ) : B v w = latticeN (v + w) - latticeN v - latticeN w := by
  simp only [B, Fin.sum_univ_eight, Generations.octG, latticeN, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem B_comm (v w : VecZ) : B v w = B w v := by
  rw [B_eq_polar, B_eq_polar, add_comm]
  ring

theorem B_self (x : VecZ) : B x x = 2 * latticeN x := by
  rw [B_eq_polar]
  simp only [latticeN, Pi.add_apply]
  ring

theorem latticeN_add (u v : VecZ) : latticeN (u + v) = latticeN u + B u v + latticeN v := by
  rw [B_eq_polar]
  ring

theorem B_c3 (x : VecZ) : B x c3 = 3 * x 0 - 4 * x 2 + 16 * x 3 + 6 * x 6 := by
  rw [B_eq_polar]
  simp only [latticeN, c3, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem B_c2_c3 : B c2 c3 = 3 := by
  rw [B_c3]
  decide

theorem B_c3_c3 : B c3 c3 = 6 := by
  rw [B_c3]
  decide

/-! ### Reduction and the membership criterion `y ∈ R c ↔ F p c y = 0` -/

theorem red_eq_zero_iff (p : ℕ) (y : VecZ) : red p y = 0 ↔ ∀ k, (p : ℤ) ∣ y k := by
  constructor
  · intro h k
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y k) p).1 (congrFun h k)
  · intro h
    funext k
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (y k) p).2 (h k)

/-- For `N(c) = p ≠ 0`: `y ∈ VecZ * c` exactly when `y * conj c` vanishes modulo `p`. -/
theorem mem_R_iff_F (c : VecZ) (p : ℕ) (hp : p ≠ 0) (hN : latticeN c = (p : ℤ)) (y : VecZ) :
    y ∈ R c ↔ F p c y = 0 := by
  rw [F, red_eq_zero_iff]
  constructor
  · intro h k
    obtain ⟨v, rfl⟩ := mem_R.1 h
    rw [mul_mul_conj_right c v, hN]
    exact ⟨v k, rfl⟩
  · intro h
    have h' : ∀ k, ∃ q, latticeProduct y (conjCoefficients c) k = (p : ℤ) * q := fun k => h k
    choose v hv using h'
    have h1 : latticeProduct y (conjCoefficients c) = (p : ℤ) • v := funext hv
    have h2 := mul_conj_mul_right c y
    rw [h1, latticeProduct_smul_left, hN] at h2
    refine mem_R.2 ⟨v, ?_⟩
    funext k
    have h3 : (p : ℤ) * latticeProduct v c k = (p : ℤ) * y k := congrFun h2 k
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
    exact mul_left_cancel₀ hp' h3

theorem basis_span : Submodule.span ℤ (Set.range basisZ) = ⊤ := by
  have h := (Pi.basisFun ℤ (Fin 8)).span_eq
  have h2 : (⇑(Pi.basisFun ℤ (Fin 8)) : Fin 8 → VecZ) = basisZ := by
    funext j
    exact Pi.basisFun_apply ℤ (Fin 8) j
  rwa [h2] at h

/-- Containment of a right image is checked on the eight basis columns. -/
theorem R_le_iff_columns (x : VecZ) (P : Submodule ℤ VecZ) :
    R x ≤ P ↔ ∀ j : Fin 8, latticeProduct (basisZ j) x ∈ P := by
  constructor
  · intro h j
    exact h (mem_R.2 ⟨basisZ j, rfl⟩)
  · intro h z hz
    obtain ⟨y, rfl⟩ := mem_R.1 hz
    have hs : (⊤ : Submodule ℤ VecZ) ≤ P.comap (rightMul x) := by
      rw [← basis_span, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact h j
    exact hs Submodule.mem_top

theorem KR_iff_le (x : VecZ) : KR x ↔ R x ≤ R c2 ⊓ R c3 := by
  rw [KR_def]
  constructor
  · intro h
    exact le_inf
      ((R_le_iff_columns x _).2 fun j => (mem_R_iff_F c2 2 (by norm_num) nat_c2 _).2 (h.1 j))
      ((R_le_iff_columns x _).2 fun j => (mem_R_iff_F c3 3 (by norm_num) nat_c3 _).2 (h.2 j))
  · intro h
    exact ⟨fun j => (mem_R_iff_F c2 2 (by norm_num) nat_c2 _).1
        ((R_le_iff_columns x _).1 (le_trans h inf_le_left) j),
      fun j => (mem_R_iff_F c3 3 (by norm_num) nat_c3 _).1
        ((R_le_iff_columns x _).1 (le_trans h inf_le_right) j)⟩

/-! ### Complete product rows `(B_j * x) * conj c` for the columns `j = 0, 1, 2` -/

theorem row2_0 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 0) x) (conjCoefficients c2) =
      ![x 0 + x 1 - 4 * x 2 + 4 * x 3 - x 5 + 3 * x 7,
        -x 0 + x 1 - 5 * x 2 + 3 * x 3 - 2 * x 4 - 3 * x 5 + 6 * x 7,
        -2 * x 2 - 2 * x 3 - 3 * x 4 + 3 * x 5 - 6 * x 7,
        3 * x 0 - 3 * x 1 - x 2 + x 3 - 9 * x 4 + 18 * x 5 + 3 * x 6 - 33 * x 7,
        x 2 + 3 * x 3 + x 4 - x 5 + 3 * x 7,
        -12 * x 0 + 12 * x 1 + 3 * x 2 - 5 * x 3 + 34 * x 4 - 74 * x 5 - 12 * x 6 + 135 * x 7,
        -8 * x 0 + 8 * x 1 + 2 * x 2 - 4 * x 3 + 22 * x 4 - 46 * x 5 - 7 * x 6 + 83 * x 7,
        -7 * x 0 + 7 * x 1 + 2 * x 2 - 4 * x 3 + 20 * x 4 - 43 * x 5 - 7 * x 6 + 78 * x 7] := by
  rw [basisZ_0, conj_c2]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

theorem row2_1 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 1) x) (conjCoefficients c2) =
      ![x 0 - x 1 + 4 * x 2 - 4 * x 3 + x 5 - 3 * x 7,
        x 0 + x 1 - 3 * x 2 + x 4 - 2 * x 5 + 3 * x 7,
        -x 2 - 5 * x 3 - 3 * x 5 + 3 * x 7,
        -4 * x 2 - 13 * x 3 - 3 * x 4 - 12 * x 5 + 3 * x 6 + 12 * x 7,
        x 3 - x 4 + 2 * x 5 - 3 * x 7,
        17 * x 2 + 48 * x 3 + 13 * x 4 + 47 * x 5 - 12 * x 6 - 48 * x 7,
        -x 0 + x 1 + 8 * x 2 + 30 * x 3 + 8 * x 4 + 29 * x 5 - 9 * x 6 - 28 * x 7,
        10 * x 2 + 28 * x 3 + 8 * x 4 + 28 * x 5 - 7 * x 6 - 29 * x 7] := by
  rw [basisZ_1, conj_c2]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

theorem row2_2 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 2) x) (conjCoefficients c2) =
      ![-7 * x 2 + 22 * x 3 - x 5 + 6 * x 6 + 4 * x 7,
        x 0 - x 1 + 7 * x 2 + 4 * x 3 - 2 * x 4 + 6 * x 5 + 4 * x 6 - 12 * x 7,
        x 0 + x 1 + 14 * x 3 + 6 * x 4 + 3 * x 5 + 3 * x 6 - 3 * x 7,
        -4 * x 0 + 4 * x 1 + 17 * x 3 + 29 * x 4 + 8 * x 5 - 3 * x 6 - 6 * x 7,
        -4 * x 3 - 2 * x 5 - x 6 + 3 * x 7,
        17 * x 0 - 17 * x 1 - 54 * x 3 - 118 * x 4 - 25 * x 5 + 14 * x 6 + 16 * x 7,
        12 * x 0 - 12 * x 1 + 7 * x 2 - 45 * x 3 - 73 * x 4 - 17 * x 5 + 8 * x 6 + 9 * x 7,
        10 * x 0 - 10 * x 1 - 29 * x 3 - 69 * x 4 - 16 * x 5 + 8 * x 6 + 13 * x 7] := by
  rw [basisZ_2, conj_c2]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

theorem row3_0 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 0) x) (conjCoefficients c3) =
      ![3 * x 0 - 2 * x 2 + 8 * x 3 + 3 * x 6,
        -4 * x 2 + 3 * x 3 - 3 * x 5 + 6 * x 7,
        -3 * x 2 - 3 * x 4,
        -3 * x 1 - 12 * x 4 + 6 * x 5 - 9 * x 7,
        x 2,
        12 * x 1 - 5 * x 3 + 48 * x 4 - 27 * x 5 + 39 * x 7,
        -x 0 + 8 * x 1 - 2 * x 2 + 30 * x 4 - 16 * x 5 + 24 * x 7,
        7 * x 1 - 4 * x 3 + 28 * x 4 - 15 * x 5 + 21 * x 7] := by
  rw [basisZ_0, conj_c3]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

theorem row3_1 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 1) x) (conjCoefficients c3) =
      ![4 * x 2 - 8 * x 3 - 3 * x 7,
        3 * x 0 + 8 * x 3 + 3 * x 4 + 3 * x 6,
        -3 * x 3 - 6 * x 5 + 9 * x 7,
        -3 * x 0 - 3 * x 2 - 12 * x 3 - 6 * x 4 - 24 * x 5 + 36 * x 7,
        -2 * x 3 + 3 * x 5 - 6 * x 7,
        12 * x 0 + 14 * x 2 + 48 * x 3 + 27 * x 4 + 96 * x 5 - 144 * x 7,
        8 * x 0 + x 1 + 4 * x 2 + 34 * x 3 + 16 * x 4 + 59 * x 5 - 87 * x 7,
        7 * x 0 + 8 * x 2 + 28 * x 3 + 16 * x 4 + 56 * x 5 - 84 * x 7] := by
  rw [basisZ_1, conj_c3]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

theorem row3_2 (x : VecZ) :
    latticeProduct (latticeProduct (basisZ 2) x) (conjCoefficients c3) =
      ![-2 * x 0 - 4 * x 1 + 16 * x 3 + x 4 + 4 * x 5,
        -4 * x 0 + 3 * x 3 - 8 * x 4 + x 5,
        12 * x 5 + 3 * x 6 - 24 * x 7,
        3 * x 1 - 36 * x 3 + 12 * x 4 + 48 * x 5 - 99 * x 7,
        x 0 + 12 * x 3 + 2 * x 4 - 4 * x 5 + 12 * x 7,
        -14 * x 1 + 152 * x 3 - 56 * x 4 - 188 * x 5 + 393 * x 7,
        -8 * x 1 + 7 * x 2 + 80 * x 3 - 32 * x 4 - 120 * x 5 + 244 * x 7,
        -8 * x 1 + 90 * x 3 - 32 * x 4 - 111 * x 5 + 232 * x 7] := by
  rw [basisZ_2, conj_c3]
  apply phys_injective
  rw [← phys_mul, ← phys_mul]
  refine ext8 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [star, phys_apply, latticeVec_coords,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;> ring

/-! ### Kernel of the reduced containment system -/

theorem KR_dvd2 (x : VecZ) (h : KR x) (j k : Fin 8) :
    (2 : ℤ) ∣ latticeProduct (latticeProduct (basisZ j) x) (conjCoefficients c2) k := by
  have h1 := ((KR_def x).1 h).1 j
  rw [F, red_eq_zero_iff] at h1
  exact_mod_cast h1 k

theorem KR_dvd3 (x : VecZ) (h : KR x) (j k : Fin 8) :
    (3 : ℤ) ∣ latticeProduct (latticeProduct (basisZ j) x) (conjCoefficients c3) k := by
  have h1 := ((KR_def x).1 h).2 j
  rw [F, red_eq_zero_iff] at h1
  exact_mod_cast h1 k

theorem KR_mod2 (x : VecZ) (h : KR x) :
    (2 : ℤ) ∣ x 0 - x 1 ∧ (2 : ℤ) ∣ x 2 ∧ (2 : ℤ) ∣ x 3 ∧ (2 : ℤ) ∣ x 4 ∧ (2 : ℤ) ∣ x 5 ∧
      (2 : ℤ) ∣ x 6 ∧ (2 : ℤ) ∣ x 7 := by
  have a0 := KR_dvd2 x h 0 0
  rw [row2_0] at a0
  have a1 := KR_dvd2 x h 0 1
  rw [row2_0] at a1
  have a2 := KR_dvd2 x h 0 2
  rw [row2_0] at a2
  have a3 := KR_dvd2 x h 0 3
  rw [row2_0] at a3
  have a4 := KR_dvd2 x h 1 1
  rw [row2_1] at a4
  have a5 := KR_dvd2 x h 1 2
  rw [row2_1] at a5
  have a6 := KR_dvd2 x h 2 1
  rw [row2_2] at a6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2 a3 a4 a5 a6
  obtain ⟨k0, hk0⟩ := a0
  obtain ⟨k1, hk1⟩ := a1
  obtain ⟨k2, hk2⟩ := a2
  obtain ⟨k3, hk3⟩ := a3
  obtain ⟨k4, hk4⟩ := a4
  obtain ⟨k5, hk5⟩ := a5
  obtain ⟨k6, hk6⟩ := a6
  exact ⟨⟨k0 + k2 + k4 + k6 + (-x 0 - x 1 + x 2 - 3 * x 3 + 2 * x 4 - 3 * x 5 - 2 * x 6 + 6 * x 7), by linear_combination hk0 + hk2 + hk4 + hk6⟩,
    ⟨k0 + k2 + k4 + (-x 0 - x 1 + 5 * x 2 - x 3 + x 4), by linear_combination hk0 + hk2 + hk4⟩,
    ⟨k0 + k5 + k6 + (-x 0 - x 2 - x 3 + x 4 - x 5 - 2 * x 6 + 3 * x 7), by linear_combination hk0 + hk5 + hk6⟩,
    ⟨k0 + k1 + k2 + k5 + (-x 1 + 6 * x 2 + 3 * x 4 + 2 * x 5 - 3 * x 7), by linear_combination hk0 + hk1 + hk2 + hk5⟩,
    ⟨k0 + k1 + k5 + (-x 1 + 5 * x 2 - x 3 + x 4 + 4 * x 5 - 6 * x 7), by linear_combination hk0 + hk1 + hk5⟩,
    ⟨k0 + k3 + k4 + k5 + k6 + (-3 * x 0 + x 1 + x 2 - 2 * x 3 + 5 * x 4 - 9 * x 5 - 3 * x 6 + 18 * x 7), by linear_combination hk0 + hk3 + hk4 + hk5 + hk6⟩,
    ⟨k0 + k1 + k2 + k4 + k5 + k6 + (-x 0 - x 1 + 4 * x 2 - 2 * x 3 + 3 * x 4 - 2 * x 6 + 2 * x 7), by linear_combination hk0 + hk1 + hk2 + hk4 + hk5 + hk6⟩⟩

theorem KR_mod3 (x : VecZ) (h : KR x) :
    (3 : ℤ) ∣ x 0 ∧ (3 : ℤ) ∣ x 1 ∧ (3 : ℤ) ∣ x 2 ∧ (3 : ℤ) ∣ x 3 ∧ (3 : ℤ) ∣ x 4 ∧
      (3 : ℤ) ∣ x 5 ∧ (3 : ℤ) ∣ x 7 := by
  have a0 := KR_dvd3 x h 0 0
  rw [row3_0] at a0
  have a1 := KR_dvd3 x h 0 1
  rw [row3_0] at a1
  have a2 := KR_dvd3 x h 0 6
  rw [row3_0] at a2
  have a3 := KR_dvd3 x h 0 7
  rw [row3_0] at a3
  have a4 := KR_dvd3 x h 1 6
  rw [row3_1] at a4
  have a5 := KR_dvd3 x h 1 7
  rw [row3_1] at a5
  have a6 := KR_dvd3 x h 2 6
  rw [row3_2] at a6
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at a0 a1 a2 a3 a4 a5 a6
  obtain ⟨k0, hk0⟩ := a0
  obtain ⟨k1, hk1⟩ := a1
  obtain ⟨k2, hk2⟩ := a2
  obtain ⟨k3, hk3⟩ := a3
  obtain ⟨k4, hk4⟩ := a4
  obtain ⟨k5, hk5⟩ := a5
  obtain ⟨k6, hk6⟩ := a6
  exact ⟨⟨k0 + k2 + k3 + 2 * k5 + (-5 * x 0 - 5 * x 1 - 4 * x 2 - 20 * x 3 - 30 * x 4 - 27 * x 5 - x 6 + 41 * x 7), by linear_combination hk0 + hk2 + hk3 + 2 * hk5⟩,
    ⟨2 * k0 + 2 * k1 + 2 * k2 + 2 * k3 + k4 + (-4 * x 0 - 10 * x 1 + 4 * x 2 - 16 * x 3 - 44 * x 4 + 3 * x 5 - 2 * x 6 - 5 * x 7), by linear_combination 2 * hk0 + 2 * hk1 + 2 * hk2 + 2 * hk3 + hk4⟩,
    ⟨2 * k1 + (3 * x 2 - 2 * x 3 + 2 * x 5 - 4 * x 7), by linear_combination 2 * hk1⟩,
    ⟨2 * k0 + 2 * k1 + (-2 * x 0 + 4 * x 2 - 7 * x 3 + 2 * x 5 - 2 * x 6 - 4 * x 7), by linear_combination 2 * hk0 + 2 * hk1⟩,
    ⟨k2 + 2 * k3 + 2 * k4 + (-5 * x 0 - 8 * x 1 - 2 * x 2 - 20 * x 3 - 39 * x 4 - 24 * x 5 + 36 * x 7), by linear_combination hk2 + 2 * hk3 + 2 * hk4⟩,
    ⟨2 * k2 + 2 * k4 + k5 + (-7 * x 0 - 6 * x 1 - 4 * x 2 - 32 * x 3 - 36 * x 4 - 47 * x 5 + 70 * x 7), by linear_combination 2 * hk2 + 2 * hk4 + hk5⟩,
    ⟨k1 + 2 * k3 + k6 + (-2 * x 1 - x 2 - 25 * x 3 - 8 * x 4 + 51 * x 5 - 97 * x 7), by linear_combination hk1 + 2 * hk3 + hk6⟩⟩

theorem red_smul_of_dvd (p : ℕ) (x c : VecZ) (a : ℤ) (h : ∀ k, (p : ℤ) ∣ a * c k - x k) :
    red p x = (a : ZMod p) • red p c := by
  funext k
  show ((x k : ℤ) : ZMod p) = (a : ZMod p) * ((c k : ℤ) : ZMod p)
  rw [← Int.cast_mul]
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).2 (h k)

/-- A residue multiple of `c` (with `N(c) = p ≠ 0`) satisfies every reduced column. -/
theorem F_columns_of_red (c : VecZ) (p : ℕ) (hp : p ≠ 0) (hN : latticeN c = (p : ℤ)) (x : VecZ)
    (a : ZMod p) (h : red p x = a • red p c) (j : Fin 8) :
    F p c (latticeProduct (basisZ j) x) = 0 := by
  obtain ⟨a', rfl⟩ := ZMod.intCast_surjective a
  have hd : ∀ k, ∃ q, x k - a' * c k = (p : ℤ) * q := by
    intro k
    have hk : ((x k : ℤ) : ZMod p) = (a' : ZMod p) * ((c k : ℤ) : ZMod p) := congrFun h k
    rw [← Int.cast_mul] at hk
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hk.symm
  choose v hv using hd
  have hx : x = a' • c + (p : ℤ) • v := by
    funext k
    have hk := hv k
    show x k = a' * c k + (p : ℤ) * v k
    linarith
  refine (mem_R_iff_F c p hp hN _).1 ?_
  rw [hx, latticeProduct_add_right, latticeProduct_smul_right, latticeProduct_smul_right]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_R.2 ⟨basisZ j, rfl⟩))
    (natCast_smul_mem_R c p hN _)

/-- The original 128-congruence predicate is exactly the two residue-line conditions. -/
theorem literal_KR_iff (x : VecZ) :
    KR x ↔
      (∃ a : ZMod 2, red 2 x = a • red 2 c2) ∧
      (∃ b : ZMod 3, red 3 x = b • red 3 c3) := by
  constructor
  · intro h
    obtain ⟨p01, p2, p3, p4, p5, p6, p7⟩ := KR_mod2 x h
    obtain ⟨q0, q1, q2, q3, q4, q5, q7⟩ := KR_mod3 x h
    refine ⟨⟨((x 0 : ℤ) : ZMod 2), red_smul_of_dvd 2 x c2 (x 0) ?_⟩,
      ⟨((x 6 : ℤ) : ZMod 3), red_smul_of_dvd 3 x c3 (x 6) ?_⟩⟩
    · refine forall8 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [c2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
    · refine forall8 _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
        simp only [c3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact (KR_def x).2
      ⟨fun j => F_columns_of_red c2 2 (by norm_num) nat_c2 x a ha j,
        fun j => F_columns_of_red c3 3 (by norm_num) nat_c3 x b hb j⟩

end DesertOctavian.V311Nonprincipal23
