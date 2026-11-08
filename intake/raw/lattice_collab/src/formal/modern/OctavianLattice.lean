import OctavianTypes

/-!
Canonical finite shells of the original integral octavian lattice.
The physical vector represented by k is k/12. No theta-series count,
external enumeration, or checksum is assumed.
-/
namespace DesertOctavian
open scoped BigOperators

def latticeVec (c : VecZ) : VecZ :=
  fun i => ∑ j : Fin 8, c j * Generations.octB j i

theorem latticeVec_apply (c : VecZ) (i : Fin 8) :
    latticeVec c i = c 0*Generations.octB 0 i + c 1*Generations.octB 1 i +
      c 2*Generations.octB 2 i + c 3*Generations.octB 3 i +
      c 4*Generations.octB 4 i + c 5*Generations.octB 5 i +
      c 6*Generations.octB 6 i + c 7*Generations.octB 7 i := by
  simp [latticeVec, Fin.sum_univ_succ, add_assoc]

def IsOctavian (k : VecZ) : Prop := ∃ c : VecZ, latticeVec c = k

theorem latticeVec_neg (c : VecZ) : latticeVec (-c) = -latticeVec c := by
  funext i
  simp [latticeVec, Finset.sum_neg_distrib]

theorem isOctavian_neg {k : VecZ} (hk : IsOctavian k) : IsOctavian (-k) := by
  obtain ⟨c, rfl⟩ := hk
  exact ⟨-c, latticeVec_neg c⟩

theorem isOctavian_neg_iff (k : VecZ) : IsOctavian (-k) ↔ IsOctavian k := by
  constructor
  · intro h
    simpa using isOctavian_neg h
  · exact isOctavian_neg

theorem normZ_neg (k : VecZ) : Generations.normZ (-k) = Generations.normZ k := by
  simp [Generations.normZ]

theorem coordinate_sq_le_normZ (k : VecZ) (i : Fin 8) :
    (k i)^2 ≤ Generations.normZ k := by
  fin_cases i <;> simp only [Generations.normZ, Fin.reduceFinMk] <;>
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2),
      sq_nonneg (k 3), sq_nonneg (k 4), sq_nonneg (k 5),
      sq_nonneg (k 6), sq_nonneg (k 7)]

theorem normZ_coordinate_bound {n : ℕ} {k : VecZ}
    (hk : Generations.normZ k = 144*(n : ℤ)) (i : Fin 8) :
    |k i| ≤ 12*(n : ℤ) := by
  have hi := coordinate_sq_le_normZ k i
  rw [hk] at hi
  have hn : (n : ℤ) ≤ (n : ℤ)^2 := by
    have h : n ≤ n*n := Nat.le_mul_self n
    exact_mod_cast (show n ≤ n^2 by simpa [pow_two] using h)
  apply abs_le_of_sq_le_sq _ (by positivity)
  nlinarith

noncomputable def coordinateBox (n : ℕ) : Finset VecZ :=
  Fintype.piFinset (fun _ : Fin 8 => Finset.Icc (-(12*(n : ℤ))) (12*(n : ℤ)))

noncomputable def shell (n : ℕ) : Finset VecZ := by
  classical
  exact (coordinateBox n).filter (fun k => IsOctavian k ∧ Generations.normZ k = 144*(n : ℤ))

theorem normZ_mem_coordinateBox {n : ℕ} {k : VecZ}
    (hk : Generations.normZ k = 144*(n : ℤ)) : k ∈ coordinateBox n := by
  simp only [coordinateBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  exact abs_le.mp (normZ_coordinate_bound hk i)

@[simp] theorem mem_shell (n : ℕ) (k : VecZ) :
    k ∈ shell n ↔ IsOctavian k ∧ Generations.normZ k = 144*(n : ℤ) := by
  classical
  simp only [shell, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨normZ_mem_coordinateBox h.2, h⟩⟩

theorem shell_finite (n : ℕ) : {k : VecZ | IsOctavian k ∧ Generations.normZ k = 144*(n : ℤ)}.Finite := by
  simpa only [← mem_shell] using (shell n).finite_toSet

@[simp] theorem neg_mem_shell (n : ℕ) (k : VecZ) : (-k) ∈ shell n ↔ k ∈ shell n := by
  simp only [mem_shell, isOctavian_neg_iff, normZ_neg]

theorem shell_no_antipodal_fixed_point {n : ℕ} (hn : 1 ≤ n) {k : VecZ}
    (hk : k ∈ shell n) : -k ≠ k := by
  intro heq
  have hz : k = 0 := by
    funext i
    have h := congrFun heq i
    change -k i = k i at h
    change k i = 0
    omega
  have hnorm := (mem_shell n k).mp hk |>.2
  rw [hz] at hnorm
  norm_num [Generations.normZ] at hnorm
  omega

/-- Four pairwise orthogonal integral unit directions, in the physical scale1/12. -/
def fourSquareLift (a b c d : ℤ) : VecZ :=
  ![12*a,6*(c+d),0,0,12*b,6*(c-d),0,0]

def fourSquareCoefficients (a b c d : ℤ) : VecZ :=
  ![2*a,2*(c+d),0,-3*(c+d),b,14*c+12*d,-a+8*(c+d),8*c+7*d]

theorem fourSquareLift_lattice (a b c d : ℤ) :
    latticeVec (fourSquareCoefficients a b c d) = fourSquareLift a b c d := by
  funext i
  rw [latticeVec_apply]
  fin_cases i <;>
    simp only [fourSquareCoefficients, fourSquareLift,
      Generations.octB, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

theorem fourSquareLift_isOctavian (a b c d : ℤ) : IsOctavian (fourSquareLift a b c d) :=
  ⟨fourSquareCoefficients a b c d, fourSquareLift_lattice a b c d⟩

theorem fourSquareLift_norm (a b c d : ℤ) :
    Generations.normZ (fourSquareLift a b c d) = 144*(a^2+b^2+c^2+d^2) := by
  simp only [Generations.normZ, fourSquareLift, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Every natural norm occurs, proved from Lagrange's theorem and the original lattice basis. -/
theorem shell_nonempty (n : ℕ) : (shell n).Nonempty := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares n
  refine ⟨fourSquareLift a b c d, (mem_shell n _).mpr ⟨fourSquareLift_isOctavian _ _ _ _, ?_⟩⟩
  rw [fourSquareLift_norm]
  congr 1
  exact_mod_cast h

theorem shell_card_pos (n : ℕ) : 0 < (shell n).card :=
  Finset.card_pos.mpr (shell_nonempty n)

theorem shell_subset_coordinateBox (n : ℕ) : shell n ⊆ coordinateBox n := by
  classical
  exact Finset.filter_subset _ _

theorem coordinateBox_card (n : ℕ) : (coordinateBox n).card = (24*n+1)^8 := by
  simp only [coordinateBox, Fintype.card_piFinset, Int.card_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-- A coarse polynomial bound adequate for any fixed polylogarithmic shell cutoff. -/
theorem shell_card_le_box (n : ℕ) : (shell n).card ≤ (24*n+1)^8 := by
  rw [← coordinateBox_card]
  exact Finset.card_le_card (shell_subset_coordinateBox n)

theorem shell_card_polynomial_bound {n : ℕ} (hn : 1 ≤ n) :
    (shell n).card ≤ 25^8*n^8 := by
  calc
    (shell n).card ≤ (24*n+1)^8 := shell_card_le_box n
    _ ≤ (25*n)^8 := Nat.pow_le_pow_left (by omega) 8
    _ = 25^8*n^8 := Nat.mul_pow _ _ _

/-- Octavian conjugation on the integer-scaled original coordinates. -/
def conjZ (k : VecZ) : VecZ := ![k 0,-k 1,-k 2,-k 3,-k 4,-k 5,-k 6,-k 7]

def conjCoefficients (c : VecZ) : VecZ :=
  ![c 0,-c 1,-c 2,-c 3,-c 4,-c 5,-c 6-c 0,-c 7]

theorem conjZ_involutive (k : VecZ) : conjZ (conjZ k) = k := by
  funext i
  fin_cases i <;> simp [conjZ]

theorem normZ_conjZ (k : VecZ) : Generations.normZ (conjZ k) = Generations.normZ k := by
  simp only [Generations.normZ, conjZ, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem latticeVec_conj (c : VecZ) :
    latticeVec (conjCoefficients c) = conjZ (latticeVec c) := by
  funext i
  rw [latticeVec_apply]
  fin_cases i <;>
    simp only [conjCoefficients, conjZ, latticeVec_apply, Generations.octB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem isOctavian_conjZ {k : VecZ} (hk : IsOctavian k) : IsOctavian (conjZ k) := by
  obtain ⟨c, rfl⟩ := hk
  exact ⟨conjCoefficients c, latticeVec_conj c⟩

theorem isOctavian_conjZ_iff (k : VecZ) : IsOctavian (conjZ k) ↔ IsOctavian k := by
  constructor
  · intro h
    simpa only [conjZ_involutive] using isOctavian_conjZ h
  · exact isOctavian_conjZ

@[simp] theorem conjZ_mem_shell (n : ℕ) (k : VecZ) : conjZ k ∈ shell n ↔ k ∈ shell n := by
  simp only [mem_shell, isOctavian_conjZ_iff, normZ_conjZ]

def shellConjEquiv (n : ℕ) : {k : VecZ // k ∈ shell n} ≃ {k : VecZ // k ∈ shell n} where
  toFun k := ⟨conjZ k.1, (conjZ_mem_shell n k.1).mpr k.2⟩
  invFun k := ⟨conjZ k.1, (conjZ_mem_shell n k.1).mpr k.2⟩
  left_inv k := Subtype.ext (conjZ_involutive k.1)
  right_inv k := Subtype.ext (conjZ_involutive k.1)

#print axioms mem_shell
#print axioms shell_finite
#print axioms shell_no_antipodal_fixed_point
#print axioms fourSquareLift_lattice
#print axioms shell_nonempty
#print axioms shell_card_pos
#print axioms shell_card_polynomial_bound
#print axioms latticeVec_conj
#print axioms conjZ_mem_shell
#print axioms shellConjEquiv

end DesertOctavian
