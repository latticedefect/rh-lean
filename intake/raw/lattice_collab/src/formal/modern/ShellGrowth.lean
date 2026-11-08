import OctavianLattice

namespace DesertOctavian

/-- A smaller coordinate box, without changing the canonical shell. -/
noncomputable def sqrtCoordinateBox (n : ℕ) : Finset VecZ :=
  Fintype.piFinset (fun _ : Fin 8 =>
    Finset.Icc (-(Nat.sqrt (144*n) : ℤ)) (Nat.sqrt (144*n) : ℤ))

theorem normZ_sqrt_coordinate_bound {n : ℕ} {k : VecZ}
    (hk : Generations.normZ k = 144*(n : ℤ)) (i : Fin 8) :
    |k i| ≤ (Nat.sqrt (144*n) : ℤ) := by
  have hi := coordinate_sq_le_normZ k i
  rw [hk] at hi
  have hi' : ((k i).natAbs : ℤ)^2 ≤ 144*(n : ℤ) := by
    simpa only [Int.natCast_natAbs, sq_abs] using hi
  have hn : (k i).natAbs^2 ≤ 144*n := by exact_mod_cast hi'
  have hle := Nat.le_sqrt'.mpr hn
  have hleZ := Int.ofNat_le.mpr hle
  simpa only [Int.natCast_natAbs] using hleZ

theorem shell_subset_sqrtCoordinateBox (n : ℕ) : shell n ⊆ sqrtCoordinateBox n := by
  intro k hk
  simp only [sqrtCoordinateBox, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  exact abs_le.mp (normZ_sqrt_coordinate_bound ((mem_shell n k).mp hk).2 i)

theorem sqrtCoordinateBox_card (n : ℕ) :
    (sqrtCoordinateBox n).card = (2*Nat.sqrt (144*n)+1)^8 := by
  simp only [sqrtCoordinateBox, Fintype.card_piFinset, Int.card_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

theorem sqrt_box_side_sq_le {n : ℕ} (hn : 1 ≤ n) :
    (2*Nat.sqrt (144*n)+1)^2 ≤ 625*n := by
  have hsq := Nat.sqrt_le' (144*n)
  have hn2 : n ≤ n^2 := by simpa only [pow_two] using Nat.le_mul_self n
  have hlin : Nat.sqrt (144*n) ≤ 12*n := by
    by_contra h
    have hm : 12*n+1 ≤ Nat.sqrt (144*n) := by omega
    have hm2 := Nat.pow_le_pow_left hm 2
    nlinarith
  nlinarith

/-- Complete-shell growth, with no exact theta-series formula as an input. -/
theorem shell_card_quartic_bound {n : ℕ} (hn : 1 ≤ n) :
    (shell n).card ≤ 25^8*n^4 := by
  calc
    (shell n).card ≤ (sqrtCoordinateBox n).card :=
      Finset.card_le_card (shell_subset_sqrtCoordinateBox n)
    _ = (2*Nat.sqrt (144*n)+1)^8 := sqrtCoordinateBox_card n
    _ = ((2*Nat.sqrt (144*n)+1)^2)^4 := by ring
    _ ≤ (625*n)^4 := Nat.pow_le_pow_left (sqrt_box_side_sq_le hn) 4
    _ = 25^8*n^4 := by ring

end DesertOctavian

#print axioms DesertOctavian.normZ_sqrt_coordinate_bound
#print axioms DesertOctavian.shell_card_quartic_bound
