import PhysicalLifts

/-! Closure for all physical octavians, lifted from the original oct_order table. -/
noncomputable section
namespace DesertOctavian
open scoped BigOperators

private theorem star_add_left (u v w : VecR) :
    star (u + v) w = star u w + star v w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

private def rightLinear (v : VecR) : VecR →ₗ[ℝ] VecR where
  toFun u := star u v
  map_add' u w := star_add_left u w v
  map_smul' a u := star_smul_left a u v

private theorem star_sum_left {α : Type*} (s : Finset α) (u : α → VecR) (v : VecR) :
    star (∑ i ∈ s, u i) v = ∑ i ∈ s, star (u i) v :=
  map_sum (rightLinear v) u s

private theorem star_sum_right {α : Type*} (s : Finset α) (u : VecR) (v : α → VecR) :
    star u (∑ i ∈ s, v i) = ∑ i ∈ s, star u (v i) :=
  map_sum (leftLinear u) v s

theorem physicalVec_latticeVec (c : VecZ) :
    physicalVec (latticeVec c) =
      ∑ i : Fin 8, (c i : ℝ) • physicalVec (Generations.octB i) := by
  funext t
  simp only [physicalVec, castZ, latticeVec, Pi.smul_apply, smul_eq_mul,
    Finset.sum_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem physical_basis_star (i j : Fin 8) :
    star (physicalVec (Generations.octB i)) (physicalVec (Generations.octB j)) =
      ∑ a : Fin 8, (Generations.octC i j a : ℝ) • physicalVec (Generations.octB a) := by
  have hs : star (castZ (Generations.octB i)) (castZ (Generations.octB j)) =
      castZ (Generations.starZ (Generations.octB i) (Generations.octB j)) :=
    star_map (Int.castRingHom ℝ) _ _
  rw [physicalVec, physicalVec, star_smul_left, star_smul_right, hs]
  funext t
  simp only [Pi.smul_apply, smul_eq_mul, castZ, Finset.sum_apply, physicalVec]
  rw [Generations.oct_order]
  simp only [Generations.sum8, Fin.sum_univ_eight, Int.cast_mul,
    Int.cast_add, Int.cast_ofNat]
  ring

def latticeProduct (c d : VecZ) : VecZ :=
  fun a => ∑ i : Fin 8, ∑ j : Fin 8, c i * d j * Generations.octC i j a

theorem physical_latticeProduct (c d : VecZ) :
    star (physicalVec (latticeVec c)) (physicalVec (latticeVec d)) =
      physicalVec (latticeVec (latticeProduct c d)) := by
  rw [physicalVec_latticeVec c, physicalVec_latticeVec d, star_sum_left]
  simp_rw [star_sum_right, star_smul_left, star_smul_right,
    physical_basis_star, Finset.smul_sum, smul_smul]
  rw [physicalVec_latticeVec]
  simp only [latticeProduct, Int.cast_sum, Int.cast_mul, Finset.sum_smul]
  simp_rw [mul_assoc]
  calc
    _ = ∑ i : Fin 8, ∑ a : Fin 8, ∑ j : Fin 8,
        ((c i : ℝ) * ((d j : ℝ) * (Generations.octC i j a : ℝ))) •
          physicalVec (Generations.octB a) := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Closure of the actual physical lattice under the original multiplication. -/
theorem physical_star_closed {k l : VecZ} (hk : IsOctavian k) (hl : IsOctavian l) :
    ∃ m : VecZ, IsOctavian m ∧ star (physicalVec k) (physicalVec l) = physicalVec m := by
  obtain ⟨c, rfl⟩ := hk
  obtain ⟨d, rfl⟩ := hl
  exact ⟨latticeVec (latticeProduct c d), ⟨latticeProduct c d, rfl⟩,
    physical_latticeProduct c d⟩

#print axioms physical_basis_star
#print axioms physical_latticeProduct
#print axioms physical_star_closed
end DesertOctavian
