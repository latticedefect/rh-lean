import Defect

namespace DesertOctavian.V133

variable {R : Type*} [CommRing R]

def gram3 (a b c : Fin 8 → R) : R :=
  normSq a * normSq b * normSq c +
    2 * weightedInner a b * weightedInner a c * weightedInner b c -
    normSq a * weightedInner b c ^ 2 -
    normSq b * weightedInner a c ^ 2 -
    normSq c * weightedInner a b ^ 2

def continuationDefect (a b c v : Fin 8 → R) : Fin 8 → R :=
  star a (star (octConj b) (star c v)) -
    star (star a (star (octConj b) c)) v

def defectLinear (a b c : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) where
  toFun := continuationDefect a b c
  map_add' := by
    intro u v
    simp only [continuationDefect, star_add_right]
    abel
  map_smul' := by
    intro r v
    simp only [continuationDefect, star_smul_right, smul_sub, RingHom.id_apply]

def defectEnergy (a b c : Fin 8 → R) : R :=
  weightedBasisSum (fun v => normSq (continuationDefect a b c v))

theorem normSq_sub (u v : Fin 8 → R) :
    normSq (u - v) = normSq u + normSq v - 2 * weightedInner u v := by
  simp only [normSq, weightedInner, Pi.sub_apply]
  ring

theorem weightedInner_star_both (x u v : Fin 8 → R) :
    weightedInner (star x u) (star x v) = normSq x * weightedInner u v := by
  rw [weightedInner_star, star_octConj_left, weightedInner_smul_right]

private theorem star_basis_zero (a : Fin 8 → R) :
    star a (coordinateBasis 0) = a := by
  funext i
  fin_cases i <;>
    simp only [coordinateBasis_eq, star, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem weightedInner_zero_conj (b c : Fin 8 → R) :
    weightedInner (coordinateBasis 0) (star (octConj b) c) = weightedInner b c := by
  simp only [coordinateBasis_eq, weightedInner, star, octConj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, mul_zero, one_mul, add_zero]
  ring

theorem inner_pair_first (a b c : Fin 8 → R) :
    weightedInner a (pairOperator a b c) = normSq a * weightedInner b c := by
  calc
    _ = weightedInner (star a (coordinateBasis 0))
        (star a (star (octConj b) c)) := by rw [star_basis_zero]; rfl
    _ = _ := by rw [weightedInner_star_both, weightedInner_zero_conj]

theorem inner_pair_second (a b c : Fin 8 → R) :
    weightedInner b (pairOperator a b c) =
      2 * weightedInner a b * weightedInner b c - normSq b * weightedInner a c := by
  have h := congrArg (weightedInner b) (paired_star a b c)
  change weightedInner b (pairOperator a b c + pairOperator b a c) = _ at h
  rw [weightedInner_add_right, weightedInner_smul_right, inner_pair_first] at h
  linear_combination h

theorem inner_pair_self_twice (a b c : Fin 8 → R) :
    2 * weightedInner c (pairOperator a b c) =
      2 * weightedInner a b * normSq c := by
  have h := pairOperator_symmetric_part a b c c
  rw [weightedInner_comm (pairOperator a b c) c, weightedInner_self] at h
  linear_combination h

theorem weightedBasisSum_sub (f g : (Fin 8 → R) → R) :
    weightedBasisSum (fun v => f v - g v) = weightedBasisSum f - weightedBasisSum g := by
  simp only [weightedBasisSum]
  ring

theorem weightedBasisSum_mul (r : R) (f : (Fin 8 → R) → R) :
    weightedBasisSum (fun v => r * f v) = r * weightedBasisSum f := by
  simp only [weightedBasisSum]
  ring

theorem weightedBasisSum_normSq : weightedBasisSum (normSq (R := R)) = 48 := by
  simp only [weightedBasisSum, coordinateBasis_eq, normSq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Universal polynomial law on the actual multiplication, without nonzero hypotheses. -/
theorem defectEnergy_eq_gram3 (a b c : Fin 8 → R) :
    defectEnergy a b c = 96 * gram3 a b c := by
  have hpoint (v : Fin 8 → R) :
      normSq (continuationDefect a b c v) =
        (2 * (normSq a * normSq b * normSq c)) * normSq v -
        2 * weightedInner (star a (star (octConj b) (star c v)))
          (star (pairOperator a b c) v) := by
    simp only [continuationDefect, normSq_sub, normSq_star, normSq_octConj,
      pairOperator_apply]
    ring
  calc
    defectEnergy a b c =
        96 * (normSq a * normSq b * normSq c) -
        2 * weightedBasisSum (fun v => weightedInner
          (star a (star (octConj b) (star c v))) (star (pairOperator a b c) v)) := by
      simp only [defectEnergy, hpoint, weightedBasisSum_sub, weightedBasisSum_mul,
        weightedBasisSum_normSq]
      ring
    _ = 96 * gram3 a b c := by
      rw [trace_four_pair, inner_pair_first, inner_pair_second]
      dsimp [gram3]
      linear_combination -48 * weightedInner a b * inner_pair_self_twice a b c

end DesertOctavian.V133
