import ClockAlgebra

/-! The paired two-left-factor law for the actual radical-coordinate product.
This formalizes the supplier already stated in V114 COLLISIONS §2.  It does
not assume or prove the missing profile-to-semilinear classification. -/
namespace DesertOctavian.V133

variable {R : Type*} [CommRing R]

def weightedInner (x z : Fin 8 → R) : R :=
  x 0 * z 0 + 2 * x 1 * z 1 + 3 * x 2 * z 2 + 6 * x 3 * z 3 +
  x 4 * z 4 + 2 * x 5 * z 5 + 3 * x 6 * z 6 + 6 * x 7 * z 7

theorem weightedInner_self (x : Fin 8 → R) : weightedInner x x = normSq x := by
  simp only [weightedInner, normSq]
  ring

theorem weightedInner_comm (x z : Fin 8 → R) :
    weightedInner x z = weightedInner z x := by
  simp only [weightedInner]
  ring

theorem weightedInner_add_right (x y z : Fin 8 → R) :
    weightedInner x (y + z) = weightedInner x y + weightedInner x z := by
  simp only [weightedInner, Pi.add_apply]
  ring

theorem weightedInner_smul_right (a : R) (x z : Fin 8 → R) :
    weightedInner x (a • z) = a * weightedInner x z := by
  simp only [weightedInner, Pi.smul_apply, smul_eq_mul]
  ring

theorem normSq_add (x z : Fin 8 → R) :
    normSq (x + z) = normSq x + 2 * weightedInner x z + normSq z := by
  simp only [normSq, weightedInner, Pi.add_apply]
  ring

theorem weightedInner_star (x u v : Fin 8 → R) :
    weightedInner (star x u) v = weightedInner u (star (octConj x) v) := by
  simp only [weightedInner, star, octConj, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem paired_star (x z v : Fin 8 → R) :
    star x (star (octConj z) v) + star z (star (octConj x) v) =
      (2 * weightedInner x z) • v := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, weightedInner, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

def pairOperator (x z : Fin 8 → R) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) where
  toFun := fun v => star x (star (octConj z) v)
  map_add' := by
    intro u v
    rw [star_add_right, star_add_right]
  map_smul' := by
    intro a v
    simp only [star_smul_right, RingHom.id_apply]

theorem pairOperator_apply (x z v : Fin 8 → R) :
    pairOperator x z v = star x (star (octConj z) v) := rfl

theorem pairOperator_sum (x z : Fin 8 → R) :
    pairOperator x z + pairOperator z x =
      (2 * weightedInner x z) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  exact congrFun (paired_star x z v) i

theorem pairOperator_comp_reverse (x z : Fin 8 → R) :
    (pairOperator x z).comp (pairOperator z x) =
      (normSq x * normSq z) • LinearMap.id := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [LinearMap.comp_apply, pairOperator_apply, star_octConj_left,
    star_smul_right, star_octConj_right, LinearMap.smul_apply,
    LinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- An annihilating quadratic, not a claim that its degree is always minimal. -/
theorem pairOperator_quadratic (x z : Fin 8 → R) :
    (pairOperator x z).comp (pairOperator x z) -
      (2 * weightedInner x z) • pairOperator x z +
      (normSq x * normSq z) • LinearMap.id = 0 := by
  apply LinearMap.ext
  intro v
  funext i
  have h := congrFun (paired_star x z (pairOperator x z v)) i
  have hrev := congrArg (fun T : (Fin 8 → R) →ₗ[R] (Fin 8 → R) => T v i)
    (pairOperator_comp_reverse z x)
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Pi.smul_apply, smul_eq_mul] at hrev
  change pairOperator x z (pairOperator x z v) i +
    pairOperator z x (pairOperator x z v) i =
    (2 * weightedInner x z) * pairOperator x z v i at h
  change pairOperator x z (pairOperator x z v) i -
    (2 * weightedInner x z) * pairOperator x z v i +
    (normSq x * normSq z) * v i = 0
  linear_combination h - hrev

theorem pairOperator_adjoint (x z u v : Fin 8 → R) :
    weightedInner (pairOperator x z u) v =
      weightedInner u (pairOperator z x v) := by
  simp only [pairOperator_apply, weightedInner_star, octConj_involutive]

theorem pairOperator_symmetric_part (x z u v : Fin 8 → R) :
    weightedInner (pairOperator x z u) v +
      weightedInner u (pairOperator x z v) =
      (2 * weightedInner x z) * weightedInner u v := by
  rw [pairOperator_adjoint, ← weightedInner_add_right, add_comm (pairOperator z x v)]
  change weightedInner u (star x (star (octConj z) v) +
    star z (star (octConj x) v)) = _
  rw [paired_star, weightedInner_smul_right]

/-- Any proposed operator equal to the actual pair must have this symmetric part. -/
theorem represented_symmetric_part (T : (Fin 8 → R) → (Fin 8 → R))
    (x z : Fin 8 → R) (hT : ∀ v, T v = pairOperator x z v)
    (u v : Fin 8 → R) :
    weightedInner (T u) v + weightedInner u (T v) =
      (2 * weightedInner x z) * weightedInner u v := by
  rw [hT u, hT v]
  exact pairOperator_symmetric_part x z u v

end DesertOctavian.V133
