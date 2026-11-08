import ShellAdmission
import ShellFibers

namespace DesertOctavian.V164

/-- The original eight input and eight output coordinates, without a basis change. -/
abbrev PairR := VecR × VecR

noncomputable def pairCollisionLinear (b : VecR) (p : PairR) : VecR →ₗ[ℝ] VecR :=
  (V133.pairOperator p.2 (octConj p.1)).comp (V151.normalizedOuterLinear b)

theorem pairCollisionLinear_apply (b : VecR) (p : PairR) (x : VecR) :
    pairCollisionLinear b p x = star p.2 (star p.1 (V151.normalizedOuterLinear b x)) := by
  simp only [pairCollisionLinear, LinearMap.comp_apply, V133.pairOperator_apply,
    octConj_involutive]

/-- The multiplier is a value of the actual operator, not an extra free parameter. -/
noncomputable def forcedMultiplier (b : VecR) (p : PairR) : VecR :=
  pairCollisionLinear b p (V133.coordinateBasis 0)

theorem fieldMul_add_right (a x y : VecR) :
    fieldMul a (x + y) = fieldMul a x + fieldMul a y := by
  funext j
  fin_cases j <;>
    simp only [fieldMul, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem fieldMul_smul_right (r : ℝ) (a x : VecR) :
    fieldMul a (r • x) = r • fieldMul a x := by
  funext j
  fin_cases j <;>
    simp only [fieldMul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem galoisMap_add (e d k : Bool) (x y : VecR) :
    V146.galoisMap e d k (x + y) = V146.galoisMap e d k x + V146.galoisMap e d k y := by
  funext j
  fin_cases j <;>
    simp only [V146.galoisMap, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem galoisMap_smul (e d k : Bool) (r : ℝ) (x : VecR) :
    V146.galoisMap e d k (r • x) = r • V146.galoisMap e d k x := by
  funext j
  fin_cases j <;>
    simp only [V146.galoisMap, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

noncomputable def fieldGaloisLinear (a : VecR) (e d k : Bool) : VecR →ₗ[ℝ] VecR where
  toFun := fun x => fieldMul a (V146.galoisMap e d k x)
  map_add' := by intro x y; rw [galoisMap_add, fieldMul_add_right]
  map_smul' := by intro r x; simp only [galoisMap_smul, fieldMul_smul_right, RingHom.id_apply]

theorem fieldGaloisLinear_apply (a x : VecR) (e d k : Bool) :
    fieldGaloisLinear a e d k x = fieldMul a (V146.galoisMap e d k x) := rfl

theorem fieldGaloisLinear_one (a : VecR) (e d k : Bool) :
    fieldGaloisLinear a e d k (V133.coordinateBasis 0) = a := by
  funext j
  fin_cases j <;>
    simp [fieldGaloisLinear_apply, fieldMul, V146.galoisMap, V133.coordinateBasis]

/-- Eight original basis columns are exactly equality on every real input. -/
theorem linear_basis_iff (T S : VecR →ₗ[ℝ] VecR) :
    (∀ r : Fin 8, T (V133.coordinateBasis r) = S (V133.coordinateBasis r)) ↔
      ∀ x : VecR, T x = S x := by
  constructor
  · intro h x
    rw [← V133.coordinate_expansion x]
    simp only [map_sum, map_smul, h]
  · intro h r
    exact h _

theorem multiplier_unique (b : VecR) (p : PairR) (a : VecR) (e d k : Bool)
    (h : ∀ x : VecR, pairCollisionLinear b p x = fieldMul a (V146.galoisMap e d k x)) :
    a = forcedMultiplier b p := by
  have h0 := h (V133.coordinateBasis 0)
  change forcedMultiplier b p = fieldGaloisLinear a e d k (V133.coordinateBasis 0) at h0
  rw [fieldGaloisLinear_one] at h0
  exact h0.symm

/-- Exact branch envelope; profile preservation remains explicit on all inputs. -/
def branchEnvelope (b : VecR) (e d k : Bool) : Set PairR :=
  {p | normSq p.1 = 1 ∧ normSq p.2 = 1 ∧
    V138.FieldUnit (forcedMultiplier b p) ∧
    (∀ r : Fin 8, pairCollisionLinear b p (V133.coordinateBasis r) =
      fieldGaloisLinear (forcedMultiplier b p) e d k (V133.coordinateBasis r)) ∧
    ∀ x : VecR, fieldNormPoly (pairCollisionLinear b p x) = fieldNormPoly x}

/-- A fixed finite union for the outer, independent of every return-shell index. -/
def collisionEnvelope (b : VecR) : Set PairR :=
  ⋃ e : Bool, ⋃ d : Bool, ⋃ k : Bool, branchEnvelope b e d k

theorem mem_collisionEnvelope_iff (b : VecR) (p : PairR) :
    p ∈ collisionEnvelope b ↔ ∃ e d k : Bool, p ∈ branchEnvelope b e d k := by
  simp only [collisionEnvelope, Set.mem_iUnion]

theorem branchEnvelope_iff_witness (b : VecR) (p : PairR) (e d k : Bool) :
    p ∈ branchEnvelope b e d k ↔
      normSq p.1 = 1 ∧ normSq p.2 = 1 ∧
      (∀ x : VecR, fieldNormPoly (pairCollisionLinear b p x) = fieldNormPoly x) ∧
      ∃ a : VecR, V138.FieldUnit a ∧
        ∀ x : VecR, pairCollisionLinear b p x = fieldMul a (V146.galoisMap e d k x) := by
  constructor
  · rintro ⟨hu, hv, ha, hcols, hQ⟩
    refine ⟨hu, hv, hQ, forcedMultiplier b p, ha, ?_⟩
    exact (linear_basis_iff (pairCollisionLinear b p)
      (fieldGaloisLinear (forcedMultiplier b p) e d k)).mp hcols
  · rintro ⟨hu, hv, hQ, a, ha, hrep⟩
    have haeq := multiplier_unique b p a e d k hrep
    subst a
    exact ⟨hu, hv, ha, fun r => hrep _, hQ⟩

end DesertOctavian.V164
