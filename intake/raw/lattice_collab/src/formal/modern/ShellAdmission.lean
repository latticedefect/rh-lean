import PhysicalShell
import ShellProfile
import UnitFibers

namespace DesertOctavian.V162

theorem fieldUnit_castQ (a : VecQ) (ha : V138.FieldUnit a) :
    V138.FieldUnit (castQ a) := by
  have h := congrArg castQ ha
  rw [V150.castQ_one, ← fieldMul_ratCast, ← V150.fieldConj_castQ] at h
  exact h

/-- The counted sphere condition is exactly the all-real PB condition with
rational physical shell data. No square-root normalization is used here. -/
theorem outerProfileMatch_iff_rational_pb (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n) :
    V158.outerProfileMatch n hn m hm b i j ↔
      ∀ v : VecR, fieldNormPoly
        (V151.collisionLinear (castQ (physicalQ b.1)) (castQ (physicalQ i.1))
          (castQ (physicalQ j.1)) v) = fieldNormPoly v := by
  simpa only [castQ_physicalQ] using outerProfileMatch_iff_pb n hn m hm b i j

theorem preservingProfile_iff_rational_pb (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) :
    V159.preservingProfile m hm b ↔
      ∀ v : VecR, fieldNormPoly
        (V151.normalizedOuterLinear (castQ (physicalQ b.1)) v) = fieldNormPoly v := by
  simpa only [castQ_physicalQ] using preservingProfile_iff_pb m hm b

/-- A complete actual collision supplies one rational full unit and fixed labels.
The very same witnesses give rational admission, real admission, its exact scalar,
and the product of the normalized real factors. -/
theorem shell_collision_rational_admission (n : ℕ) (hn : 1 ≤ n)
    (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m) (i j : ShellIndex n)
    (hmatch : V158.outerProfileMatch n hn m hm b i j) :
    ∃ a : VecQ, ∃ e d k : Bool,
      V138.FieldUnit a ∧ V138.FieldUnit (castQ a) ∧
      (∀ v : VecR, V151.collisionLinear (physicalVec b.1) (physicalVec i.1)
        (physicalVec j.1) v = fieldMul (castQ a) (V146.galoisMap e d k v)) ∧
      (∀ v : VecR, V151.admissionOperator (physicalVec b.1) (castQ a) e d k v =
        (n : ℝ)⁻¹ • star (physicalVec j.1) (star (physicalVec i.1) v)) ∧
      (∀ v : VecQ, V151.admissionOperator (physicalQ b.1) a e d k v =
        (n : ℚ)⁻¹ • star (physicalQ j.1) (star (physicalQ i.1) v)) ∧
      (∀ v z : VecQ,
        V133.weightedInner (V151.admissionOperator (physicalQ b.1) a e d k v) z +
        V133.weightedInner v (V151.admissionOperator (physicalQ b.1) a e d k z) =
          (2 * V133.weightedInner (physicalQ j.1) (octConj (physicalQ i.1)) / n) *
            V133.weightedInner v z) ∧
      V138.ScalarSymmetric (V151.admissionOperator (physicalQ b.1) a e d k) ∧
      (∀ v z : VecR,
        V133.weightedInner (V151.admissionOperator (physicalVec b.1) (castQ a) e d k v) z +
        V133.weightedInner v (V151.admissionOperator (physicalVec b.1) (castQ a) e d k z) =
          (2 * V133.weightedInner (physicalVec j.1) (octConj (physicalVec i.1)) / n) *
            V133.weightedInner v z) ∧
      V138.ScalarSymmetric (V151.admissionOperator (physicalVec b.1) (castQ a) e d k) ∧
      (∀ v : VecR, V151.admissionOperator (physicalVec b.1) (castQ a) e d k v =
        star (shellUnitVec n j) (star (shellUnitVec n i) v)) := by
  have hN := (outerProfileMatch_iff_rational_pb n hn m hm b i j).mp hmatch
  obtain ⟨a, e, d, k, hu, hrep, heqR, heqQ, hsQ, hsymQ⟩ :=
    V151.actual_collision_rational_admission (physicalQ b.1) (physicalQ i.1)
      (physicalQ j.1) (physicalQ_ne_zero hm b) (physicalQ_norm_pos hn i)
      (by rw [physicalQ_norm_shell i, physicalQ_norm_shell j]) hN
  simp only [castQ_physicalQ, physicalVec_norm_shell i.2, physicalQ_norm_shell]
    at hrep heqR heqQ hsQ
  have hsR (v z : VecR) :
      V133.weightedInner (V151.admissionOperator (physicalVec b.1) (castQ a) e d k v) z +
      V133.weightedInner v (V151.admissionOperator (physicalVec b.1) (castQ a) e d k z) =
        (2 * V133.weightedInner (physicalVec j.1) (octConj (physicalVec i.1)) / n) *
          V133.weightedInner v z := by
    rw [heqR v, heqR z]
    simpa only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      V151.scaled_pair_symmetric_part (n : ℝ)⁻¹ (physicalVec i.1) (physicalVec j.1) v z
  refine ⟨a, e, d, k, hu, fieldUnit_castQ a hu, hrep, heqR, heqQ, hsQ, hsymQ,
    hsR, ⟨_, hsR⟩, ?_⟩
  intro v
  rw [heqR]
  simpa only [V151.normalizedPairLinear_apply, physicalVec_norm_shell i.2] using
    normalizedPair_eq_shellUnitVec n i j v

/-- V161's finite-fiber law now applies to every actual positive-shell outer.
This is a bound on unit completions, not on the original integer factor pairs. -/
theorem shell_admission_exists_place_encard_le_two (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) (e d k : Bool) :
    ∃ p : V149.Place, ∀ (r i : V149.Place → ℝ),
      (V161.actualAdmissionFiber (physicalVec b.1) e d k p r i).encard ≤ 2 := by
  apply V161.actual_admission_exists_place_encard_le_two
  rw [← castQ_physicalQ]
  exact V151.castQ_ne_zero _ (physicalQ_ne_zero hm b)

end DesertOctavian.V162
