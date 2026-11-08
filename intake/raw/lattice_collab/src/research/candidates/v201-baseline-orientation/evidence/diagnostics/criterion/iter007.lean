import ShellAdmission
import SemilinearProfile

/-! Finite rational tests for the unchanged all-sphere outer profile. -/
namespace DesertOctavian.V201

/-- The multiplier is forced by the image of the actual field identity. -/
def outerMultiplier (b : VecQ) : VecQ :=
  V151.normalizedOuterLinear b V150.fieldOneQ

/-- The complete field-unit equation is a finite rational test. -/
def unitTest (b : VecQ) : Prop := V138.FieldUnit (outerMultiplier b)

instance (b : VecQ) : Decidable (unitTest b) :=
  inferInstanceAs (Decidable (_ = _))

theorem castQ_injective : Function.Injective castQ := by
  intro a b h
  ext j
  have hj := congrFun h j
  change (a j : ℝ) = (b j : ℝ) at hj
  exact_mod_cast hj

theorem fieldGalois_fieldOne (a : VecQ) (e d k : Bool) :
    fieldMul (castQ a) (V146.galoisMap e d k (castQ V150.fieldOneQ)) = castQ a := by
  rw [V150.galoisMap_castQ, fieldMul_ratCast]
  apply congrArg castQ
  ext j
  fin_cases j <;>
    simp [V150.fieldOneQ, fieldMul, V146.galoisMap]

/-- Full profile preservation forces a unit at the image of one. -/
theorem profile_fieldUnit (b : VecQ) (hb : normSq b ≠ 0)
    (hP : ∀ x : VecR, fieldNormPoly (V151.normalizedOuterLinear (castQ b) x) =
      fieldNormPoly x) : unitTest b := by
  have hbR : normSq (castQ b) ≠ 0 := by
    change normR (castQ b) ≠ 0
    rw [normSq_ratCast]
    exact_mod_cast hb
  obtain ⟨a, e, d, k, hu, hrep⟩ :=
    V150.rational_linear_profile_representation (V151.normalizedOuterLinear (castQ b))
      (fun x => ⟨V151.normalizedOuterLinear b x,
        V151.normalizedOuterLinear_castQ b x⟩)
      (fun x => V151.normalizedOuterLinear_norm _ x hbR) hP
  have h := hrep (castQ V150.fieldOneQ)
  rw [V151.normalizedOuterLinear_castQ, fieldGalois_fieldOne] at h
  change V138.FieldUnit (V151.normalizedOuterLinear b V150.fieldOneQ)
  rw [castQ_injective h]
  exact hu

theorem unitTest_iff_modulus (b : VecQ) :
    unitTest b ↔ normSq (outerMultiplier b) = 1 ∧
      cm2 (outerMultiplier b) = 0 ∧ cm3 (outerMultiplier b) = 0 ∧
      cm6 (outerMultiplier b) = 0 :=
  V154.fieldUnit_iff_modulus _

section Ring
variable {R : Type*} [CommRing R]

/-- The unnormalized image of one uses no divisions. -/
def rawMultiplier (b : Fin 8 → R) : Fin 8 → R :=
  V134.outer b ![1,0,0,0,0,0,0,0]

/-- Three exact integral quartic equations; no profile samples are used. -/
def rawUnitTest (b : Fin 8 → R) : Prop :=
  cm2 (rawMultiplier b) = 0 ∧ cm3 (rawMultiplier b) = 0 ∧ cm6 (rawMultiplier b) = 0

instance [DecidableEq R] (b : Fin 8 → R) : Decidable (rawUnitTest b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem rawMultiplier_eq (b : Fin 8 → R) :
    rawMultiplier b = ![0,
      2*b 0*b 5+2*b 1*b 4, -2*b 0*b 6+2*b 2*b 4,
      -2*b 0*b 7+2*b 3*b 4,
      2*(b 0^2+b 4^2)-normSq b,
      -2*b 0*b 1+2*b 4*b 5, 2*b 0*b 2+2*b 4*b 6,
      2*b 0*b 3+2*b 4*b 7] := by
  ext j
  fin_cases j <;>
    simp [rawMultiplier, V134.outer, V134.h, star, octConj, normSq] <;> ring

theorem rawMultiplier_smul (c : R) (b : Fin 8 → R) :
    rawMultiplier (c • b) = c^2 • rawMultiplier b := by
  have hc : octConj (c • b) = c • octConj b := by
    ext j
    fin_cases j <;> simp [octConj, mul_neg]
  simp only [rawMultiplier, V134.outer, hc, star_smul_left, star_smul_right,
    smul_smul, pow_two]

theorem rawMultiplier_map {S : Type*} [CommRing S] (f : R →+* S)
    (b : Fin 8 → R) :
    rawMultiplier (fun j => f (b j)) = fun j => f (rawMultiplier b j) := by
  rw [rawMultiplier_eq, rawMultiplier_eq, normSq_map]
  ext j
  fin_cases j <;> simp [map_ofNat]

theorem cm2_map {S : Type*} [CommRing S] (f : R →+* S) (b : Fin 8 → R) :
    cm2 (fun j => f (b j)) = f (cm2 b) := by simp [cm2, map_ofNat]

theorem cm3_map {S : Type*} [CommRing S] (f : R →+* S) (b : Fin 8 → R) :
    cm3 (fun j => f (b j)) = f (cm3 b) := by simp [cm3, map_ofNat]

theorem cm6_map {S : Type*} [CommRing S] (f : R →+* S) (b : Fin 8 → R) :
    cm6 (fun j => f (b j)) = f (cm6 b) := by simp [cm6, map_ofNat]

theorem rawUnitTest_map_iff {S : Type*} [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (b : Fin 8 → R) :
    rawUnitTest (fun j => f (b j)) ↔ rawUnitTest b := by
  have hzero (x : R) : f x = 0 ↔ x = 0 := by
    rw [← f.map_zero]
    exact hf.eq_iff
  simp only [rawUnitTest, rawMultiplier_map, cm2_map, cm3_map, cm6_map, hzero]

end Ring

theorem rawUnitTest_smul_iff {K : Type*} [Field K] (c : K) (hc : c ≠ 0)
    (b : Fin 8 → K) : rawUnitTest (c • b) ↔ rawUnitTest b := by
  simp only [rawUnitTest, rawMultiplier_smul, cm2_smul, cm3_smul, cm6_smul]
  simp [hc]

theorem unitTest_iff_rawUnitTest (b : VecQ) (hb : normSq b ≠ 0) :
    unitTest b ↔ rawUnitTest b := by
  rw [unitTest_iff_modulus]
  have hn : normSq (outerMultiplier b) = 1 := by
    rw [outerMultiplier, V151.normalizedOuterLinear_norm b _ hb]
    norm_num [V150.fieldOneQ, normSq, Matrix.cons_val]
  rw [hn]
  simp only [true_and, outerMultiplier, V151.normalizedOuterLinear_apply,
    cm2_smul, cm3_smul, cm6_smul]
  change (_ = 0 ∧ _ = 0 ∧ _ = 0) ↔ rawUnitTest b
  simp [rawUnitTest, rawMultiplier, V150.fieldOneQ, hb]

/-- Clearing the physical denominator is exact on the original stored integers. -/
theorem rawUnitTest_physicalQ_iff (k : VecZ) :
    rawUnitTest (V162.physicalQ k) ↔ rawUnitTest k := by
  have hp : V162.physicalQ k = (12 : ℚ)⁻¹ • (fun j => (k j : ℚ)) := by
    ext j
    simp [V162.physicalQ, div_eq_mul_inv, mul_comm]
  rw [hp, rawUnitTest_smul_iff _ (by norm_num)]
  exact rawUnitTest_map_iff (Int.castRingHom ℚ) Int.cast_injective k

/-- Necessary finite test for every positive actual shell, retaining physical k/12. -/
theorem preservingProfile_unitTest (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h : V159.preservingProfile m hm b) : unitTest (V162.physicalQ b.1) := by
  apply profile_fieldUnit _ (ne_of_gt (V162.physicalQ_norm_pos hm b))
  exact (V162.preservingProfile_iff_rational_pb m hm b).mp h

theorem preservingProfile_fieldUnit (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h : V159.preservingProfile m hm b) :
    V138.FieldUnit (outerMultiplier (V162.physicalQ b.1)) :=
  preservingProfile_unitTest m hm b h

/-- Actual full-sphere preservation implies the finite raw integer test. -/
theorem preservingProfile_rawUnitTest (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h : V159.preservingProfile m hm b) : rawUnitTest b.1 := by
  apply (rawUnitTest_physicalQ_iff b.1).mp
  apply (unitTest_iff_rawUnitTest _ (ne_of_gt (V162.physicalQ_norm_pos hm b))).mp
  exact preservingProfile_unitTest m hm b h

end DesertOctavian.V201
