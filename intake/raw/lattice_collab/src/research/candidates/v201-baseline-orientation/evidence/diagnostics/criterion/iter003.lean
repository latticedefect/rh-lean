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
  ext j
  fin_cases j <;>
    simp [V150.castQ_fieldOne, realAxis, fieldMul, V146.galoisMap]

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
  exact castQ_injective h ▸ hu

/-- Necessary finite test for every positive actual shell, retaining physical k/12. -/
theorem preservingProfile_unitTest (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h : V159.preservingProfile m hm b) : unitTest (V162.physicalQ b.1) := by
  apply profile_fieldUnit _ (ne_of_gt (V162.physicalQ_norm_pos hm b))
  exact (V162.preservingProfile_iff_rational_pb m hm b).mp h

theorem preservingProfile_fieldUnit (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h : V159.preservingProfile m hm b) :
    V138.FieldUnit (outerMultiplier (V162.physicalQ b.1)) :=
  preservingProfile_unitTest m hm b h

end DesertOctavian.V201
