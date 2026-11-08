import MixedProfile

/-! Physical witnesses x=1+i, z=sqrt(2)+i, y0=(1+i*sqrt(3))/2.
All coordinates use the original ordered radical basis and scale12. -/
noncomputable section
namespace DesertOctavian

def mixedX12 : VecZ := fourSquareLift 1 1 0 0
def mixedZ12 : VecZ := fourSquareLift 0 1 1 1
def profileY12 : VecZ := Generations.octB 0

theorem mixedX12_coordinates : mixedX12 = ![12, 0, 0, 0, 12, 0, 0, 0] := by
  norm_num [mixedX12, fourSquareLift]

theorem mixedZ12_coordinates : mixedZ12 = ![0, 12, 0, 0, 12, 0, 0, 0] := by
  norm_num [mixedZ12, fourSquareLift]

theorem mixedX12_mem_shell : mixedX12 ∈ shell 2 := by
  rw [mem_shell]
  exact ⟨fourSquareLift_isOctavian 1 1 0 0, by
    norm_num [mixedX12, fourSquareLift_norm]⟩

theorem mixedZ12_mem_shell : mixedZ12 ∈ shell 3 := by
  rw [mem_shell]
  exact ⟨fourSquareLift_isOctavian 0 1 1 1, by
    norm_num [mixedZ12, fourSquareLift_norm]⟩

theorem profileY12_isOctavian : IsOctavian profileY12 := by
  refine ⟨![1, 0, 0, 0, 0, 0, 0, 0], ?_⟩
  funext i
  fin_cases i <;> decide

theorem profileY12_mem_shell : profileY12 ∈ shell 1 := by
  rw [mem_shell]
  exact ⟨profileY12_isOctavian, by decide⟩

theorem profileY_norm : ‖weigh (physicalVec profileY12)‖ = 1 := by
  have h := weigh_normSq (physicalVec profileY12)
  rw [physicalVec_norm_shell profileY12_mem_shell] at h
  norm_num only [Nat.cast_one] at h
  nlinarith [norm_nonneg (weigh (physicalVec profileY12))]

def profileY : ClockSphere := ⟨weigh (physicalVec profileY12), by
  simpa only [Metric.mem_sphere, dist_zero_right] using profileY_norm⟩

@[simp] theorem profileY_unweigh : unweigh (profileY : ClockEuclidean) =
    physicalVec profileY12 := unweigh_weigh _

theorem mixedX_norm : normSq (physicalVec mixedX12) = 2 := by
  have h : Generations.normZ mixedX12 = 288 := by decide
  rw [physicalVec_norm, h]
  norm_num

theorem mixedZ_norm : normSq (physicalVec mixedZ12) = 3 := by
  have h : Generations.normZ mixedZ12 = 432 := by decide
  rw [physicalVec_norm, h]
  norm_num

private def xQ : VecQ := ![1, 0, 0, 0, 1, 0, 0, 0]
private def zQ : VecQ := ![0, 1, 0, 0, 1, 0, 0, 0]
private def yQ : VecQ := ![1/2, 0, 0, 0, 0, 0, 1/2, 0]

private theorem mixedX_castQ : physicalVec mixedX12 = castQ xQ := by
  funext i
  fin_cases i <;> norm_num [physicalVec, mixedX12, fourSquareLift,
    castZ, castQ, xQ]

private theorem mixedZ_castQ : physicalVec mixedZ12 = castQ zQ := by
  funext i
  fin_cases i <;> norm_num [physicalVec, mixedZ12, fourSquareLift,
    castZ, castQ, zQ]

private theorem profileY_castQ : physicalVec profileY12 = castQ yQ := by
  funext i
  fin_cases i <;> norm_num [physicalVec, profileY12, Generations.octB,
    castZ, castQ, yQ]

private theorem forward_raw : fieldNormPoly (star zQ (star xQ yQ)) = 1 := by
  simp only [fieldNormPoly, normSq, cm2, cm3, cm6, star, xQ, zQ, yQ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
private theorem reverse_raw : fieldNormPoly (star xQ (star zQ yQ)) = 1089 := by
  simp only [fieldNormPoly, normSq, cm2, cm3, cm6, star, xQ, zQ, yQ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem mixed_profile_forward_value :
    9 * orderedSphereProfile (physicalVec mixedX12) (physicalVec mixedZ12) profileY =
      (1 : ℝ) / 144 := by
  unfold orderedSphereProfile
  rw [profileY_unweigh, fieldNormPoly_two_rotations _ _ _
    (by rw [mixedX_norm]; norm_num) (by rw [mixedZ_norm]; norm_num),
    mixedX_norm, mixedZ_norm, mixedX_castQ, mixedZ_castQ, profileY_castQ]
  have hs1 := star_ratCast xQ yQ
  have hs2 := star_ratCast zQ (star xQ yQ)
  change star (castQ xQ) (castQ yQ) = _ at hs1
  change star (castQ zQ) (castQ (star xQ yQ)) = _ at hs2
  have hf := fieldNormPoly_ratCast (star zQ (star xQ yQ))
  change fieldNormPoly (castQ (star zQ (star xQ yQ))) = _ at hf
  rw [hs1, hs2, hf, forward_raw]
  norm_num

theorem mixed_profile_reverse_value :
    9 * orderedSphereProfile (physicalVec mixedZ12) (physicalVec mixedX12) profileY =
      (121 : ℝ) / 16 := by
  unfold orderedSphereProfile
  rw [profileY_unweigh, fieldNormPoly_two_rotations _ _ _
    (by rw [mixedZ_norm]; norm_num) (by rw [mixedX_norm]; norm_num),
    mixedX_norm, mixedZ_norm, mixedX_castQ, mixedZ_castQ, profileY_castQ]
  have hs1 := star_ratCast zQ yQ
  have hs2 := star_ratCast xQ (star zQ yQ)
  change star (castQ zQ) (castQ yQ) = _ at hs1
  change star (castQ xQ) (castQ (star zQ yQ)) = _ at hs2
  have hf := fieldNormPoly_ratCast (star xQ (star zQ yQ))
  change fieldNormPoly (castQ (star xQ (star zQ yQ))) = _ at hf
  rw [hs1, hs2, hf, reverse_raw]
  norm_num

#print axioms mixedX12_mem_shell
#print axioms mixedZ12_mem_shell
#print axioms profileY12_mem_shell
#print axioms profileY_unweigh
#print axioms mixed_profile_forward_value
#print axioms mixed_profile_reverse_value
end DesertOctavian
