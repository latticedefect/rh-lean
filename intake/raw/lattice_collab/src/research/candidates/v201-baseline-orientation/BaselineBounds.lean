import ShellProfile
import PhysicalShell

noncomputable section
namespace DesertOctavian.V201

/-- On the full transverse plane the literal conjugated outer is -H. -/
theorem outer_transverse (b v : VecR) (h0 : b 0 = 0) (h4 : b 4 = 0) :
    V134.outer b v = -(normSq b) • star unitI v := by
  have hj : unitJ b = (-1 : ℝ) • b := by
    funext i
    fin_cases i <;> simp [unitJ, h0, h4]
  change star b (star unitI (star (octConj b) v)) = _
  rw [unitI_intertwines, hj, star_smul_left, star_octConj_right,
    star_smul_right, star_smul_right, smul_smul]
  congr 1
  ring

theorem normalizedOuter_transverse (b v : VecR) (hb : normSq b ≠ 0)
    (h0 : b 0 = 0) (h4 : b 4 = 0) :
    V151.normalizedOuterLinear b v = -star unitI v := by
  rw [V151.normalizedOuterLinear_apply, outer_transverse b v h0 h4, smul_smul]
  simp [hb]

/-- A sufficient preserving family on every complete positive actual shell. -/
theorem preservingProfile_of_transverse (m : ℕ) (hm : 1 ≤ m) (b : ShellIndex m)
    (h0 : b.val 0 = 0) (h4 : b.val 4 = 0) :
    V159.preservingProfile m hm b := by
  apply (V162.preservingProfile_iff_pb m hm b).mpr
  intro v
  have hp0 : physicalVec b.val 0 = 0 := by simp [physicalVec, castZ, h0]
  have hp4 : physicalVec b.val 4 = 0 := by simp [physicalVec, castZ, h4]
  rw [normalizedOuter_transverse _ v (ne_of_gt (physicalVec_norm_pos hm b.property)) hp0 hp4,
    fieldNormPoly_neg, unitI_fieldNorm]

end DesertOctavian.V201
