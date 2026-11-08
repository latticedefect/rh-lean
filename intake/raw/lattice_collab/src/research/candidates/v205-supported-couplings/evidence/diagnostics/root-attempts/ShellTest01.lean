import CrossNormSigns
import HistoryMaps
import ClockMaximum
namespace DesertOctavian.V205
noncomputable section
/-- Rational physical coordinates retain the literal stored scale twelve. -/
def physicalQ (k : VecZ) : VecQ := fun i => (k i : ℚ) / 12

theorem castQ_physicalQ (k : VecZ) : castQ (physicalQ k) = physicalVec k := by
  funext i
  norm_num [castQ, physicalQ, physicalVec, castZ, Pi.smul_apply, smul_eq_mul]
  ring

/-- Original whole-sphere equality extends to every real PB input, even at
different shell norms. No same-shell collision predicate is substituted. -/
theorem actual_shell_profile_all_inputs (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : ShellIndex m) (j : ShellIndex n)
    (h : ∀ y : ClockSphere, sphereFieldNorm (V158.shellMap m hm i y) =
      sphereFieldNorm (V158.shellMap n hn j y)) :
    ∀ v : VecR, fieldNormPoly (leftRotate (physicalVec i.1) v) =
      fieldNormPoly (leftRotate (physicalVec j.1) v) := by
  have hs : sphereRotationProfile (shellRotation m hm i) =
      sphereRotationProfile (shellRotation n hn j) := funext h
  have he := (sphereProfile_eq_iff_euclidean _ _).mp hs
  intro v
  have hv := congrFun he (weigh v)
  unfold euclideanFieldProfile shellRotation at hv
  rw [← physicalVec_clockRotation hm i.property,
    ← physicalVec_clockRotation hn j.property,
    unweigh_clockRotation, unweigh_clockRotation, unweigh_weigh] at hv
  exact hv


end
end DesertOctavian.V205
