import CrossNormSigns
import SignSupport
import HistoryMaps
import ClockMaximum

namespace DesertOctavian.V205
noncomputable section

/-- The all-positive pattern imposes no coordinate restriction here. Each
other pattern permits one of two complementary four-coordinate supports. -/
def signSupport (e d : Bool) (x : VecR) : Prop :=
  if e then
    if d then True else supportCut {0,2,4,7} {1,3,5,6} x
  else
    if d then supportCut {0,3,6,7} {1,2,4,5} x
    else supportCut {0,1,5,7} {2,3,4,6} x

def linkedTransport (x y : VecR) (a b : ℝ) (e d : Bool) : Prop :=
  ∀ v : VecR,
    a * cm2 (star y v) = (if e then 1 else -1) * b * cm2 (star x v) ∧
    a * cm3 (star y v) = (if d then 1 else -1) * b * cm3 (star x v) ∧
    a * cm6 (star y v) =
      (if e then 1 else -1) * (if d then 1 else -1) * b * cm6 (star x v)

/-- Both lifts obey the same sign-selected cut. This is a necessary
condition; membership in the cut does not assert a collision. -/
theorem linkedTransport_support (x y : VecR) (a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (e d : Bool)
    (h : linkedTransport x y a b e d) : signSupport e d x ∧ signSupport e d y := by
  cases e <;> cases d
  · apply transport_cut_mmp x y a b ha hb
    · intro v; simpa [linkedTransport] using (h v).1
    · intro v; simpa [linkedTransport] using (h v).2.1
    · intro v; simpa [linkedTransport] using (h v).2.2
  · apply transport_cut_mpm x y a b ha hb
    · intro v; simpa [linkedTransport] using (h v).1
    · intro v; simpa [linkedTransport] using (h v).2.1
    · intro v; simpa [linkedTransport] using (h v).2.2
  · apply transport_cut_pmm x y a b ha hb
    · intro v; simpa [linkedTransport] using (h v).1
    · intro v; simpa [linkedTransport] using (h v).2.1
    · intro v; simpa [linkedTransport] using (h v).2.2
  · exact ⟨True.intro, True.intro⟩

/-- Full-profile equality at arbitrary positive rational norms supplies the
linked signs, together with the necessary support of both original lifts. -/
theorem cross_norm_profile_iff_supported (x y : VecQ)
    (hx : 0 < normSq (castQ x)) (hy : 0 < normSq (castQ y)) :
    (∀ v : VecR, fieldNormPoly (leftRotate (castQ x) v) =
      fieldNormPoly (leftRotate (castQ y) v)) ↔
    ∃ e d : Bool,
      linkedTransport (castQ x) (castQ y) (normSq (castQ x)) (normSq (castQ y)) e d ∧
      signSupport e d (castQ x) ∧ signSupport e d (castQ y) := by
  constructor
  · intro hp
    obtain ⟨e, d, h⟩ := (cross_norm_profile_iff x y hx hy).mp hp
    exact ⟨e, d, h, linkedTransport_support _ _ _ _ (ne_of_gt hx) (ne_of_gt hy) e d h⟩
  · rintro ⟨e, d, h, _⟩
    exact (cross_norm_profile_iff x y hx hy).mpr ⟨e, d, h⟩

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

/-- Exact complete-shell endpoint. The original physical lifts and sphere
maps give one uniform sign pair, and both obey its necessary support cut. -/
theorem actual_shell_profile_sign_support (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (i : ShellIndex m) (j : ShellIndex n)
    (h : ∀ y : ClockSphere, sphereFieldNorm (V158.shellMap m hm i y) =
      sphereFieldNorm (V158.shellMap n hn j y)) :
    ∃ e d : Bool,
      linkedTransport (physicalVec i.1) (physicalVec j.1) (m : ℝ) (n : ℝ) e d ∧
      signSupport e d (physicalVec i.1) ∧ signSupport e d (physicalVec j.1) := by
  have hx : 0 < normSq (castQ (physicalQ i.1)) := by
    rw [castQ_physicalQ]
    exact physicalVec_norm_pos hm i.property
  have hy : 0 < normSq (castQ (physicalQ j.1)) := by
    rw [castQ_physicalQ]
    exact physicalVec_norm_pos hn j.property
  have hp : ∀ v : VecR,
      fieldNormPoly (leftRotate (castQ (physicalQ i.1)) v) =
      fieldNormPoly (leftRotate (castQ (physicalQ j.1)) v) := by
    simpa only [castQ_physicalQ] using actual_shell_profile_all_inputs m n hm hn i j h
  obtain ⟨e, d, ht, hi, hj⟩ :=
    (cross_norm_profile_iff_supported (physicalQ i.1) (physicalQ j.1) hx hy).mp hp
  simp only [castQ_physicalQ, physicalVec_norm_shell i.property,
    physicalVec_norm_shell j.property] at ht hi hj
  exact ⟨e, d, ht, hi, hj⟩

end
end DesertOctavian.V205
