import ClockMaximum
import PhysicalLifts

/-! A two-parameter cross-shell family in the original coordinate algebra.
The transport is universal in all eight input coordinates. -/
noncomputable section
namespace DesertOctavian.V204

def familyX (s t : ℝ) : VecR := ![-3*t,0,0,0,0,0,s,t]
def familyY (s t : ℝ) : VecR := ![-3*s,0,0,0,0,0,-5*t,s]
def familyNorm (s t : ℝ) : ℝ := 3*(s^2+5*t^2)

/-- Ordinary field multiplier sqrt(2) + i sqrt(3), in the original basis. -/
def ratioFiveMultiplier : VecR := ![0,1,0,0,0,0,1,0]

/-- The coordinate field involution flipping sqrt(2) and fixing sqrt(3) and i. -/
def flipSqrtTwo (v : VecR) : VecR := ![v 0,-v 1,v 2,-v 3,v 4,-v 5,v 6,-v 7]

theorem ratioFiveMultiplier_norm : normSq ratioFiveMultiplier = 5 := by
  simp only [normSq, ratioFiveMultiplier, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem ratioFiveMultiplier_cm_zero :
    cm2 ratioFiveMultiplier = 0 ∧ cm3 ratioFiveMultiplier = 0 ∧
      cm6 ratioFiveMultiplier = 0 := by
  simp only [cm2, cm3, cm6, ratioFiveMultiplier, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The mechanism uses ordinary field multiplication after the field involution;
its left side is the original octavian product, without reassociation. -/
theorem family_semilinear_transport (s t : ℝ) (v : VecR) :
    star (familyY s t) v =
      fieldMul ratioFiveMultiplier (flipSqrtTwo (star (familyX s t) v)) := by
  funext i
  fin_cases i <;>
    simp only [star, fieldMul, familyX, familyY, ratioFiveMultiplier, flipSqrtTwo,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem familyX_norm (s t : ℝ) : normSq (familyX s t) = familyNorm s t := by
  simp only [familyX, normSq, familyNorm, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem familyY_norm (s t : ℝ) : normSq (familyY s t) = 5*familyNorm s t := by
  simp only [familyY, normSq, familyNorm, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem familyNorm_pos (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0) : 0 < familyNorm s t := by
  rcases h with hs | ht
  · have := sq_pos_of_ne_zero hs
    unfold familyNorm
    nlinarith [sq_nonneg t]
  · have := sq_pos_of_ne_zero ht
    unfold familyNorm
    nlinarith [sq_nonneg s]

theorem family_norm_transport (s t : ℝ) (v : VecR) :
    normSq (star (familyY s t) v) = 5*normSq (star (familyX s t) v) := by
  rw [normSq_star, normSq_star, familyX_norm, familyY_norm]
  ring

theorem family_cm2_transport (s t : ℝ) (v : VecR) :
    cm2 (star (familyY s t) v) = -5*cm2 (star (familyX s t) v) := by
  simp only [cm2, star, familyX, familyY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem family_cm3_transport (s t : ℝ) (v : VecR) :
    cm3 (star (familyY s t) v) = 5*cm3 (star (familyX s t) v) := by
  simp only [cm3, star, familyX, familyY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem family_cm6_transport (s t : ℝ) (v : VecR) :
    cm6 (star (familyY s t) v) = -5*cm6 (star (familyX s t) v) := by
  simp only [cm6, star, familyX, familyY, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem family_fieldNorm_transport (s t : ℝ) (v : VecR) :
    fieldNormPoly (star (familyY s t) v) =
      625*fieldNormPoly (star (familyX s t) v) := by
  unfold fieldNormPoly
  rw [family_norm_transport, family_cm2_transport,
    family_cm3_transport, family_cm6_transport]
  ring

/-- Equality of the full normalized polynomial profiles, over every real input. -/
theorem family_profile_equal (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0) (v : VecR) :
    fieldNormPoly (leftRotate (familyY s t) v) =
      fieldNormPoly (leftRotate (familyX s t) v) := by
  have hn := familyNorm_pos s t h
  rw [fieldNormPoly_leftRotate _ _ (by rw [familyY_norm]; positivity),
    fieldNormPoly_leftRotate _ _ (by rw [familyX_norm]; exact hn),
    family_fieldNorm_transport, familyX_norm, familyY_norm]
  field_simp
  ring

/-- The family also acts by the original sphere rotations at every nonzero parameter pair. -/
def familySphereX (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0) : ClockSphere ≃ₜ ClockSphere :=
  sphereRotation (clockRotation (familyX s t)
    (by rw [familyX_norm]; exact familyNorm_pos s t h))

def familySphereY (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0) : ClockSphere ≃ₜ ClockSphere :=
  sphereRotation (clockRotation (familyY s t)
    (by rw [familyY_norm]; have := familyNorm_pos s t h; positivity))

theorem family_sphere_profile_equal (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0)
    (y : ClockSphere) :
    sphereFieldNorm (familySphereY s t h y) = sphereFieldNorm (familySphereX s t h y) := by
  change fieldNormPoly (unweigh (clockRotation (familyY s t) _ y)) =
    fieldNormPoly (unweigh (clockRotation (familyX s t) _ y))
  rw [unweigh_clockRotation, unweigh_clockRotation]
  exact family_profile_equal s t h (unweigh y)

theorem family_sphere_clock_equal (s t : ℝ) (h : s ≠ 0 ∨ t ≠ 0)
    (height : ℝ) (y : ClockSphere) :
    sphereClock height (familySphereY s t h y) = sphereClock height (familySphereX s t h y) := by
  unfold sphereClock phaseClock
  rw [family_sphere_profile_equal]

theorem familyX_fieldNorm (s t : ℝ) :
    fieldNormPoly (familyX s t) = (familyNorm s t ^ 2 - 72*s^2*t^2)^2 := by
  simp only [familyX, fieldNormPoly, normSq, cm2, cm3, cm6, familyNorm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem star_coordinateOne (x : VecR) : star x coordinateOne = x := by
  funext i
  fin_cases i <;> norm_num [star, coordinateOne, Fin.ext_iff] <;> rfl

/-- Whenever both parameters are nonzero, the common profile is not the identity profile. -/
theorem family_profile_at_one_lt (s t : ℝ) (hs : s ≠ 0) (ht : t ≠ 0) :
    fieldNormPoly (leftRotate (familyX s t) coordinateOne) < 1 := by
  have hn := familyNorm_pos s t (Or.inl hs)
  have hs2 : 0 < s^2 := sq_pos_of_ne_zero hs
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht
  have hp : 0 < s^2*t^2 := mul_pos hs2 ht2
  have hdecomp : familyNorm s t ^ 2 - 36*s^2*t^2 =
      9*((s^2+3*t^2)^2+16*t^4) := by unfold familyNorm; ring
  have hgap : 0 < familyNorm s t ^ 2 - 36*s^2*t^2 := by
    rw [hdecomp]
    positivity
  have hlow : -(familyNorm s t ^ 2) < familyNorm s t ^ 2 - 72*s^2*t^2 := by
    nlinarith
  have hupp : familyNorm s t ^ 2 - 72*s^2*t^2 < familyNorm s t ^ 2 := by
    nlinarith
  have hsq : (familyNorm s t ^ 2 - 72*s^2*t^2)^2 < familyNorm s t ^ 4 := by
    nlinarith [mul_pos (sub_pos.mpr hupp) (sub_pos.mpr hlow)]
  rw [fieldNormPoly_leftRotate _ _ (by rw [familyX_norm]; exact hn),
    star_coordinateOne, familyX_fieldNorm, familyX_norm]
  exact (div_lt_one (by positivity)).mpr hsq

def familyXCoefficients (s t : ℤ) : VecZ := ![-6*t,0,0,0,0,0,s+3*t,t]
def familyYCoefficients (s t : ℤ) : VecZ := ![-6*s,0,0,0,0,0,3*s-5*t,s]
def familyXStored (s t : ℤ) : VecZ := ![-36*t,0,0,0,0,0,12*s,12*t]
def familyYStored (s t : ℤ) : VecZ := ![-36*s,0,0,0,0,0,-60*t,12*s]

theorem familyX_lattice (s t : ℤ) :
    latticeVec (familyXCoefficients s t) = familyXStored s t := by
  funext i
  rw [latticeVec_apply]
  fin_cases i <;>
    simp only [familyXCoefficients, familyXStored, Generations.octB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem familyY_lattice (s t : ℤ) :
    latticeVec (familyYCoefficients s t) = familyYStored s t := by
  funext i
  rw [latticeVec_apply]
  fin_cases i <;>
    simp only [familyYCoefficients, familyYStored, Generations.octB,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem familyX_physical (s t : ℤ) :
    physicalVec (familyXStored s t) = familyX (s : ℝ) (t : ℝ) := by
  funext i
  fin_cases i <;>
    norm_num [physicalVec, castZ, familyXStored, familyX, Pi.smul_apply] <;> ring

theorem familyY_physical (s t : ℤ) :
    physicalVec (familyYStored s t) = familyY (s : ℝ) (t : ℝ) := by
  funext i
  fin_cases i <;>
    norm_num [physicalVec, castZ, familyYStored, familyY, Pi.smul_apply] <;> ring

theorem familyX_stored_norm (s t : ℤ) :
    Generations.normZ (familyXStored s t) = 144*(3*(s^2+5*t^2)) := by
  simp only [Generations.normZ, familyXStored, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem familyY_stored_norm (s t : ℤ) :
    Generations.normZ (familyYStored s t) = 144*(15*(s^2+5*t^2)) := by
  simp only [Generations.normZ, familyYStored, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

end DesertOctavian.V204
