import LatticeIntegral

/-! The quarter fiber of the original physical lattice has at most two scaled
field-norm integers. The orientation is retained, not cancelled. This does not
assert that arbitrary sign flips preserve the lattice or that every fiber has
both orientations. The integer here is `9 * fieldNormPoly`, not a gate index. -/
namespace DesertOctavian.V129

def quarterTwo (u : VecR) : ℝ := normSq u ^ 2 - 2 * cm2 u ^ 2
def quarterThree (u : VecR) : ℝ := normSq u ^ 2 - 3 * cm3 u ^ 2
def quarterSix (u : VecR) : ℝ := normSq u ^ 2 - 6 * cm6 u ^ 2

/-- Equality of the actual norm and all three quarter measurements. -/
def SameQuarterFiber (u v : VecR) : Prop :=
  normSq u = normSq v ∧ quarterTwo u = quarterTwo v ∧
    quarterThree u = quarterThree v ∧ quarterSix u = quarterSix v

/-- The signed cubic coordinate, integral on the original lattice. -/
def latticeOrientation (c : VecZ) : ℤ :=
  latticeQ c * latticeC c * (latticeQ c - 2 * latticeE c)

/-- The orientation-independent integer part on a represented quarter fiber. -/
def latticeEvenPart (c : VecZ) : ℤ :=
  latticeFieldInteger c - 12 * latticeN c * latticeOrientation c

def evenPart (n x y z : ℝ) : ℝ :=
  9 * ((n ^ 2 + 2 * x - 3 * y - 6 * z) ^ 2 - 8 * (n ^ 2 * x + 9 * y * z))

theorem sameQuarterFiber_squares {u v : VecR} (h : SameQuarterFiber u v) :
    normSq u = normSq v ∧ cm2 u ^ 2 = cm2 v ^ 2 ∧
      cm3 u ^ 2 = cm3 v ^ 2 ∧ cm6 u ^ 2 = cm6 v ^ 2 := by
  rcases h with ⟨hn, h2, h3, h6⟩
  unfold quarterTwo at h2
  unfold quarterThree at h3
  unfold quarterSix at h6
  rw [hn] at h2 h3 h6
  exact ⟨hn, by linarith, by linarith, by linarith⟩

theorem latticeOrientation_eval (c : VecZ) :
    (latticeOrientation c : ℝ) =
      36 * cm2 (physicalVec (latticeVec c)) * cm3 (physicalVec (latticeVec c)) *
        cm6 (physicalVec (latticeVec c)) := by
  simp only [latticeOrientation, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
  rw [← latticeQ_eval, ← latticeC_eval, ← latticeE_eval]
  ring

theorem fieldNorm_even_orientation (u : VecR) :
    9 * fieldNormPoly u =
      evenPart (normSq u) (cm2 u ^ 2) (cm3 u ^ 2) (cm6 u ^ 2) +
        432 * normSq u * cm2 u * cm3 u * cm6 u := by
  unfold fieldNormPoly evenPart
  ring

theorem latticeEvenPart_eval (c : VecZ) :
    (latticeEvenPart c : ℝ) =
      evenPart (normSq (physicalVec (latticeVec c)))
        (cm2 (physicalVec (latticeVec c)) ^ 2)
        (cm3 (physicalVec (latticeVec c)) ^ 2)
        (cm6 (physicalVec (latticeVec c)) ^ 2) := by
  simp only [latticeEvenPart, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
  rw [← latticeFieldInteger_eval, ← latticeN_eval, latticeOrientation_eval,
    fieldNorm_even_orientation]
  ring

theorem latticeOrientation_sq_eval (c : VecZ) :
    (latticeOrientation c : ℝ) ^ 2 =
      1296 * cm2 (physicalVec (latticeVec c)) ^ 2 *
        cm3 (physicalVec (latticeVec c)) ^ 2 *
        cm6 (physicalVec (latticeVec c)) ^ 2 := by
  rw [latticeOrientation_eval]
  ring

/-- The unsigned quarter data fix the even integer and the orientation square. -/
theorem sameQuarterFiber_integer_invariants {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d))) :
    latticeN c = latticeN d ∧ latticeEvenPart c = latticeEvenPart d ∧
      latticeOrientation c ^ 2 = latticeOrientation d ^ 2 := by
  rcases sameQuarterFiber_squares h with ⟨hn, h2, h3, h6⟩
  constructor
  · exact_mod_cast (show (latticeN c : ℝ) = latticeN d by
      simpa only [latticeN_eval] using hn)
  constructor
  · have he : (latticeEvenPart c : ℝ) = latticeEvenPart d := by
      rw [latticeEvenPart_eval, latticeEvenPart_eval, hn, h2, h3, h6]
    exact_mod_cast he
  · have he : (latticeOrientation c : ℝ) ^ 2 = (latticeOrientation d : ℝ) ^ 2 := by
      rw [latticeOrientation_sq_eval, latticeOrientation_sq_eval, h2, h3, h6]
    exact_mod_cast he

theorem sameQuarterFiber_orientation {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d))) :
    latticeOrientation c = latticeOrientation d ∨
      latticeOrientation c = -latticeOrientation d :=
  sq_eq_sq_iff_eq_or_eq_neg.mp (sameQuarterFiber_integer_invariants h).2.2

theorem sameQuarterFiber_integer_difference {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d))) :
    latticeFieldInteger c - latticeFieldInteger d =
      12 * latticeN d * (latticeOrientation c - latticeOrientation d) := by
  obtain ⟨hn, he, _⟩ := sameQuarterFiber_integer_invariants h
  unfold latticeEvenPart at he
  rw [hn] at he
  nlinarith only [he]

/-- Every actual point in the reference quarter fiber has one of these two
integer values. This is an upper bound on the outputs, not an occupancy claim. -/
theorem sameQuarterFiber_at_most_two {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d))) :
    latticeFieldInteger c = latticeFieldInteger d ∨
      latticeFieldInteger c =
        latticeFieldInteger d - 24 * latticeN d * latticeOrientation d := by
  have hj := sameQuarterFiber_integer_difference h
  rcases sameQuarterFiber_orientation h with ho | ho
  · left
    rw [ho, sub_self, mul_zero] at hj
    exact sub_eq_zero.mp hj
  · right
    rw [ho] at hj
    nlinarith only [hj]

/-- A polynomial form of the same integer two-value constraint. -/
theorem sameQuarterFiber_integer_quadratic {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d))) :
    (latticeFieldInteger c - latticeFieldInteger d) *
      (latticeFieldInteger c - latticeFieldInteger d +
        24 * latticeN d * latticeOrientation d) = 0 := by
  rcases sameQuarterFiber_at_most_two h with hj | hj <;> rw [hj] <;> ring

/-- Exact degeneracy condition for the two displayed candidate values. -/
theorem integer_branches_coincide_iff (c : VecZ) :
    latticeFieldInteger c =
      latticeFieldInteger c - 24 * latticeN c * latticeOrientation c ↔
        latticeN c = 0 ∨ latticeOrientation c = 0 := by
  constructor
  · intro h
    have hz : latticeN c * latticeOrientation c = 0 := by nlinarith only [h]
    exact mul_eq_zero.mp hz
  · rintro (hn | ho)
    · simp [hn]
    · simp [ho]

/-- At nonzero norm, the actual integer output distinguishes the retained
orientation; at norm zero the displayed candidates coincide. -/
theorem sameQuarterFiber_integer_eq_iff {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d)))
    (hn : latticeN d ≠ 0) :
    latticeFieldInteger c = latticeFieldInteger d ↔
      latticeOrientation c = latticeOrientation d := by
  have hj := sameQuarterFiber_integer_difference h
  constructor
  · intro he
    rw [he, sub_self] at hj
    have hz : latticeN d * (latticeOrientation c - latticeOrientation d) = 0 := by
      nlinarith only [hj]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hn)
  · intro he
    rw [he, sub_self, mul_zero] at hj
    exact sub_eq_zero.mp hj

theorem latticeFieldInteger_nonneg (c : VecZ) : 0 ≤ latticeFieldInteger c := by
  have hp := fieldNormPoly_nonneg (physicalVec (latticeVec c))
  have he := latticeFieldInteger_eval c
  have hi : (0 : ℝ) ≤ (latticeFieldInteger c : ℝ) := by nlinarith only [hp, he]
  exact_mod_cast hi

/-- Positivity can exclude the reflected candidate without asserting that a
formal orientation reversal is a lattice operation. -/
theorem sameQuarterFiber_single_of_reflected_negative {c d : VecZ}
    (h : SameQuarterFiber (physicalVec (latticeVec c)) (physicalVec (latticeVec d)))
    (hneg : latticeFieldInteger d - 24 * latticeN d * latticeOrientation d < 0) :
    latticeFieldInteger c = latticeFieldInteger d := by
  rcases sameQuarterFiber_at_most_two h with hj | hj
  · exact hj
  · have hp := latticeFieldInteger_nonneg c
    rw [hj] at hp
    omega

end DesertOctavian.V129
