import HurwitzOrder

/-!+Exact norm adjustment for the rational Hamilton norm.  This module constructs
the corrected element; it does not assert existence of the initial residue lift.+-/

namespace DesertOctavian.V172

/-- Add a rational scalar to the actual quaternion and expand its norm. -/
theorem normSq_add_scalar (a : Quaternion ℚ) (s : ℚ) :
    Quaternion.normSq (a + (s : Quaternion ℚ)) =
      Quaternion.normSq a + 2 * s * a.re + s ^ 2 := by
  simp [Quaternion.normSq_def']
  ring

/-- Scalar correction with the same residue modulo `m`. -/
def normLift (a : Quaternion ℚ) (m c : ℤ) : Quaternion ℚ :=
  a + ((m * (1 - c) : ℤ) : Quaternion ℚ)

theorem normLift_sub (a : Quaternion ℚ) (m c : ℤ) :
    normLift a m c - a = ((m * (1 - c) : ℤ) : Quaternion ℚ) := by
  simp [normLift]

theorem normLift_scalar_isHurwitz (z : ℤ) : IsHurwitz (z : Q) := by
  have he : integerQ ![z, 0, 0, 0] = (z : Q) := by
    ext <;> simp [integerQ]
  rw [← he]
  exact integerQ_isHurwitz _

theorem normLift_isHurwitz {a : Q} (ha : IsHurwitz a) (m c : ℤ) :
    IsHurwitz (normLift a m c) :=
  isHurwitz_add ha (normLift_scalar_isHurwitz _)

/-- The correction retains the same residue, with an actual Hurwitz witness. -/
theorem normLift_same_residue (a : Q) (m c : ℤ) :
    ∃ h : Q, IsHurwitz h ∧ normLift a m c = a + (m : Q) * h := by
  refine ⟨((1 - c : ℤ) : Q), normLift_scalar_isHurwitz _, ?_⟩
  simp [normLift]

/-- An integral norm quotient and scalar derivative congruent to one give the
exact corrected norm. No primality or squarefreeness hypothesis is used. -/
theorem normLift_norm (a : Quaternion ℚ) (m c k : ℤ)
    (hn : Quaternion.normSq a = (m : ℚ) * c)
    (ht : 2 * a.re = 1 + (m : ℚ) * k) :
    Quaternion.normSq (normLift a m c) =
      (m : ℚ) + (m : ℚ) ^ 2 * ((k : ℚ) * (1 - c) + (1 - c) ^ 2) := by
  have hprod := congrArg (fun t : ℚ => (m : ℚ) * (1 - c) * t) ht
  simp only [normLift, Quaternion.normSq_def', Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_intCast, Quaternion.imI_intCast, Quaternion.imJ_intCast,
    Quaternion.imK_intCast, add_zero] at *
  push_cast at *
  nlinarith [hprod]

/-- The corrected norm is an integer congruent to `m` modulo `m²`. -/
theorem normLift_integer_norm (a : Quaternion ℚ) (m c k : ℤ)
    (hn : Quaternion.normSq a = (m : ℚ) * c)
    (ht : 2 * a.re = 1 + (m : ℚ) * k) :
    ∃ z : ℤ, Quaternion.normSq (normLift a m c) = (z : ℚ) ∧ m ^ 2 ∣ z - m := by
  refine ⟨m + m ^ 2 * (k * (1 - c) + (1 - c) ^ 2), ?_, ?_⟩
  · rw [normLift_norm a m c k hn ht]
    push_cast
    rfl
  · use k * (1 - c) + (1 - c) ^ 2
    ring

/-- Two divisibility bounds force the norm to saturate the desired positive
level. The first bound is obtained from the scalar `m`, the second from the
corrected lift; this theorem assumes no representation count. -/
theorem norm_level_saturation (m d z : ℤ) (hm : 0 < m) (hd : 0 < d)
    (hmd : m ∣ d) (hdm : d ∣ m ^ 2) (hdz : d ∣ z)
    (hz : m ^ 2 ∣ z - m) : d = m := by
  have hdm' : d ∣ m := by
    have hdiff : d ∣ z - m := dvd_trans hdm hz
    have := dvd_sub hdz hdiff
    simpa using this
  exact le_antisymm (Int.le_of_dvd hm hdm') (Int.le_of_dvd hd hmd)

end DesertOctavian.V172
