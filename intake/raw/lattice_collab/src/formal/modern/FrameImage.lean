import IntegerFrame

/-! Exact image of the preserved integer frame in the original octavian
coefficient lattice. All coordinates and axis coefficients are those of V127. -/
namespace DesertOctavian.V171
open scoped BigOperators

/-- Numerator of reconstruction in the original integer coefficient basis. -/
def frameNumerator (D : VecZ) (t : Fin 8) : ℤ :=
  ∑ i : Fin 8, D i * frameAxisCoeff i t

/-- Exact divisibility needed for reconstruction to have integer coefficients. -/
def FrameAdmissible (D : VecZ) : Prop :=
  ∀ t : Fin 8, (4 : ℤ) ∣ frameNumerator D t

/-- Reconstruction is an integer inverse on precisely the admissible frame. -/
def frameInverse (D : VecZ) : VecZ := fun t => frameNumerator D t / 4

theorem frameNumerator_integerFrame (c : VecZ) (t : Fin 8) :
    frameNumerator (integerFrame c) t = 4 * c t :=
  (integerFrame_coefficient_reconstruction c t).symm

theorem frameAdmissible_integerFrame (c : VecZ) :
    FrameAdmissible (integerFrame c) := by
  intro t
  rw [frameNumerator_integerFrame]
  exact dvd_mul_right 4 (c t)

theorem frameInverse_integerFrame (c : VecZ) :
    frameInverse (integerFrame c) = c := by
  funext t
  simp [frameInverse, frameNumerator_integerFrame]

/-- The matching reconstruction identity in the opposite order, using the
literal eight-coordinate maps rather than an unconstrained replacement lattice. -/
theorem integerFrame_frameNumerator (D : VecZ) (t : Fin 8) :
    integerFrame (frameNumerator D) t = 4 * D t := by
  fin_cases t <;>
    simp only [integerFrame, frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem integerFrame_four_mul (c : VecZ) (t : Fin 8) :
    integerFrame (fun i => 4 * c i) t = 4 * integerFrame c t := by
  fin_cases t <;>
    simp only [integerFrame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

theorem integerFrame_frameInverse {D : VecZ} (h : FrameAdmissible D) :
    integerFrame (frameInverse D) = D := by
  have hn : (fun t => 4 * frameInverse D t) = frameNumerator D := by
    funext t
    have ht := h t
    dsimp [frameInverse]
    omega
  funext t
  have ht := integerFrame_frameNumerator D t
  rw [← hn, integerFrame_four_mul] at ht
  omega

theorem integerFrame_injective : Function.Injective integerFrame := by
  intro c d h
  have hi := congrArg frameInverse h
  simpa only [frameInverse_integerFrame] using hi

theorem frameAdmissible_iff_exists (D : VecZ) :
    FrameAdmissible D ↔ ∃ c : VecZ, integerFrame c = D := by
  constructor
  · intro h
    exact ⟨frameInverse D, integerFrame_frameInverse h⟩
  · rintro ⟨c, rfl⟩
    exact frameAdmissible_integerFrame c

/-- Every doubled integer vector of even total sum lies in the actual frame
image. The parity premise is kept explicit for the shell injection. -/
theorem frameAdmissible_double (v : VecZ) (h : (2 : ℤ) ∣ ∑ i : Fin 8, v i) :
    FrameAdmissible (fun i => 2 * v i) := by
  intro t
  simp only [Fin.sum_univ_eight] at h
  fin_cases t <;>
    simp only [frameNumerator, Fin.sum_univ_eight, frameAxisCoeff,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> omega

end DesertOctavian.V171
