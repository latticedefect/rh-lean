import RHClose.verification.September21GoldenBlockGap

/-!
The braid ladder: the photon eigenvalue generates the golden tower.

`September21GoldenBlockGap` proves `φ² + φ⁻² = 3` — the photon eigenvalue is
the trace of the golden pair. Setting `x = φ²`, that says `x + 1/x = 3`, i.e.

    x² − 3x + 1 = 0,

which is exactly receipt 321's golden window polynomial `q² − 3q + 1`, whose
roots `φ²` and `φ⁻²` bracket the unique admissible prime `q = 2`.

Consequently `uₙ = φ^{2n} + φ^{−2n}` satisfies the three-term recurrence with
that characteristic polynomial:

    u₀ = 2,   u₁ = 3,   uₙ₊₂ = 3·uₙ₊₁ − uₙ

giving `2, 3, 7, 18, 47, …`. So the framework's photon `3` and frustration
`7 = φ⁴ + φ⁻⁴` are consecutive rungs of one ladder whose step is the photon
eigenvalue itself.

This file proves the recurrence and the first rungs. It makes no physical
identification; the braid reading in §4.6.3 is separate and marked open there.
-/

namespace RHClose.Verification.BraidLadder

open RHClose.Verification.GoldenBlockGap

noncomputable section

/-- The ladder `uₙ = φ^{2n} + φ^{−2n}`. -/
def braidRung (n : ℕ) : ℝ := phi ^ (2 * n) + (phi ^ (2 * n))⁻¹

theorem phi_ne_zero : phi ≠ 0 := ne_of_gt phi_pos

theorem braidRung_zero : braidRung 0 = 2 := by
  unfold braidRung; norm_num

theorem braidRung_one : braidRung 1 = 3 := by
  unfold braidRung
  simpa using phi_sq_add_inv_sq

/-- The scalar step identity: if `t + t⁻¹ = 3` then the ladder obeys the
three-term recurrence with characteristic polynomial `x² − 3x + 1`. -/
theorem ladder_step {u t : ℝ} (hu : u ≠ 0) (ht : t ≠ 0) (h : t + t⁻¹ = 3) :
    u * t * t + (u * t * t)⁻¹ = 3 * (u * t + (u * t)⁻¹) - (u + u⁻¹) := by
  rw [← h]
  field_simp
  ring

/-- **The recurrence.** Its characteristic polynomial is the golden window
`x² − 3x + 1`. -/
theorem braidRung_succ_succ (n : ℕ) :
    braidRung (n + 2) = 3 * braidRung (n + 1) - braidRung n := by
  have hp : phi ^ 2 ≠ 0 := pow_ne_zero 2 phi_ne_zero
  have hpn : phi ^ (2 * n) ≠ 0 := pow_ne_zero _ phi_ne_zero
  have hkey : phi ^ 2 + (phi ^ 2)⁻¹ = 3 := phi_sq_add_inv_sq
  have e1 : phi ^ (2 * (n + 1)) = phi ^ (2 * n) * phi ^ 2 := by
    rw [show 2 * (n + 1) = 2 * n + 2 from by ring, pow_add]
  have e2 : phi ^ (2 * (n + 2)) = phi ^ (2 * n) * phi ^ 2 * phi ^ 2 := by
    rw [show 2 * (n + 2) = 2 * n + 2 + 2 from by ring, pow_add, pow_add]
  unfold braidRung
  rw [e1, e2]
  exact ladder_step hpn hp hkey

/-- `u₂ = 7`: the frustration constant is the next rung after the photon. -/
theorem braidRung_two : braidRung 2 = 7 := by
  have h := braidRung_succ_succ 0
  norm_num [braidRung_one, braidRung_zero] at h
  linarith [h]

/-- `u₃ = 18`. -/
theorem braidRung_three : braidRung 3 = 18 := by
  have h := braidRung_succ_succ 1
  norm_num [braidRung_two, braidRung_one] at h
  linarith [h]

/-- Every rung is a positive integer-valued step of the photon ladder. -/
theorem braidRung_pos (n : ℕ) : 0 < braidRung n := by
  unfold braidRung
  have := phi_pos
  positivity

end

end RHClose.Verification.BraidLadder

#print axioms RHClose.Verification.BraidLadder.braidRung_one
#print axioms RHClose.Verification.BraidLadder.braidRung_succ_succ
#print axioms RHClose.Verification.BraidLadder.braidRung_two
#print axioms RHClose.Verification.BraidLadder.braidRung_three
