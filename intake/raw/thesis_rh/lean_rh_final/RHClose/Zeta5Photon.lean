import RHClose.HeckeLOperator
import RHClose.Zeta5Input
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The ζ(5) input applied to the actual photon L-series

The value identity and irrationality equivalence are unconditional.
The irrationality corollary uses the one temporary external theorem in
`Zeta5Input`. This is a special-value theorem, not a zero-location claim.
-/

namespace RHClose.Zeta5Photon

open Matrix RHClose.HeckeLOperator RHClose.Zeta5Input

/-- The removed bad-prime factors, expressed rationally at s=5. -/
def eulerFive (N : ℕ) : ℚ := (1 - 1 / (N : ℚ)^5) * (1 - 1 / (N : ℚ)^4)

theorem eulerFive_pos {N : ℕ} (hN : Nat.Prime N) : 0 < eulerFive N := by
  have hn : (1 : ℚ) < N := by exact_mod_cast hN.one_lt
  have h5 : (1 : ℚ) < (N : ℚ)^5 := one_lt_pow₀ hn (by norm_num)
  have h4 : (1 : ℚ) < (N : ℚ)^4 := one_lt_pow₀ hn (by norm_num)
  apply mul_pos
  · have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℚ) < 1) h5
    simpa using sub_pos.mpr this
  · have := one_div_lt_one_div_of_lt (by norm_num : (0 : ℚ) < 1) h4
    simpa using sub_pos.mpr this

/-- The scalar photon eigenvalue is a genuine restricted divisor L-series. -/
noncomputable def photonFive (N : ℕ) : ℂ := LSeries (sigmaRestricted N) 5

theorem photonFive_eq {N : ℕ} (hN : Nat.Prime N) :
    photonFive N = (eulerFive N : ℂ) * (realZetaFive : ℂ) *
      (Real.pi : ℂ)^4 / 90 := by
  rw [photonFive, sigmaRestricted_eq_zeta N hN 5 (by norm_num)]
  rw [show (1 - (5 : ℂ)) = -(4 : ℂ) by norm_num,
    Complex.cpow_neg, Complex.cpow_neg,
    show (5 : ℂ) = (5 : ℕ) by norm_num, Complex.cpow_natCast,
    show (4 : ℂ) = (4 : ℕ) by norm_num, Complex.cpow_natCast]
  norm_num only at *
  rw [riemannZeta_five_eq, riemannZeta_four]
  simp only [eulerFive]
  push_cast
  ring

noncomputable def normalizedPhotonFive (N : ℕ) : ℝ :=
  (photonFive N).re / Real.pi^4

theorem normalizedPhotonFive_eq {N : ℕ} (hN : Nat.Prime N) :
    normalizedPhotonFive N = ((eulerFive N / 90 : ℚ) : ℝ) * realZetaFive := by
  rw [normalizedPhotonFive, photonFive_eq hN]
  have hc : ((eulerFive N : ℂ) * (realZetaFive : ℂ) * (Real.pi : ℂ)^4 / 90) =
      (((eulerFive N : ℝ) * realZetaFive * Real.pi^4 / 90 : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hc, Complex.ofReal_re]
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast
  field_simp

theorem normalizedPhotonFive_irrational_iff {N : ℕ} (hN : Nat.Prime N) :
    Irrational (normalizedPhotonFive N) ↔ Irrational realZetaFive := by
  rw [normalizedPhotonFive_eq hN]
  constructor
  · exact Irrational.of_ratCast_mul _
  · intro h
    exact h.ratCast_mul (div_ne_zero (ne_of_gt (eulerFive_pos hN)) (by norm_num))

/-- Uses precisely the temporary external irrationality input. -/
theorem normalizedPhotonFive_irrational {N : ℕ} (hN : Nat.Prime N) :
    Irrational (normalizedPhotonFive N) :=
  (normalizedPhotonFive_irrational_iff hN).mpr irrational_realZetaFive

/-- Connect the scalar result to the existing operator, for any supplied tower. -/
theorem heckeL_five_photon {H N : ℕ} (S : HeckeTower H N) (hN : Nat.Prime N) :
    heckeL S 5 *ᵥ (fun _ => (1 : ℂ)) =
      ((eulerFive N : ℂ) * (realZetaFive : ℂ) * (Real.pi : ℂ)^4 / 90) •
        (fun _ => (1 : ℂ)) := by
  rw [heckeL_photon S 5 (by norm_num)]
  rw [show LSeries (sigmaRestricted N) 5 = photonFive N from rfl, photonFive_eq hN]

end RHClose.Zeta5Photon

#print axioms RHClose.Zeta5Photon.photonFive_eq
#print axioms RHClose.Zeta5Photon.normalizedPhotonFive_eq
#print axioms RHClose.Zeta5Photon.normalizedPhotonFive_irrational_iff
#print axioms RHClose.Zeta5Photon.normalizedPhotonFive_irrational
#print axioms RHClose.Zeta5Photon.heckeL_five_photon
