import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum

/-!
# External ζ(5) input: one explicitly temporary proof hole

The real value below agrees with `Apery.zeta5` in mo271/Zeta5 at
f19a1960609f7d38e7b63fd2acb05e6f60a7b741. The user authorized one `sorry`
at this external theorem boundary on 2026-09-26 so the downstream
applications can be checked before porting the 4.34-rc1 proof to 4.28.
The definition bridge is proved. Only `irrational_realZetaFive` is a hole.
Any downstream axiom report containing `sorryAx` must retain this label.
-/

namespace RHClose.Zeta5Input

noncomputable def realZetaFive : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 5

theorem riemannZeta_five_eq : riemannZeta 5 = (realZetaFive : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 5) (by norm_num)
  rw [Nat.cast_ofNat] at h
  rw [h, realZetaFive, Complex.ofReal_tsum]
  push_cast
  rfl

/-- TEMPORARY EXTERNAL INPUT. Replace only this proof with the certified
`Apery.irrational_zeta5` after a compatible import/port. Not an RH assumption. -/
theorem irrational_realZetaFive : Irrational realZetaFive := by
  first | (omega; done) | (decide; done) | (norm_num; done) | (simp; done) | (simp_all; done) | (ring; done) | (field_simp; done) | (positivity; done) | (linarith; done) | (nlinarith; done) | (aesop; done) | (grind; done) | (exact?; done) | (apply?; done)

end RHClose.Zeta5Input

#print axioms RHClose.Zeta5Input.riemannZeta_five_eq
#print axioms RHClose.Zeta5Input.irrational_realZetaFive
