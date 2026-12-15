-- MOVED from intake/raw/plans_2026-12-12/poincare_em/scratch/PoincareEMTest.lean@3844aae6e (whole file, raw; scratch-only result).
import Mathlib

/-!
Quick test of the RH section of "The Intrinsic Geometry of Electromagnetism is the Poincaré Homology
Sphere" (pp. 13, 21, 22): its two equivalences, its finite-stage zero statement, and the step that
carries the finite stage to `Ξ`, checked against that step's own object `Z(w, z) = ζ(w+z) ζ(w−z)`.
-/

namespace RH.PoincareEM

open Complex Finset

/-- `log lcm(1,…,N) = ψ(N)`: the paper's arithmetic branch (p.22), which reduces its lcm criterion to
von Koch's `ψ(N) − N = O(√N log² N) ⟺ RH`. -/
theorem log_lcm_eq_psi (N : ℕ) : Real.log (Nat.lcmUpto N) = Chebyshev.psi N :=
  (Chebyshev.psi_eq_log_lcmUpto N).symm

/-- `‖2^z‖ = 1 ↔ Re z = 0`: the paper's analytic branch (p.22), so `2^{Z(Ξ)} ⊆ 𝕋` is `Z(Ξ) ⊆ iℝ`, which is
RH restated. -/
theorem two_cpow_norm_eq_one_iff (z : ℂ) : ‖(2 : ℂ) ^ z‖ = 1 ↔ z.re = 0 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have : ‖(2 : ℂ) ^ z‖ = (2 : ℝ) ^ z.re := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos h2 z
  rw [this]
  constructor
  · intro h
    have := congrArg Real.log h
    rw [Real.log_rpow h2, Real.log_one] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (Real.log_pos (by norm_num)).ne'
  · intro h; rw [h, Real.rpow_zero]

/-- A vanishing geometric sum `1 + w + ⋯ + w^A` forces `‖w‖ = 1`. -/
theorem norm_eq_one_of_geom_sum_eq_zero (w : ℂ) (A : ℕ)
    (h : ∑ a ∈ range (A + 1), w ^ a = 0) : ‖w‖ = 1 := by
  have hw : w ≠ 1 := by
    rintro rfl
    simp at h
    exact absurd h (by exact_mod_cast Nat.succ_ne_zero A)
  rw [geom_sum_eq hw, div_eq_zero_iff] at h
  rcases h with h | h
  · have h1 : w ^ (A + 1) = 1 := sub_eq_zero.mp h
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) (Nat.succ_ne_zero A)).mp this
  · exact absurd (sub_eq_zero.mp h) hw

/-- The paper's centred prime-power factor `Φ_{p^A}(z) = Σ_{a=0}^{A} p^{(a − A/2) z}` (p.13, p.21). -/
noncomputable def phi (p A : ℕ) (z : ℂ) : ℂ :=
  ∑ a ∈ range (A + 1), (p : ℂ) ^ (((a : ℂ) - (A : ℂ) / 2) * z)

theorem phi_eq (p A : ℕ) (hp : p ≠ 0) (z : ℂ) :
    phi p A z = (p : ℂ) ^ (-((A : ℂ) / 2) * z) * ∑ a ∈ range (A + 1), ((p : ℂ) ^ z) ^ a := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  unfold phi
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← cpow_nat_mul, ← cpow_add _ _ hp']
  ring_nf

/-- Every zero of `Φ_{p^A}` lies on `iℝ` (p.13): with `z = s − ½` this is the record's fold at `½`, the
finite-stage zeros on `Re s = ½`. -/
theorem phi_zero_re (p A : ℕ) (hp : 2 ≤ p) (z : ℂ) (h : phi p A z = 0) : z.re = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  rw [phi_eq p A hp0 z] at h
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h (cpow_ne_zero_iff.mpr (Or.inl hp'))
  · have hn := norm_eq_one_of_geom_sum_eq_zero _ A h
    have hpos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have : ‖(p : ℂ) ^ z‖ = (p : ℝ) ^ z.re := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos z
    rw [this] at hn
    have := congrArg Real.log hn
    rw [Real.log_rpow hpos, Real.log_one] at this
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (Real.log_pos (by exact_mod_cast (show 1 < p by omega))).ne'

/-- The p.13 step "zeros of every coefficient on `iℝ` ⟹ zeros of the summed function on `iℝ`" is false for
the paper's own `Z(w, z) = Σ Φ_n(2z) n^{−w} = ζ(w+z) ζ(w−z)` (p.21): at `w = 2` it vanishes at `z = −4`. -/
theorem transfer_fails :
    riemannZeta (2 + (-4)) * riemannZeta (2 - (-4)) = 0 ∧ (-4 : ℂ).re ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  have h := riemannZeta_neg_two_mul_nat_add_one 0
  have e : (2 : ℂ) + (-4) = -2 * ((0 : ℕ) + 1) := by push_cast; ring
  rw [e, h, zero_mul]

end RH.PoincareEM

#print axioms RH.PoincareEM.log_lcm_eq_psi
#print axioms RH.PoincareEM.two_cpow_norm_eq_one_iff
#print axioms RH.PoincareEM.phi_zero_re
#print axioms RH.PoincareEM.transfer_fails
