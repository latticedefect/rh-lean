import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Ihara substitution: u = q^{−s} maps circle to line

The Ihara substitution u = q^{−s} converts the critical circle
|u| = 1/√q in the u-plane to the critical line Re(s) = 1/2 in the
s-plane:

  |q^{−s}| = q^{−Re(s)}

So |u| = 1/√q ⟺ q^{−Re(s)} = q^{−1/2} ⟺ Re(s) = 1/2.

This is the bridge between graph spectral theory (u-plane, Ihara zeta)
and analytic number theory (s-plane, Riemann zeta).

Axiom-free. Ported from lean_ym/YMClay/IharaSubstitution.lean.
-/

namespace ClassicalRH.IharaSubstitution

open Complex Real

/-- |q^{−s}| = q^{Re(−s)} for q > 0 and Re(s) ≠ 0. -/
theorem ihara_norm (q : ℕ) (hq : 0 < q) (s : ℂ) (hs : s.re ≠ 0) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-s).re :=
  Complex.norm_natCast_cpow_of_pos hq (-s)

/-- 1/√q = q^{−1/2}. -/
theorem inv_sqrt_eq_rpow_neg_half (q : ℝ) (hq : 0 < q) :
    1 / Real.sqrt q = q ^ (-(1:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (le_of_lt hq)]; norm_num

/-- On Re(s) = 1/2: |q^{−s}| = q^{−1/2} = 1/√q.
    The critical line maps to the critical circle. -/
theorem critical_line_gives_critical_circle (q : ℕ) (hq : 0 < q) (s : ℂ)
    (hs_re : s.re = 1/2) :
    ‖(q : ℂ) ^ (-s)‖ = (q : ℝ) ^ (-(1:ℝ)/2) := by
  have hne : s.re ≠ 0 := by rw [hs_re]; norm_num
  rw [ihara_norm q hq s hne, Complex.neg_re, hs_re]; norm_num

end ClassicalRH.IharaSubstitution
