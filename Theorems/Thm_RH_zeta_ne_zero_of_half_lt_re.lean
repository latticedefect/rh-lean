import Architect
import P2M.Util
import Solutions.S_RH_zeta_ne_zero_of_half_lt_re
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-- The open leaf below the root: `riemannZeta` has no zero with real part strictly greater than `1/2`.
Tier Conjecture: together with the functional equation this is equivalent to `RiemannHypothesis`. -/
@[blueprint "thm:zeta-ne-zero-half"]
theorem RH.zeta_ne_zero_of_half_lt_re (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_zeta_ne_zero_of_half_lt_re.solution
