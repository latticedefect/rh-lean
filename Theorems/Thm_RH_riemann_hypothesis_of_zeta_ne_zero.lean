import Architect
import Mathlib.NumberTheory.LSeries.RiemannZeta
import P2M.Util
import Solutions.S_RH_riemann_hypothesis_of_zeta_ne_zero

/-- The first reduction of the root: if `riemannZeta` has no zero with real part strictly greater than `1/2`,
then Mathlib's `RiemannHypothesis` holds. Source: `new-physics/brandt_bridge/BrandtBridge/Hurwitz.lean`
(`BrandtBridge.Bridge.Hurwitz.riemannHypothesis_of_zeta_ne_zero`, Mathlib-only, from the functional equation). -/
@[blueprint "thm:rh-of-zeta-ne-zero"]
theorem RH.riemann_hypothesis_of_zeta_ne_zero
    (hzf : ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0) : RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_riemann_hypothesis_of_zeta_ne_zero.solution
