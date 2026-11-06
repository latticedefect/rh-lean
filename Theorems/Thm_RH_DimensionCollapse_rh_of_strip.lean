-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.rh_of_strip
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DimensionCollapse_rh_of_strip
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.DimensionCollapse

section

/-- If every zeta zero with real part strictly between 0 and 1 has real part 1/2, then Mathlib's RiemannHypothesis holds. Proof path: new RH-concluding door (hyp: strip statement); factors through RH.riemann_hypothesis_of_zeta_ne_zero — RH from the strip statement (zeros with 0<re<1 have re=1/2) -/
@[blueprint "thm:rh-dimensioncollapse-rh-of-strip"]
theorem rh_of_strip (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_DimensionCollapse_rh_of_strip.solution

end

end RH.DimensionCollapse
