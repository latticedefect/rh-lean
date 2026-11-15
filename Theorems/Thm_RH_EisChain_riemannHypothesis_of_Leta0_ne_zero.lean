-- GENERATED statement from intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-12/eisenstein chain: EisensteinChain) :: RH.EisChain.riemannHypothesis_of_Leta0_ne_zero
-- (intake copy intake/raw/plans_2026-11-12/eisenstein_chain/EisensteinChain.lean; laid out at the pin as module Plans.Nov12.EisensteinChain = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_EisChain_riemannHypothesis_of_Leta0_ne_zero
import Definitions.Def_RH_PhotonSector_Leta0
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.EisChain

section
open MeasureTheory
open scoped ArithmeticFunction

/-- Every zero of `ζ` is a zero of `L(η₀) = ζ · L(·, χ₋₃)` (the `RH.PhotonSector.Leta0`): a zero-free `L(η₀)` on
`Re s > ½` gives Mathlib's RH. Proof path: the `ℚ(√−3)` route lands on the `RH.riemann_hypothesis_of_zeta_ne_zero`. -/
@[blueprint "thm:rh-eischain-riemannhypothesis-of-leta0-ne-zero"]
theorem riemannHypothesis_of_Leta0_ne_zero (h : ∀ s : ℂ, 1 / 2 < s.re → RH.PhotonSector.Leta0 s ≠ 0) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_EisChain_riemannHypothesis_of_Leta0_ne_zero.solution

end

end RH.EisChain
