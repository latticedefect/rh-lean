-- GENERATED statement from intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean@d5336cf4 (whole file; commit d5336cf4, the doors of the magic map and the fold step) :: RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_abscissa
-- (intake copy intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean; laid out at the pin as module Plans.Nov10.WireGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_abscissa
import Definitions.Def_FoldStep
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldStepChase.Wire

section
open RH.FoldOrbits RH.FoldStepChase

/-- Mathlib's `RiemannHypothesis` follows if `ζ` has no zero on some half-plane `Re s > θ` with `θ < 1` and, for every
`½ < c < 1`, a zero-free half-plane `Re s > c` is contained in a zero-free half-plane `Re s > θ` with `θ < c`. Proof path:
rh_iff_abscissa (RH is the statement that the zero-free abscissa of `ζ` never stops above `½`) — the abscissa `c = 1` is the
quasi-Riemann hypothesis and the abscissas `½ < c < 1` are the remaining steps of the fold route. -/
@[blueprint "thm:rh-foldstepchase-wire-riemannhypothesis-of-quasirh-and-abscissa"]
theorem riemannHypothesis_of_quasiRH_and_abscissa
    (hq : ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ)
    (h : ∀ c : ℝ, 1 / 2 < c → c < 1 → ZeroFreeAbove c → ∃ θ : ℝ, θ < c ∧ ZeroFreeAbove θ) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_abscissa.solution

end

end RH.FoldStepChase.Wire
