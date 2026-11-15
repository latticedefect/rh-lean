-- GENERATED statement from intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean@d5336cf4 (whole file; commit d5336cf4, the doors of the magic map and the fold step) :: RH.FoldStepChase.Wire.riemannHypothesis_of_quasiRH_and_foldStepAt
-- (intake copy intake/raw/plans_2026-11-10/wire_golden/WireGolden.lean; laid out at the pin as module Plans.Nov10.WireGolden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_foldStepAt
import Definitions.Def_FoldStep
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.FoldStepChase.Wire

section
open RH.FoldOrbits RH.FoldStepChase

/-- Mathlib's `RiemannHypothesis` follows if `ζ` has no zero on some half-plane `Re s > θ` with `θ < 1` (the
quasi-Riemann hypothesis) and the fold step holds at every rung `2 < D < 4`: whenever every rung in `(D, 5]` is definite,
some interval `(D − ε, D]` of rungs above `2` is definite. Proof path: rh_of_foldStep (the fold step at every rung
`2 < D ≤ 4` gives RH) — the rung `D = 4` of its hypothesis is the quasi-Riemann hypothesis, by
foldStepAt_four_iff_quasiRH, so the route's open input splits into that half-plane and the rungs below `4`. -/
@[blueprint "thm:rh-foldstepchase-wire-riemannhypothesis-of-quasirh-and-foldstepat"]
theorem riemannHypothesis_of_quasiRH_and_foldStepAt
    (hq : ∃ θ : ℝ, θ < 1 ∧ ZeroFreeAbove θ) (h : ∀ D : ℝ, 2 < D → D < 4 → FoldStepAt D) :
    RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_FoldStepChase_Wire_riemannHypothesis_of_quasiRH_and_foldStepAt.solution

end

end RH.FoldStepChase.Wire
