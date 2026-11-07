-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean@a3f53b2a (whole file; commit a3f53b2a, the Gaussian gives equality in the d=2 Turan and d=3 inequalities) :: RH.Plans.Hammer.GaussBoundary.gauss_rung_three_exact
-- (intake copy intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean; laid out at the pin as module Plans.Nov05.GaussBoundary = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GaussBoundary_gauss_rung_three_exact
import Definitions.Def_RH_Jensen_GaussBoundary
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.GaussBoundary

section
open Real MeasureTheory

/-- For the Gaussian moments, both degree-3 (shift 0) Jensen-type expressions vanish exactly. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic rungs d=2,3 (boundary example; not an input) — Gaussian gives equality (both sides 0) in the d=3 shift-0 HOT inequality -/
@[blueprint "thm:rh-hammer-gaussboundary-gauss-rung-three-exact"]
theorem gauss_rung_three_exact :
    3 * (5 * bG 1 * bG 2 - bG 0 * bG 3) ^ 2 = 0 ∧
    20 * (3 * bG 1 ^ 2 - bG 0 * bG 2) * (5 * bG 2 ^ 2 - 3 * bG 1 * bG 3) = 0 := by p2m_exact_reverting @P2MW.S_RH_Hammer_GaussBoundary_gauss_rung_three_exact.solution

end

end RH.Hammer.GaussBoundary
