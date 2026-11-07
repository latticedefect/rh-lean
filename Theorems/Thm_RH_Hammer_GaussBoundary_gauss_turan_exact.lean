-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean@a3f53b2a (whole file; commit a3f53b2a, the Gaussian gives equality in the d=2 Turan and d=3 inequalities) :: RH.Plans.Hammer.GaussBoundary.gauss_turan_exact
-- (intake copy intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean; laid out at the pin as module Plans.Nov05.GaussBoundary = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GaussBoundary_gauss_turan_exact
import Definitions.Def_RH_Jensen_GaussBoundary
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.GaussBoundary

section
open Real MeasureTheory

/-- The Gaussian moments satisfy the Turan inequality $(2n+1)b_nb_{n+2}\le(2n+3)b_{n+1}^2$ with equality. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic rungs d=2,3 (boundary example; not an input) — Gaussian gives equality in the d=2 Turán inequality (2n+1)b_n b_{n+2}=(2n+3)b_{n+1}² -/
@[blueprint "thm:rh-hammer-gaussboundary-gauss-turan-exact"]
theorem gauss_turan_exact (n : ℕ) :
    (2 * (n : ℝ) + 1) * bG n * bG (n + 2) = (2 * n + 3) * bG (n + 1) ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_GaussBoundary_gauss_turan_exact.solution

end

end RH.Hammer.GaussBoundary
