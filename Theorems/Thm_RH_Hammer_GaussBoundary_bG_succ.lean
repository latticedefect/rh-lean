-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean@a3f53b2a (whole file; commit a3f53b2a, the Gaussian gives equality in the d=2 Turan and d=3 inequalities) :: RH.Plans.Hammer.GaussBoundary.bG_succ
-- (intake copy intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean; laid out at the pin as module Plans.Nov05.GaussBoundary = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GaussBoundary_bG_succ
import Definitions.Def_RH_Jensen_GaussBoundary
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.GaussBoundary

section
open Real MeasureTheory

/-- `bG (m + 1) = (m + 1/2) * bG m` for the Gaussian moments `bG`. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic rungs d=2,3 (boundary example; not an input) — bG(m+1)=(m+½) bG m -/
@[blueprint "thm:rh-hammer-gaussboundary-bg-succ"]
theorem bG_succ (m : ℕ) : bG (m + 1) = ((m : ℝ) + 1 / 2) * bG m := by p2m_exact_reverting @P2MW.S_RH_Hammer_GaussBoundary_bG_succ.solution

end

end RH.Hammer.GaussBoundary
