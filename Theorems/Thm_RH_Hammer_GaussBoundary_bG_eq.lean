-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean@a3f53b2a (whole file; commit a3f53b2a, the Gaussian gives equality in the d=2 Turan and d=3 inequalities) :: RH.Plans.Hammer.GaussBoundary.bG_eq
-- (intake copy intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean; laid out at the pin as module Plans.Nov05.GaussBoundary = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_GaussBoundary_bG_eq
import Definitions.Def_RH_Jensen_GaussBoundary
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.GaussBoundary

section
open Real MeasureTheory

/-- `bG m`, the integral over `u > 0` of `u^(2m) exp(-u^2)`, equals `Gamma(m + 1/2) / 2`. Proof path: NEW-door Jensen: rh_of_jensen_hyperbolic rungs d=2,3 (boundary example; not an input) — bG m = Γ(m+½)/2 -/
@[blueprint "thm:rh-hammer-gaussboundary-bg-eq"]
theorem bG_eq (m : ℕ) : bG m = Gamma ((m : ℝ) + 1 / 2) / 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_GaussBoundary_bG_eq.solution

end

end RH.Hammer.GaussBoundary
