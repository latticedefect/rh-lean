-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/IharaZeros.lean@8cebe31 (whole file; namespace ClassicalRH.Ihara) :: ClassicalRH.Ihara.cuspidal_on_critical_circle
-- (intake copy intake/raw/plans_2026-11-01/hasse/IharaZeros.lean; laid out at the pin as module Plans.Nov01.IharaZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ihara_cuspidal_on_critical_circle
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Ihara

section
open Real Complex

/-- Critical circle: cuspidal Ihara zeros satisfy |u| = 1/√q.
    From Vieta (product = 1/q) + conjugate roots (disc ≤ 0). -/
@[blueprint "thm:thesis-ihara-cuspidal-on-critical-circle"]
theorem cuspidal_on_critical_circle (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u : ℂ, (q * u ^ 2 - lam * u + 1 = 0) →
    ‖u‖ = 1 / Real.sqrt q := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ihara_cuspidal_on_critical_circle.solution

end

end RH.Thesis.Ihara
