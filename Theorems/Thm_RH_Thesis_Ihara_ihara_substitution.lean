-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/IharaZeros.lean@8cebe31 (whole file; namespace ClassicalRH.Ihara) :: ClassicalRH.Ihara.ihara_substitution
-- (intake copy intake/raw/plans_2026-11-01/hasse/IharaZeros.lean; laid out at the pin as module Plans.Nov01.IharaZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ihara_ihara_substitution
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Ihara

section
open Real Complex

/-- The Ihara substitution: |u| = 1/√q ↔ Re(s) = 1/2 under u = q^{-s}.
    Specifically: |q^{-s}| = q^{-Re(s)} = q^{-1/2} iff Re(s) = 1/2. -/
@[blueprint "thm:thesis-ihara-ihara-substitution"]
theorem ihara_substitution (q : ℝ) (hq : 1 < q) (s : ℝ) :
    q ^ (-s) = q ^ (-(1/2 : ℝ)) ↔ s = 1/2 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ihara_ihara_substitution.solution

end

end RH.Thesis.Ihara
