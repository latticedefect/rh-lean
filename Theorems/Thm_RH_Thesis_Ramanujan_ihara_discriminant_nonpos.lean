-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/RamanujanBound.lean@8cebe31 (whole file; namespace ClassicalRH.Ramanujan) :: ClassicalRH.Ramanujan.ihara_discriminant_nonpos
-- (intake copy intake/raw/plans_2026-11-01/hasse/RamanujanBound.lean; laid out at the pin as module Plans.Nov01.RamanujanBound = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ramanujan_ihara_discriminant_nonpos
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Thesis.Ramanujan

section
open Real

@[blueprint "thm:thesis-ramanujan-ihara-discriminant-nonpos"]
theorem ihara_discriminant_nonpos (lam : ℝ)
    (h : |lam| ≤ 2 * sqrt 2) :
    lam ^ 2 - 4 * 2 ≤ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ramanujan_ihara_discriminant_nonpos.solution

end

end RH.Thesis.Ramanujan
