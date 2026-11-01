-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/SigmaLocalization.lean@8cebe31 (whole file; namespace ClassicalRH.SigmaLocalization) :: ClassicalRH.SigmaLocalization.sigma_localization
-- (intake copy intake/raw/plans_2026-11-01/hasse/SigmaLocalization.lean; laid out at the pin as module Plans.Nov01.SigmaLocalization = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_SigmaLocalization_sigma_localization
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.SigmaLocalization

section
open ArithmeticFunction Complex

/-- The σ-localization theorem: L(σ₁, s) = ζ(s) · ζ(s-1) for Re(s) > 2. -/
@[blueprint "thm:thesis-sigmalocalization-sigma-localization"]
theorem sigma_localization {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s =
    riemannZeta s * riemannZeta (s - 1) := by p2m_exact_reverting @P2MW.S_RH_Thesis_SigmaLocalization_sigma_localization.solution

end

end RH.Thesis.SigmaLocalization
