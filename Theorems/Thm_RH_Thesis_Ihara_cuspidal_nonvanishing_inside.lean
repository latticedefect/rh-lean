-- GENERATED statement from intake/raw/plans_2026-11-01/hasse/IharaZeros.lean@8cebe31 (whole file; namespace ClassicalRH.Ihara) :: ClassicalRH.Ihara.cuspidal_nonvanishing_inside
-- (intake copy intake/raw/plans_2026-11-01/hasse/IharaZeros.lean; laid out at the pin as module Plans.Nov01.IharaZeros = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ihara_cuspidal_nonvanishing_inside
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

/-- **Step 4 (per-level nonvanishing).** The cuspidal Ihara factor
    `q·u² − λu + 1` is nonvanishing strictly inside the critical circle.
    Under the Ramanujan/discriminant condition `λ² − 4q ≤ 0` every root lies
    exactly on `‖u‖ = 1/√q` (`cuspidal_on_critical_circle`), so the factor
    cannot vanish for `‖u‖ < 1/√q`. Under the Ihara substitution `u = q^{-s}`
    this is the nonvanishing of the per-level Ihara determinant for
    `Re(s) > 1/2`. This is the proved antecedent consumed by the Euler-limit
    transfer (`ClassicalRH.Axioms.euler_limit_transfer`). -/
@[blueprint "thm:thesis-ihara-cuspidal-nonvanishing-inside"]
theorem cuspidal_nonvanishing_inside (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) (u : ℂ) (hu : ‖u‖ < 1 / Real.sqrt q) :
    q * u ^ 2 - lam * u + 1 ≠ 0 := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ihara_cuspidal_nonvanishing_inside.solution

end

end RH.Thesis.Ihara
