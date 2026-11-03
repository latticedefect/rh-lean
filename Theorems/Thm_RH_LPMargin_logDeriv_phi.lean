-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.logDeriv_phi
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_logDeriv_phi
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Basic

namespace RH.LPMargin

section
open Complex
open ArithmeticFunction Real

/-- **The explicit formula for `φ′/φ` (convergent region).**  For `Re s > 1`,
`φ′/φ (s) = ψ(s − ½) − ψ(s) − 2 (Σ Λ(n) n^{1−2s} − Σ Λ(n) n^{−2s})`.
The archimedean part is `ψ(s−½) − ψ(s)` (from `Γℝ(2s−1)/Γℝ(2s) = √π Γ(s−½)/Γ(s)`); the prime part is
`−2 Σ Λ(n)(n − 1) n^{−2s}`; the `log π` terms cancel. -/
@[blueprint "thm:rh-lpmargin-logderiv-phi"]
theorem logDeriv_phi {s : ℂ} (hs : 1 < s.re) :
    logDeriv phi s = Complex.digamma (s - 1 / 2) - Complex.digamma s
      - 2 * (LSeries (fun n => (Λ n : ℂ)) (2 * s - 1) - LSeries (fun n => (Λ n : ℂ)) (2 * s)) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_logDeriv_phi.solution

end

end RH.LPMargin
