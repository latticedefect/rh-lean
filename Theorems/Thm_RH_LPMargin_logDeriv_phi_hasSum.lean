-- GENERATED statement from intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean@4cba156e (whole file; commit 4cba156e, the Lax-Phillips margin: a negative result) :: RH.Plans.LPMargin.logDeriv_phi_hasSum
-- (intake copy intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean; laid out at the pin as module Plans.Nov02.LPMargin = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LPMargin_logDeriv_phi_hasSum
import Definitions.Def_RH_LPMargin
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LPMargin

section
open Complex
open ArithmeticFunction Real

/-- The same, as a convergent series: for `Re s > 1`,
`Σ_n Λ(n)(n − 1) n^{−2s}` has sum `(ψ(s−½) − ψ(s) − φ′/φ(s))/2`. -/
@[blueprint "thm:rh-lpmargin-logderiv-phi-hassum"]
theorem logDeriv_phi_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * ((n : ℂ) - 1) / (n : ℂ) ^ (2 * s))
      ((Complex.digamma (s - 1 / 2) - Complex.digamma s - logDeriv phi s) / 2) := by p2m_exact_reverting @P2MW.S_RH_LPMargin_logDeriv_phi_hasSum.solution

end

end RH.LPMargin
