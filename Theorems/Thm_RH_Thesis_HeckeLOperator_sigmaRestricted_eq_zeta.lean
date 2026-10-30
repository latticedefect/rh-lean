-- GENERATED statement from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.sigmaRestricted_eq_zeta
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean; laid out at the pin as module RHClose.HeckeLOperator = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction
variable {H N : ℕ}

/-- **The restricted `σ₁` series is ζ's**: `Σ_{(n,N)=1} σ₁(n) n^{−s} = (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1)`
on `Re s > 2`, for `N` prime — `SigmaLocalization.sigma_localization` with the Euler factor at `N` removed. -/
@[blueprint "thm:thesis-heckeloperator-sigmarestricted-eq-zeta"]
theorem sigmaRestricted_eq_zeta (N : ℕ) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    LSeries (sigmaRestricted N) s =
      (1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1)) := by p2m_exact_reverting @P2MW.S_RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta.solution

end RH.Thesis.HeckeLOperator
