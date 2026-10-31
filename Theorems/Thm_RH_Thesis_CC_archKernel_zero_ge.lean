-- GENERATED statement from intake/raw/plans_2026-10-31/band/Band.lean@bb583e9 (namespaces RH.Thesis.CC and RH.Thesis.CC.Band) :: RH.Thesis.CC.archKernel_zero_ge
-- (intake copy intake/raw/plans_2026-10-31/band/Band.lean; laid out at the pin as module Plans.Oct31.Band = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit16 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_CC_archKernel_zero_ge
import Definitions.Def_RH_Thesis_CC
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Thesis.CC

open RH.Thesis

/-- **Lower bound for `k(0)`**: `k(0) + log π + γ ≥ Σ_{n<N} t0 n − (3/4)/(N − 1/8)`. -/
@[blueprint "thm:thesis-cc-archkernel-zero-ge"]
theorem archKernel_zero_ge (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, t0 n - (3 / 4 : ℝ) / ((N : ℝ) - 1 / 8)
      ≤ archKernel 0 + Real.log Real.pi + Real.eulerMascheroniConstant := by p2m_exact_reverting @P2MW.S_RH_Thesis_CC_archKernel_zero_ge.solution

end RH.Thesis.CC
