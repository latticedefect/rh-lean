-- GENERATED statement from intake/raw/plans_2026-10-31/doubling/Doubling.lean@1fa2b209 (whole file; commit 1fa2b209, E8 theta and level-one modular forms (the three statements sealed in CascadeBridge stay as helpers)) :: Doubling.sigma7_convolution
-- (intake copy intake/raw/plans_2026-10-31/doubling/Doubling.lean; laid out at the pin as module Plans.Oct31.Doubling = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Doubling_sigma7_convolution
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Doubling

section
open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries

/-- For `n ≥ 1`, `σ₇(n) = σ₃(n) + 120 ∑_{0<m<n} σ₃(m) σ₃(n-m)`. -/
@[blueprint "thm:rh-doubling-sigma7-convolution"]
theorem sigma7_convolution (n : ℕ) (hn : 1 ≤ n) :
    ArithmeticFunction.sigma 7 n = ArithmeticFunction.sigma 3 n +
      120 * ∑ m ∈ Finset.Ioo 0 n, ArithmeticFunction.sigma 3 m * ArithmeticFunction.sigma 3 (n - m) := by p2m_exact_reverting @P2MW.S_RH_Doubling_sigma7_convolution.solution

end

end RH.Doubling
