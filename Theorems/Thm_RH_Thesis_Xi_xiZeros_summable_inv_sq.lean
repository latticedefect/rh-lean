-- GENERATED statement from intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/Hadamard.lean @ new-physics d2df593fa; namespaces renamed) :: RiemannHypothesis.Xi.xiZeros_summable_inv_sq
-- (intake copy intake/raw/plans_2026-11-01/thesis_xi/Hadamard.lean; laid out at the pin as module Plans.Nov01.Hadamard = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit24 (Stage 2 spans; namespaces `RiemannHypothesis` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Xi_xiZeros_summable_inv_sq
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Thesis.Xi

section
open Complex

/-- **Step 3a — square-summability of ξ's zeros.** Fill: every partial sum is
uniformly bounded (`summable_of_sum_le`): bucket the zeros by
`σ(u) = Nat.log 2 ⌊‖u‖⌋₊`, so `1/‖u‖² ≤ B·(1/4)^σ` (`B = 1 + 1/r₀²` from the
zero-free ball) while the bucket-`n` count is `≤ C·2^(n+1)·(n+1)·log 2` by the
count bridge at `R = 2^(n+1)`; the resulting series `Σ (n+1)·(1/2)^n` converges. -/
@[blueprint "thm:thesis-xi-xizeros-summable-inv-sq"]
theorem xiZeros_summable_inv_sq :
    Summable (fun u : XiZeros => 1 / ‖u.val‖ ^ 2) := by p2m_exact_reverting @P2MW.S_RH_Thesis_Xi_xiZeros_summable_inv_sq.solution

end

end RH.Thesis.Xi
