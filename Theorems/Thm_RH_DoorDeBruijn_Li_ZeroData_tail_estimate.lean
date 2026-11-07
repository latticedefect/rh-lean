-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.ZeroData.tail_estimate
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_ZeroData_tail_estimate
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.DoorDeBruijn.Li.ZeroData

section
open Complex Finset Filter Topology
variable {ι : Type*} (D : ZeroData ι)

/-- The Li terms are summable and the part off a finite set S is bounded by $(n+n^2q^n)\sum m_i/|\rho_i|^2$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — summability + tail bound for Li sum off S -/
@[blueprint "thm:rh-doordebruijn-li-zerodata-tail-estimate"]
theorem tail_estimate (S : Finset ι) {q : ℝ} (hq : 1 ≤ q) (hS : ∀ i ∉ S, ‖wOf (D.ρ i)‖ ≤ q) (n : ℕ) :
    Summable (fun i => (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re) ∧
    |∑' i : {x // x ∉ S}, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re|
      ≤ ((n : ℝ) + (n : ℝ) ^ 2 * q ^ n) * ∑' i, (D.m i : ℝ) / ‖D.ρ i‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_ZeroData_tail_estimate.solution

end

end RH.DoorDeBruijn.Li.ZeroData
