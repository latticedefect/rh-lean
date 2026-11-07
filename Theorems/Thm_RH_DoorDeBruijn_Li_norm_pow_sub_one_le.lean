-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.norm_pow_sub_one_le
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_norm_pow_sub_one_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- For $|w|\le W$, $W\ge1$: $|w^k-1|\le k|w-1|W^k$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — ‖w^k-1‖ ≤ k‖w-1‖W^k -/
@[blueprint "thm:rh-doordebruijn-li-norm-pow-sub-one-le"]
theorem norm_pow_sub_one_le (w : ℂ) {W : ℝ} (hW1 : 1 ≤ W) (hw : ‖w‖ ≤ W) (k : ℕ) :
    ‖w ^ k - 1‖ ≤ k * ‖w - 1‖ * W ^ k := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_norm_pow_sub_one_le.solution

end

end RH.DoorDeBruijn.Li
