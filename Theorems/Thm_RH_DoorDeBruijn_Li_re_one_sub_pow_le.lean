-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.re_one_sub_pow_le
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_re_one_sub_pow_le
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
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

/-- For $|\mathrm{Re}\rho|\le1$ and $|w_\rho|\le W$, $|\mathrm{Re}(1-w_\rho^n)|\le(n+n^2W^n)/|\rho|^2$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — |Re(1-w^n)| ≤ (n+n²W^n)/‖ρ‖² (termwise bound) -/
@[blueprint "thm:rh-doordebruijn-li-re-one-sub-pow-le"]
theorem re_one_sub_pow_le {ρ : ℂ} (hρ : ρ ≠ 0) (hre : |ρ.re| ≤ 1) {W : ℝ} (hW1 : 1 ≤ W)
    (hw : ‖wOf ρ‖ ≤ W) (n : ℕ) :
    |(1 - wOf ρ ^ n).re| ≤ ((n : ℝ) + (n : ℝ) ^ 2 * W ^ n) / ‖ρ‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_re_one_sub_pow_le.solution

end

end RH.DoorDeBruijn.Li
