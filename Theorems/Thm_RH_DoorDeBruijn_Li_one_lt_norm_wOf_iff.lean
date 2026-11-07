-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.one_lt_norm_wOf_iff
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_one_lt_norm_wOf_iff
import Definitions.Def_RH_Jensen_DoorDeBruijn
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- For `rho != 0`, `1 < ‖wOf rho‖` holds iff `rho.re < 1/2`. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — |w|>1 ⇔ Re ρ<½ (off-line zero detector) -/
@[blueprint "thm:rh-doordebruijn-li-one-lt-norm-wof-iff"]
theorem one_lt_norm_wOf_iff {ρ : ℂ} (hρ : ρ ≠ 0) : 1 < ‖wOf ρ‖ ↔ ρ.re < 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_one_lt_norm_wOf_iff.solution

end

end RH.DoorDeBruijn.Li
