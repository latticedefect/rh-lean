-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.normSq_wOf
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_normSq_wOf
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

/-- For `rho != 0`, `‖wOf rho‖^2 = 1 - (2 * rho.re - 1) / ‖rho‖^2`, where `wOf rho = 1 - rho⁻¹`. Proof path: riemannHypothesis_of_li_subexp_lower (a subexponential lower bound on the Li coefficients implies RH) — the identity ‖w‖² = 1-(2Re ρ-1)/‖ρ‖² for the Li variable w of a zero ρ. -/
@[blueprint "thm:rh-doordebruijn-li-normsq-wof"]
theorem normSq_wOf {ρ : ℂ} (hρ : ρ ≠ 0) :
    ‖wOf ρ‖ ^ 2 = 1 - (2 * ρ.re - 1) / ‖ρ‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_normSq_wOf.solution

end

end RH.DoorDeBruijn.Li
