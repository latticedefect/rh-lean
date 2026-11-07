-- GENERATED statement from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.eventually_lt_geom
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorDeBruijn_Li_eventually_lt_geom
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Topology.Defs.Filter

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- Eventually in $n$, $B(n+1)^Kq^n<r^n/2$ when $1\le q<r$. Proof path: NEW-door Li: riemannHypothesis_of_li_subexp_lower [hyp: ∀ b>1, ∃ C, ∀ n, -C·b^n ≤ liCoeff n] → RiemannHypothesis; not in ROUTES — B(n+1)^K q^n < r^n/2 eventually -/
@[blueprint "thm:rh-doordebruijn-li-eventually-lt-geom"]
theorem eventually_lt_geom {q r : ℝ} (hq : 1 ≤ q) (hqr : q < r) (K : ℕ) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B * (((n : ℝ) + 1) ^ K * q ^ n) < r ^ n / 2 := by p2m_exact_reverting @P2MW.S_RH_DoorDeBruijn_Li_eventually_lt_geom.solution

end

end RH.DoorDeBruijn.Li
