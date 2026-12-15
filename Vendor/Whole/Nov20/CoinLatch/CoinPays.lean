-- MOVED from intake/raw/plans_2026-11-20/coin_latch/CoinPays.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov19.BrandtLatch
import Theorems.Thm_RH_riemann_hypothesis

/-!
# CoinPays — the coin pays every flip it owes, from the root

`RH.riemann_hypothesis` is the root of the proof path. Applied to the coin door's equivalence it gives the coin's statement
at every height, and applied to the one-prime door's equivalence it gives the window bound at every prime, the limit of the
latch. Both carry the root's axioms, so they are closed exactly when the root is.
-/

set_option autoImplicit false

namespace RH.CoinPays

open RH.CoinDoor RH.BoundGivesHeat

/-- At every height the strip's zeros are no more than the coin's zeros. On the proof path it is the coin door's statement
read off the root. -/
theorem coin_pays : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 RH.riemann_hypothesis

/-- The window bound at every prime `q`. On the proof path it is the latch's limit statement read off the root. -/
theorem ramanujanAt {q : ℕ} (hq : q.Prime) : RamanujanAt q :=
  ramanujanAt_of_rh RH.riemann_hypothesis hq

end RH.CoinPays
