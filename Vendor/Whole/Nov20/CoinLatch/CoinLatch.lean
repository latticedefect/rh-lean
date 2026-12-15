-- MOVED from intake/raw/plans_2026-11-20/coin_latch/CoinLatch.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov19.CoinDoor
import Vendor.Whole.Nov19.BrandtLatch

/-!
# CoinLatch — the coin door joined to the latch

The coin door (`RH.CoinDoor`): at every height the strip's zeros are no more than the coin's zeros. The latch
(`RH.BrandtLatch`, on `RH.BoundGivesHeat`): the deficit of `ζ`'s Hecke step at one prime `q`, `4q · W(v) − W(T_q v)`, is
nonnegative on pole-free windows (`RamanujanAt q`), the limit the level pencils are asked to reach. Each is the Riemann
hypothesis (`rh_iff_coin_pays`, `rh_iff_ramanujanAt`); here they are joined to each other: the coin pays at every height
exactly when the deficit at `q` is nonnegative, and flips that pay give the latch's limit statement.
-/

set_option autoImplicit false

namespace RH.CoinLatch

open RH.CoinDoor RH.BoundGivesHeat RH.BrandtLatch RH.Thesis

/-- The coin pays at every height exactly when the window bound holds at the prime `q`. On the proof path it joins the coin
door to the one-prime door the latch feeds. -/
theorem coin_pays_iff_ramanujanAt {q : ℕ} (hq : q.Prime) :
    (∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard) ↔ RamanujanAt q :=
  rh_iff_coin_pays.symm.trans (rh_iff_ramanujanAt hq)

/-- If the coin's flips are at least the strip's zeros at every height, the window bound holds at every prime `q`. On the
proof path it is the coin door's open input giving the latch's conclusion. -/
theorem ramanujanAt_of_flips_pay (h : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Flips T).encard) {q : ℕ} (hq : q.Prime) :
    RamanujanAt q :=
  ramanujanAt_of_rh (riemannHypothesis_of_flips_pay h) hq

/-- If the coin pays at every height, `ζ`'s deficit at the prime `q` is nonnegative on every pole-free window whose Hecke
image is a window: the limit of the latch. On the proof path it states the latch's target from the coin. -/
theorem zetaDeficit_nonneg_of_coin_pays (h : ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard) {q : ℕ} (hq : q.Prime)
    (y : ℝ) (hy : 1 < y) (v : ℝ → ℝ) (hv : IsWindow y v) (hTv : IsWindow y (RH.NaturalHodge.heckeW q v))
    (hm : poleMoment v = 0) : 0 ≤ zetaDeficit q y v := by
  have hR := (coin_pays_iff_ramanujanAt hq).1 h y hy v hv hTv hm
  unfold zetaDeficit
  linarith

/-- Forms that are nonnegative on pole-free windows and converge to `ζ`'s deficit at `q` make the coin pay at every height.
On the proof path it is the latch's limit door ending at the coin. -/
theorem coin_pays_of_deficit_limit {q : ℕ} (hq : q.Prime) (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ k y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 → 0 ≤ D k y v)
    (hconv : ∀ y v, 1 < y → IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) → poleMoment v = 0 →
      Filter.Tendsto (fun k => D k y v) Filter.atTop (nhds (zetaDeficit q y v))) :
    ∀ T : ℝ, 0 ≤ T → (Owed T).encard ≤ (Paid T).encard :=
  rh_iff_coin_pays.1 (riemannHypothesis_of_deficit_limit hq D hD hconv)

end RH.CoinLatch
