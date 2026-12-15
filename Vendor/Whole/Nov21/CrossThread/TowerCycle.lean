-- MOVED from intake/raw/plans_2026-11-21/cross_thread/TowerCycle.lean@b75b7a677 (whole file, raw).
import Vendor.Whole.Nov21.CrossThread.CrossThread
import Vendor.Whole.Nov21.IcosianTower.IcosianTower

/-!
# TowerCycle: why the Iwasawa tower shows cycles

Tom, 2026-11-21: "and why we see the cyclces the isoawar towers".

At layer `n` of the icosian tower (the cyclotomic `ℤ₅`-tower over `ℚ(√5)`, `RH.IcosianTower`) the prime `2` has order
`4·5ⁿ` mod `5^{n+1}` (`two_order`) and reaches `−1` half way, at `2·5ⁿ` (`two_pow_half`). So its twist at that layer is the
rational twist `π/(2·5ⁿ)`, and `RH.CrossThread.cycle_iff_aligned` makes the tower's cycle the duty cycle: `2^k` is back at `±1`
exactly at the rungs where that twist lines up with the photon's axis, once every `2·5ⁿ` rungs. The cycle lengthens by `5` at
each layer.
-/

namespace RH.TowerCycle

open Real

/-- **The tower's cycle is the duty cycle.** At layer `n`, `2^k ≡ ±1 (mod 5^{n+1})` exactly when the layer's twist
`π/(2·5ⁿ)` lines up with the photon's axis at rung `k`. -/
theorem tower_cycle (n k : ℕ) :
    ((2 : ZMod (5 ^ (n + 1))) ^ k = 1 ∨ (2 : ZMod (5 ^ (n + 1))) ^ k = -1) ↔
      Real.sin (k * (π / ((2 * 5 ^ n : ℕ) : ℝ))) = 0 := by
  have h := RH.CrossThread.cycle_iff_aligned (g := (2 : ZMod (5 ^ (n + 1)))) (m := 2 * 5 ^ n) (by positivity)
    (by rw [RH.IcosianTower.two_order]; ring) k
  rwa [RH.IcosianTower.two_pow_half] at h

/-- **One rung in `2·5ⁿ`.** At layer `n`, `2^k ≡ ±1 (mod 5^{n+1})` exactly when `2·5ⁿ ∣ k`. -/
theorem tower_cycle_dvd (n k : ℕ) :
    ((2 : ZMod (5 ^ (n + 1))) ^ k = 1 ∨ (2 : ZMod (5 ^ (n + 1))) ^ k = -1) ↔ 2 * 5 ^ n ∣ k := by
  have h := RH.CrossThread.cycle_iff_dvd (g := (2 : ZMod (5 ^ (n + 1)))) (m := 2 * 5 ^ n)
    (by rw [RH.IcosianTower.two_order]; ring) k
  rwa [RH.IcosianTower.two_pow_half] at h

end RH.TowerCycle
