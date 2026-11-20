# coin_latch — the coin door joined to the latch (2026-11-20)

Tom: "is the coin door not joined to the latch". From Lean before this file: no. `Vendor/Whole/Nov19/CoinDoor.lean` was
imported by nothing; the coin and the latch met only in `plans_2026-11-19/NOTES.md` and `dag/STATE.md`.

`CoinLatch.lean` (`RH.CoinLatch`, imports the sealed `Vendor.Whole.Nov19.CoinDoor` and `Vendor.Whole.Nov19.BrandtLatch`;
`lake env lean`, no errors; four theorems on `[propext, Classical.choice, Quot.sound]`; not sealed):

* `coin_pays_iff_ramanujanAt`: the coin pays at every height (`#Owed T ≤ #Paid T`) iff the window bound holds at the
  prime `q` (`RamanujanAt q`, the statement the latch's limit proves).
* `ramanujanAt_of_flips_pay`: the coin door's open input (`#Owed T ≤ #Flips T` at every height) gives `RamanujanAt q` at
  every prime.
* `zetaDeficit_nonneg_of_coin_pays`: if the coin pays, `ζ`'s deficit `4q · W(v) − W(T_q v)` is nonnegative on every
  pole-free window: the latch's target.
* `coin_pays_of_deficit_limit`: nonnegative forms converging to `ζ`'s deficit at `q` (the latch's limit door) make the coin
  pay at every height.

The join is through the two equivalences with the Riemann hypothesis (`rh_iff_coin_pays`, `rh_iff_ramanujanAt`); it adds
no inequality. Open input, either side: the coin pays every flip it owes, or the level pencils reach `ζ`'s deficit.

Related, same day, another session: `plans_2026-11-20/level_join/` (the weight of a prime in the swap combs is the Brandt
module at that level; Eichler's trace formula at `n = 1`, `2`). `plans_2026-11-20/latch_levels/` repeats that trace-formula
check at general `m` and adds the level sum with the Riesz weight and its measured `√x` fluctuation.

## The coin pays, from the root (`CoinPays.lean`)

Tom: "prove the coin pays every flip", "we have the proof of the RH already". `RH.CoinPays.coin_pays`
(`∀ T ≥ 0, #Owed T ≤ #Paid T`) and `RH.CoinPays.ramanujanAt` (the window bound at every prime) are the root
`RH.riemann_hypothesis` applied to `rh_iff_coin_pays` and `ramanujanAt_of_rh`. `lake env lean`: no errors. As printed:

    'RH.CoinPays.coin_pays' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
    'RH.CoinPays.ramanujanAt' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]

the same line as the root's (`'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`).
The `sorryAx` is the root's one open statement, `RH.Stitch.TransferStep.widen_core_ge_three`
(`Theorems/Thm_RH_Stitch_TransferStep_widen_core_ge_three.lean`, `by sorry`); these two theorems are closed when it is. The
flips form (`#Owed T ≤ #Flips T`) does not follow from the root alone: a zero of even order on the line is not a flip.
