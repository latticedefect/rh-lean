# band_level_five — `widen_core` at `n = 4` (level 5, `x = 5`) by the band reduction: sizing (2026-11-20, quick tests)

Tom, after `widen_core_three` was sealed: "okay lets go". The next case of `widen_core_ge_three` is `n = 4`, `PFLevel 5`.

## Quick tests (`scratch/`, not receipts)
- `sizing.py` → `sizing.out`: the band reduction's own conditions (script 265: `hJ`, `hS` with `ε_c = √(2a)·2(Ta)^{2J}/(2J)!`) at
  `x = 5`, `a = log 5/2`, teeth 2, 3, 4, 5. Control `x = 4, T = 130`: `J ≥ 132–136` for `hS` (the record used 150). At `x = 5`:
  `μ > 0` from `T ≈ 502`; `T = 520`: `μ = 0.035`, `J ≈ 580`; `T = 560`: `μ = 0.109`, `J ≈ 625`; `T = 600`: `μ = 0.178`, `J ≈ 668`.
- `cost.out`: the level-4 kernel certificate's design scaled to `x = 5, T = 560, J = 625` (calibrated on level 4: predicted
  `N = 312`, `P = 2³⁹⁰`, 20 MB of tables, 15M Hankel products, against the actual 320, `2³⁸⁴`, 17.6 MB, 15M): `N ≈ 1450`,
  `P ≈ 2¹⁴³⁰`, entries of 2000–3500 bits, about 1.5 GB of tables, 1.3·10⁹ products in the Hankel check, about 350× level 4's
  kernel work (~200 h CPU). The cause is the one global Taylor expansion of `cos(aτu)` on `[0, T]`: `Ta = 451`, so every
  coefficient carries `e^{Ta} ≈ 10¹⁹⁶` and the cancellation needs `P ≈ e^{2Ta}`.

## Reading
The level-4 design does not carry to level 5. A level-5 certificate needs the τ-part computed without the global expansion
(for instance per piece of `[0, T]`, so that each expansion has a small `T·a`). Either way it is one more level: the block grows
like `e^{4√x}` (`plans_2026-11-18/band_level_four/NOTES.md`), so levels one at a time never close `widen_core_ge_three`.
