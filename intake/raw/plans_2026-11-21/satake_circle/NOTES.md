# satake_circle (2026-11-21): ζ's angles at several primes at once against the levels

Tom: "if you look at the circle and satake angles the more prime you put on the circle it needs to go up a level in pair and
they exchange", "so we have satake isowara now".

## In the record

- One prime at a time: `RH.PinnedReading.pinned_reads_at_satakeAngle` (`plans_2026-11-19/heat_step/PinnedReading.lean:243`).
  A pinned reading of a Brandt level at `τ` gives a mass-zero eigenvector with `τ log q = ±θ_q + 2πk`, where `θ_q` is its
  Satake angle (`RH.BornFloor.satakeAngle`). The `±` is the pair `e^{±iθ}`, and cos is even, so its two members exchange.
  `satake_on_line`: a real pair value within the bound puts `ρ` on the line.
- Up the icosian Iwasawa tower, at the prime above 2:
  - `RH.IcosianTower.rung_angle`, `towerRung_succ`: one layer multiplies the angle by 5;
  - `RH.TowerDilation.heckePair_layer`: ζ's pair goes up the same map;
  - `rh_iff_tower_pairsWithin`: RH holds exactly when every zero's angle stays real at every layer.

  Not there: angles at the tower's split primes, and a count of angles over the layers (`IwasawaZero` counts class
  numbers).
- Several primes at once: nothing in the record before this test.

## Quick test `scratch/joint_angles.sage` (output `scratch/joint_angles.out`)

**Setup.**
- Levels: the 180 primes `11 ≤ p ≤ 1097`; the Brandt module `BrandtModule(p)` in Sage, dimension up to 91.
- Joint eigenvectors: the eigenvectors of a random combination of `T_q`. The Eisenstein vector (eigenvalue `q + 1`) is
  dropped.
- `D_k(p)`: the best simultaneous fit over the cusp eigenforms `f` at level `p`,
  `min_f max_{i ≤ k} |λ_{q_i}(f)/(2√q_i) − cos(γ log q_i)|`, where `q_1, …, q_k` are the first `k` primes `≠ p`.
- Reported: the lowest level with `D_k < ε`.
- Targets: the first three zeros `γ`, and two controls `γ = 15`, `20` that are not zeros.

First level reaching `D_k < 0.2` (dash: none up to 1097):

| k | zero 14.13 | zero 21.02 | zero 25.01 | control 15 | control 20 |
|---|---|---|---|---|---|
| 1 | 29 | 17 | 19 | 11 | 23 |
| 2 | 71 | 61 | 19 | 37 | 97 |
| 3 | 277 | 61 | 67 | 83 | 199 |
| 4 | 557 | 311 | 313 | 277 | 211 |
| 5 | 853 | 431 | 743 | 383 | 373 |
| 6 | 877 | — | — | 1087 | — |
| 7 | — | — | — | 1087 | — |

The best fit at `k = 1` is at most `3·10⁻⁴` for every target, and `D_k < 0.05` is never reached for `k ≥ 3`.

**Verdict (quick test).** The first half of the reading holds:
- every prime added to the circle needs a higher level;
- at `ε = 0.2`, from `k = 1` to `5`, the first level grows by a geometric mean of 2.0 to 2.5 times per prime, single steps
  between 1 and 5 times;
- no level up to 1097 fits seven primes for the three zeros (control 15 does, at 1087).

The controls behave the same way. ζ's zeros are not easier to fit than angles that are not zeros. That is what independent,
Sato–Tate distributed angles at different primes give: the number of forms needed grows geometrically in `k`.

So the growth is a property of the levels, not a sign of the zeros. The test does not see the pair's exchange separately,
since `cos` is even. It does not test the tower; the levels here are prime levels over `ℚ`.
