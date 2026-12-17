# qi_wire: the `ℚ(i)` ladder at levels 5 and 6 in the DAG (unit 68)

Tom, 16 Dec 2026: "Yes, wire it", then "Yes, file it". Filed by `scripts/pipeline/file_unit.py`
(`scripts/pipeline/units/unit68.spec.json`). Nothing is uploaded to Prove2me.

## The file

`QiWire.lean` (`RH.QiWire`) is vendored as `Vendor/Dec17/QiWire.lean`. Its three statements are DAG nodes
(`Theorems/Thm_RH_QiWire_*.lean`, `Solutions/S_RH_QiWire_*.lean`, `dag/nodes.yaml`, `dag/transfer.yaml`, blueprint chapter
`c72_unit68_qi_wire`).

| node | statement | proof |
|---|---|---|
| `pfLevelK_five` | `PFLevelK 5` | `RH.QiCheck5.pfLevelK_five`, the level-5 certificate in `Vendor/Whole/Nov12/QiLevelFive/` |
| `qk5_nonneg` | every level-5 window `g` with zero pole moment has `0 ≤ QK5 g` | the DAG's `RH.QiLevelFive.pfLevelK_five_iff` read at `pfLevelK_five` |
| `riemannHypothesis_of_pfLevelK_ge_six` | `(∀ n : ℕ, 6 ≤ n → PFLevelK n) → RiemannHypothesis` | the DAG's door `RH.QiChain.riemannHypothesis_of_pfLevelK_ge_four`, with `WeilCriterionK` (`RH.QiCriterion.weilCriterionK`), level 4 (`RH.QiCheck.pfLevelK_four`) and level 5 discharged |

The door's open input is `PFLevelK n` for every `n ≥ 6`. That is the `ℚ(i)` route's open input in `dag/STATE.md`.

## How it connects

`RH.GaussianLadder.pfLevelK_iff` (`Vendor/Whole/Dec17/GaussianLadder/GaussianLadder.lean`) states `PFLevelK x` as the
Gaussian prime side bounded by the archimedean side, on windows with zero pole moment:
`2 Σ_{n ≤ x} Λ_K(n) n^{−1/2} A_g(log n) ≤ (1/π)∫ĝ²k + (1/π)∫ĝ²k_χ`, with `Λ_K(n) = Λ(n)(1 + χ₄(n))` (`gaussVM`).

- **At a prime:** `Λ_K(p)` is `log p` times the Gaussian shtuka's Hecke count (`gaussVM_prime`).
- **Below level 5:** only the ramified prime contributes (`gaussVM_small`).
- **At 5:** 5 is the first split prime, `Λ_K(5) = 2 log 5` (`gaussVM_five`).

## Checks

- **Build:** `lake build` of each of the 7 modules (the vendored module, 3 solutions, 3 statements), one target at a time.
- **Axioms and types:** `Axioms.lean` → `axioms.out`. The three nodes are on `[propext, Classical.choice, Quot.sound]`, and
  `#p2m_type_eq` holds for each statement against its solution.
- **Not run:**
  - `scripts/blueprint.sh`, which builds every library;
  - the routes and graph regeneration.
