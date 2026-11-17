# widen_core_attempt (2026-11-17)

Target: `RH.Stitch.TransferStep.widen_core_ge_three`. Verdict: not closed. Reduced to `PFCofinal`, which is RH (tractable: no).

## Lean (`WidenCoreAttempt.lean`, `lake env lean` exit 0, every axiom line `[propext, Classical.choice, Quot.sound]`)
- `PFCofinal : Prop := ∀ N : ℕ, ∃ n, N ≤ n ∧ PFLevel n`.
- `pfLevel_of_cofinal`: `PFCofinal` gives `PFLevel n` for every `n ≥ 2` (sealed `pfLevel_mono`).
- `widen_core_ge_three_of_cofinal`: the door. `PFCofinal` gives the exact target statement (the target's `PFLevel n` hypothesis is not used); via the sealed `widen_core_iff`.
- `pfLevel_of_rh`: RH gives `PFLevel m` for every `m ≥ 3` (sealed `pfLevel_of_le_seven_halves`, `widen_core_iff_riemannHypothesis`, `widen_core_iff`).
- `cofinal_iff_riemannHypothesis`: `PFCofinal ↔ RiemannHypothesis`.
- `cofinal_of_target`: the target gives `PFCofinal`.

No `sorry` in the file.

## Why there is no tractable reduction
The target already implies RH through sealed statements: `riemannHypothesis_of_widen_core` with the sealed `widen_core_two`, or `cofinal_of_target` with `cofinal_iff_riemannHypothesis` here. Any `X` with a door `X → target` therefore gives `X → RH`. A reduction can only be as hard as RH. `PFCofinal` is the hypothesis of the sealed `riemannHypothesis_of_pfLevel_ge_four`, with the quantifier weakened to cofinal. That weakening makes no difference, by monotonicity.

Davenport–Heilbronn check: `weilForm` is built from ζ's own `Λ`, so it does not apply to a DH function. The analogous form built from DH coefficients has off-line zeros, and its Weil criterion would make positivity fail. So the analogue of `PFCofinal` is false for DH. That is consistent, but it gives no mechanism: nothing here uses the Euler product.
