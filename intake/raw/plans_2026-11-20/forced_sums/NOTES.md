# forced_sums — the CM-type forced sums of the alpo.ge map, ours (2026-11-20)

Tom: "Yes, prove them" (the first gap of the map in `plans_2026-11-20/alpo_remark/NOTES.md`, layer 2). Their statements
(`Formalism/StatementCM.lean` of the alpo.ge tree: `IsCMType`, `dualType`, `counts`, `TwoTypes`, `ForcedSumIdentity`,
`ForcedSumCM`) were read as the map; the definitions and proofs here are ours, on the sealed `GzDoor`'s `Sz` and `Gz`.
Nothing of theirs is imported.

## What is proved (`ForcedSums.lean`, `lake env lean`, no errors, no warnings; `ForcedSums.out`: `[propext, Classical.choice, Quot.sound]`)

| statement | what it says |
|---|---|
| `IsCMType Φ`, `dualType Φ`, `Counts Φ σ`, `CountedBy Φ n`, `classSum l Φ a b` | a CM type of `ℚ(ζ_l)` holds exactly one class of each `{g, −g}`; its dual is `1` with the negatives of `Φ \ {1}`; `Φ` counts the classes outside it other than `−1`; `classSum = Σ_{n ≤ a/b, n counted by Φ} Λ(n)(a/n − b)` |
| `twoTypes` | for `l ≥ 3`, `Φ*` is a CM type containing `1`, and on `σ ≠ ±1` it counts exactly what `Φ` does not (their `TwoTypes`, without their `1 ∈ Φ`, which is not needed) |
| `classSum_add_le` | for `l ≥ 3`, `Φ` a CM type with `1 ∈ Φ`, `b > 0`: `classSum Φ + classSum Φ* ≤ b · Sz(a/b)`: the remainder of their `ForcedSumCM` is `≥ 0` (no primality of `l` needed) |
| `forcedSumIdentity` | `b · Sz(a/b) = a (log(a/b) − 1 − γ) + b · Gz(a/b)` for `b > 0` (their `ForcedSumIdentity`) |
| `riemannHypothesis_of_classSum_lower` | door: if for every `ε > 0` there are `C, X₀` with, at every `x ≥ X₀`, some `l ≥ 3` and CM type `Φ ∋ 1` whose two class sums add to at least `x log x − (1 + γ) x − C x^{½+ε}`, then `RiemannHypothesis` (through `GzDoor.riemannHypothesis_of_Gz_bound`, sign `−1`) |

## The open input

The lower bound on the two class sums, with `l` free to depend on `x`. The remainder `R` (classes `0, ±1` mod `l`) is
`≥ 0`, so the hypothesis asks the class sums to capture the main term `x log x − (1 + γ) x` up to `x^{½+ε}`; that needs
`R` small, i.e. `l` large (their upper half of `ForcedSumCM`, `R ≤ 3a/l · log(a/b)(1 + log(a/b)) + a log l/(l − 1)`,
next in this folder). In the alpo.ge engine the sign of the class sums comes from point counts of CM motives of type `Φ`
(map layer 3).
