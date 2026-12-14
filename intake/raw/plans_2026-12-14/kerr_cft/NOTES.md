# kerr_cft: the Kerr/CFT temperatures of the fabric's black hole are the vacuum boost (2026-12-14)

Tom, 2026-12-14: "Put it all in" (item 3 of the thesis_final list).

The Lean is in the tree: `Vendor/Whole/Dec14/KerrCFT/KerrCFT.lean`, module `Vendor.Whole.Dec14.KerrCFT.KerrCFT`, namespace
`RH.KerrCFT`, imported by `Vendor.lean`; on `RH.KerrComplexTime` (`rp`, `rm`, `D`), `RH.Bootstrap.Kerr.rung_horizons` and
`RH.BoostRotation`. `Axioms.lean` here prints the axioms of its 9 theorems into `axioms.out`: all
`[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Source

new-physics `thesis_final` Chapter 4 §4.1.4d addendum, lines 2429–2449: extremal 4D Kerr has `T_L = 1/2π`, at the modular
self-dual point. The left and right temperatures `T_L = (r₊ + r₋)/(4πa)`, `T_R = (r₊ − r₋)/(4πa)` are cited from Castro,
Maloney, Strominger, "Hidden conformal symmetry of the Kerr black hole", Phys. Rev. D 82 (2010) 024008, and are definitions
here (`tL`, `tR`). Reading them on the fabric's hole (`RH.RhoDelta`: mass `λ/4`, spin `√q/2`) is new.

## What it says

| Theorem | Statement |
|---|---|
| `twoPi_tL_hole` | `2πT_L = λ/(2√q)` at every `λ` |
| `hole_D`, `twoPi_tR_hole` | `2πT_R = √(λ² − 4q)/(2√q)` |
| `photon_temps` | at the photon `λ = q + 1`: `2π(T_L, T_R) = (cosh η, sinh η)`, `η = ½ log q` |
| `photon_velocity` | `T_R/T_L = tanh η`, the vacuum's velocity `(q − 1)/(q + 1)` |
| `photon_left_inverse` | `1/(2πT_L) = 2√q/(q + 1) = sech η`, the time dilation |
| `edge_temps` | at the Ramanujan edge `λ = 2√q`: `2πT_L = 1`, `T_R = 0` (the extremal value `T_L = 1/2π`) |
| `frobenius_of_temps` | `√q · 2π(T_L ± T_R)` sum to `λ`, multiply to `q`: the Frobenius pair, roots of `X² − λX + q` |
| `left_temp_decay` | matter `λ = 2√q cos θ` against the photon: `T_L/T_L = cos θ / cosh η`, the decay ratio |

## Caveat

For `|λ| < 2√q` the hole spins faster than extremal; `D` clamps `√(M² − a²)` to 0, so `T_R` is stated only with real
horizons and has no physical meaning below the edge.
