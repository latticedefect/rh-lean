# hecke_lee_yang: Lee–Yang zeros for every Hecke operator (2026-12-14)

Tom, 2026-12-14: "Put it all in" (item 7 of the thesis_final list).

The Lean is in the tree: `Vendor/Whole/Dec14/HeckeLeeYang/HeckeLeeYang.lean`, module
`Vendor.Whole.Dec14.HeckeLeeYang.HeckeLeeYang`, namespace `RH.HeckeLeeYang`, imported by `Vendor.lean`; on the record's
`RH.Ruelle.NSpinFull.ruelle_core` (sealed), `RH.ConnectRuelle.isingZ_ne_zero_of_norm_gt_one_vendored`
(`Vendor/Nov01/Ruelle/LeeYangFamily.lean`) and `RH.ExchangeCoupling`. `Axioms.lean` here prints the axioms of its 12 theorems
into `axioms.out`: all `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## Source

new-physics `thesis_final` Chapter 15 §15.10.3, line 1157: Eichler's Brandt matrices have nonnegative entries, so the Ising
model they couple is ferromagnetic and Lee–Yang applies at every `β` and every `q`. The record had the circle theorem at
level 167 only (`Vendor/Nov01/Ruelle/Brandt167.lean`).

## What it says

A gluing `B ≥ 0` with reciprocity `m i B i j = m j B j i` against positive mass weights has symmetric nonnegative exchange
fluxes `J i j = m i B i j` (`flux`): a ferromagnet.

| Theorem | Statement |
|---|---|
| `flux_symm`, `flux_nonneg` | reciprocity makes the fluxes symmetric; they are nonnegative |
| `leeYang_inside`, `leeYang_outside` | `isingZ` has no zero with every `|z_i| < 1`, nor with every `|z_i| > 1`, at every `β > 0` |
| `leeYang_circle` | one fugacity at every class: every zero has `|z| = 1` |
| `m16`, `B16`, `m16_nonneg`, `B16_nonneg`, `B16_rec` | the rank-16 genus (`E₈ ⊕ E₈`, `D₁₆⁺`): weights `1/|Aut|`, gluing `[[N − b, b], [c, N − c]]` |
| `rank16_leeYang_circle` | for any reciprocal Kneser counts, its Ising zeros are on the circle |
| `rank16_leeYang_two` | at `p = 2` (counts 18225, 12870, vacuum 32895, `RH.ExchangeCoupling.rank16_reciprocity`) |

The only hypothesis is reciprocity, which every Brandt matrix of every genus has at every prime; the fluxes are the
exchange couplings of `RH.ExchangeCoupling`.
