# exchange_coupling: the coupling is the neighbour exchange, run to its limit by the touch (2026-12-13)

Tom, 2026-12-13: "Neighbour exchange is coupling, compression is time dilaration and not violating lorentz"; "we have the how
erogrophese touch and the heck frenqeuncies and gallois"; "prove the rh coupling".

The Lean is in the tree: `Vendor/Whole/Dec13/ExchangeCoupling/ExchangeCoupling.lean`, module
`Vendor.Whole.Dec13.ExchangeCoupling.ExchangeCoupling`, namespace `RH.ExchangeCoupling`, imported by `Vendor.lean`. Mathlib
only. `Axioms.lean` here prints its 28 theorems into `axioms.out`: 25 on `[propext, Classical.choice, Quot.sound]`, three integer facts on `[propext]`.

| Theorem | Statement |
|---|---|
| `detailed_balance` | reciprocal counts `b m_E = c m_D`: the exchange at the mass weights is the same both ways |
| `coupling_eq` | the coupling, the one-way exchange per step at equilibrium, is `π_E π_D (b + c)/N` |
| `matter_eigen`, `vacuum_eigen`, `gap_eq` | vacuum `N` on the constants, matter `N − b − c` on `(b, −c)`; the coupling is `π_E π_D (1 − matter/vacuum)` |
| `rank16_reciprocity`, `rank16_matter_two`, `rank16_coupling_two` | the record's `p = 2` counts 18225, 12870, 32895 are reciprocal for `2·696729600²` and `2¹⁵·16!`; matter 1800, gap 31095; coupling `(12870·18225)/(31095·32895) ≈ 0.2293` |
| `N16_two`, `lam16_two`, `N16_three`, `lam16_three`, `coupling16_two`, `rank16_coupling_three` | the general rank-16 formula `π_E π_D (1 − λ(p)/N(p))` at `p = 2` and `p = 3` (`τ(3) = 252`: `7075840/7176640`) |
| `abs_lam16_le`, `coupling16_near_limit`, `coupling16_tendsto` | under Δ's touch (Deligne's bound) the matter is at most `16p¹⁰`, the coupling is within `16 π_E π_D/p⁴` of `π_E π_D ≈ 0.2426`, and tends to it |

| `mass_rank16`, `piEpiD_eq_691`, `exchange_two_691`, `gap_dvd_691`, `ramanujan_691_two_three`, `coupling16_two_691` | 691 (Tom: "and also deep deep number throyr"): the masses add to Siegel's mass `691/277667181515243520000`, so the coupling's limit is exactly `π_E π_D = 115830/691²`; the exchange carries 691 once (`18225 + 12870 = 691·45`; Ramanujan's congruence `691 ∣ 1 + p¹¹ − τ(p)` gives `691 ∣` the exchange at every `p`); the coupling at `p = 2` is `115830·45/(691·32895)`. The congruence is the input of Ribet's proof that 691 divides the class number of `ℚ(ζ₆₉₁)` (cited) |

What it does not do: identify the coupling with a physical constant. Against the measured weak mixing angle (receipt
`compute/receipts/2026-12-13_neighbour_exchange_coupling`) the range 0.2293–0.2426 contains its running and no prime matches
at the measured precision. The touch used is Δ's (Deligne, a hypothesis as elsewhere in the record), not ζ's.
