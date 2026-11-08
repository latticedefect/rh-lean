# V178 actual outer averages

**Lean candidate; author build passes; independent review pending.**

For every `n ≥ 1` and real `t`, the literal V176 full-history sum equals
`r₂ * outerSum₃ − r₃ * outerSum₂`; its independently selected off-profile
sum has the analogous formula. The independent sums use V177's actual sphere
correlation at every outer index and ordered return pair. The complement tests
V158's whole-sphere `outerProfileMatch` separately at each `(b,i,j)`.

`mixedShell_eq_outerAverage` gives `carrier n t` times the shell-three average
minus the shell-two average, with factor `(rₙ * collisionNormalization n)⁻¹`.
`offProfile_eq_outerAverage` gives the complementary difference with the same
factor and no carrier. The preceding `*_outerSum` theorems retain the literal
original `r₂*r₃*rₙ*collisionNormalization n` denominator. No inner population
or ordered return is dropped. Generic outer definitions cover every `m ≥ 1`.
Physical coordinates, total sphere clocks including zero strata, and literal
map composition are inherited unchanged.

The fresh combined build compiles frozen V177 from its original path,
`OuterAverages.lean`, then `Audit.lean`. It verifies all 251 unchanged upstream
source/object/log identities, Lean/package pins, and frozen V177 source/release
hashes. Default limits suffice; both mathematical-source logs are empty and
there are no compiler warnings. [Commands](evidence/COMMANDS.json),
[build record](evidence/BUILD_RESULT.json), and [all 35 declarations with
classification and complete axioms](evidence/DECLARATIONS.json) are retained:
12 public source declarations, 3 private source helpers, 20 generated constants.
All use only `propext`, `Classical.choice`, `Quot.sound`. Module-index coverage
includes lazily generated constants bearing V176/V177 names.

Source SHA-256: `2daf2be0913e2df27f71634241e7e40dca7abfe9405f492006ba2db5a35299d4`.

This proves no quantitative bound, composite-phase classification, signed
inequality, transfer, or RH implication. Next: independent review of the frozen
packet, then root registration and focused commit.
