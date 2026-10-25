# Golden mode ledgers at P=23 and P=67 — 2026-09-19

The existing receipt `sage/348_metric_covariant_measured_golden_tower.sage`
already checked four strict-golden measured levels, including 23 and 67,
with 723 exact real-algebraic checks overall. It was not rerun.

The focused new `sage/316_e8_brandt_golden_23_67.sage` composes the
certified E8 face plane with the actual Brandt matrices and reciprocal
Eichler metrics. It exited 0 with exact AA checks:

```text
P=23 H=3: 1 photon + 2 strict-golden; endpoint +1; 13 teeth
P=67 H=6: 1 photon + 2 strict-golden + 2 shifted-golden + 1 other;
           strict endpoint +1, shifted endpoint -1; 28 teeth
```

Both factors at 67 intertwine all 28 checked prime-power operators with
E8 actions. The shifted source is `theta-I`, has polynomial `X²+3X+1`,
and is metric-orthogonal to the strict pair. This is finite computation,
not a Lean all-index tower theorem.

`RHClose/GoldenLevels23_67.lean` independently kernel-checks the exact
`3×3` and `6×6` Brandt/Fricke literals, Ward photon, Eichler symmetry,
golden polynomial kernels, Fricke parities, and full-basis determinants
`11/2` and `55/2`. The final selected run was:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/GoldenLevels23_67.lean
exit 0; no warnings
```

All 17 printed theorem axiom sets contain only `propext`,
`Classical.choice`, and `Quot.sound`. The 4096 MiB attempt stopped with
Lean's interpreter memory exception; it is not the accepted result.

`RHClose/E8TwoGoldenPlanes.lean` kernel-checks two mutually orthogonal
cyclic E8 root pairs with Gram `8I₄` and the block golden action. It also
proves no nonzero operator intertwines the strict `X²+X−1` factor with its
`X²+3X+1` shift. Its selected 6144 MiB check exited 0, and all three
printed axiom sets are the standard trio; an initial 4096 MiB run OOMed.

The full measured Brandt ranks vary. These certificates do not construct
the cofinal tower or the two same-coefficient continuum moments, and they
do not permit a Hecke-commuting color swap between the two unequal
quadratic factors at 67.
