# golden_split — proposal (registered 2026-11-07, before any computation)

Tom: "yeah the twist is the qusicrsytal.. but if the prime has golden frequency its like alpha the hum of the the lattice where when
you're off.. mass", "Yes, register it".

## Context
`golden_comb` (ab9bd366, positive): the golden Weil form of `ζ · L(χ₅)` has even photon-free minimum `m(x)` = `1.30, 0.756, 0.308,
0.111, 0.0360, 0.0119, 0.00322, 0.000875` at levels 4–11. Every prime power that entered there is inert-derived or ramified (`4 = 2²`,
`5`, `9 = 3²`); inert primes have weight `0` at `log p`. No split (golden-frequency, `χ₅(p) = +1`) prime has entered. The comb term of
`m` enters at level `m + 1` (it is read for `m < x`). In levels 11–21 the nonzero entries are `11` (split, weight `2 log 11/√11 = 1.446`),
`16 = 2⁴` (weight `2 log 2/4 = 0.347`) and `19` (split, `2 log 19/√19 = 1.351`); `12–15, 17, 18, 20` add nothing (inert `13, 17`:
weight 0; `12, 14, 15, 18, 20`: not prime powers).

Drop ratio `r(x) = m(x)/m(x + 1)`. Entries: `r(11)` (11 enters), `r(16)` (16), `r(19)` (19). Seen so far: `r(9) = 3.71` at the
inert entry `9 = 3²`, against `3.02` and `3.68` at the neighbouring non-entry levels: the inert entry barely shows.

## Disclosure
Nothing of this run has been computed. Nothing above level 11 of the golden form has been computed in this repository.

## QUESTION
Does a golden-frequency (split) prime pull the golden form's gap down harder than the levels around it, where nothing enters?

## HYPOTHESIS (Tom's reading: split primes are the lattice's hum; the off ones carry the mass)
- H_split: `r(11) ≥ 1.5 · (r(10) + r(12))/2` and `r(19) ≥ 1.5 · (r(18) + r(20))/2`.
- H_small: the small inert-derived entry does not: `r(16) < 1.5 · (r(15) + r(17))/2`.

## WHAT WOULD REFUTE IT
- `r(11)` or `r(19)` below `1.5×` the mean of its two neighbours: a split prime does not stand out from the levels where nothing enters.

## Method (fixed before the run)
- `compute/sage/golden_comb/golden_comb.py` (commit 8f60145f, unchanged), `polys 80` cache (widen_budget's command), rows
  `n = 10, …, 20` (levels 10–21), `J = 60, 80`, dps 100, N = 300.
- `m(x) = 2λ + log 5` as in golden_comb; each level 11–20 appears twice and the two must agree.
- Validation: the `n = 10` row at `J = 60` must reproduce golden_comb's `J = 60` values (`m(10) = 0.003216142…`, `m(11) = 0.000874551…`)
  in every printed digit.
- Convergence: relative change of every `m(x)` between `J = 60` and `J = 80` below `10⁻²`; the ratios are read at `J = 80`.

## Verdict rule
- positive: validation reproduces, every level converged, H_split holds (both 11 and 19).
- negative: validation reproduces, every level converged, H_split fails for 11 or for 19.
- inconclusive: anything else.
H_small is reported but does not enter the verdict. Numerical only.

## NODES
`RH.Golden.zeta_ne_zero_of_goldenRH`, intake `zq_switch/GoldenRH.lean` (context only; no statement edited).
