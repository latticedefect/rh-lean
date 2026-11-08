# golden_split — results

VERDICT: negative (by the registered rule: validation reproduces at equal J, every level converged, H_split fails for 11 and for 19).

| level x | m(x), J = 60 | m(x), J = 80 | rel. change | r(x) = m(x)/m(x+1), J = 80 | entry at r(x) |
|---|---|---|---|---|---|
| 10 | 3.2161421e−3 | 3.2145426e−3 | 5.0e−4 | 3.677 | — |
| 11 | 8.7455113e−4 | 8.7425925e−4 | 3.3e−4 | **2.908** | 11 (split) |
| 12 | 3.0086742e−4 | 3.0062673e−4 | 8.0e−4 | 3.154 | — |
| 13 | 9.5415704e−5 | 9.5324972e−5 | 9.5e−4 | 3.191 | (13 inert, weight 0) |
| 14 | 2.9913995e−5 | 2.9875693e−5 | 1.3e−3 | 3.390 | — |
| 15 | 8.8302427e−6 | 8.8137782e−6 | 1.9e−3 | 3.396 | — |
| 16 | 2.5997738e−6 | 2.5951662e−6 | 1.8e−3 | **2.560** | 16 = 2⁴ |
| 17 | 1.0152394e−6 | 1.0136374e−6 | 1.6e−3 | 2.416 | (17 inert, weight 0) |
| 18 | 4.2044169e−7 | 4.1964197e−7 | 1.9e−3 | 3.299 | — |
| 19 | 1.2744089e−7 | 1.2719701e−7 | 1.9e−3 | **3.333** | 19 (split) |
| 20 | 3.8401719e−8 | 3.8167297e−8 | 6.1e−3 | 3.409 | — |
| 21 | 1.1250161e−8 | 1.1197027e−8 | 4.7e−3 | — | — |

- H_split, 11: `r(11) = 2.908` against `1.5 × (r(10) + r(12))/2 = 5.12`: fails (it is below its neighbours' mean `3.415`).
- H_split, 19: `r(19) = 3.333` against `1.5 × 3.354 = 5.03`: fails (equal to its neighbours within 1 %).
- H_small, 16: `r(16) = 2.560 < 1.5 × 2.906`: holds (reported, not in the verdict).
- Validation: the `n = 10`, `J = 60` row gives `m(10) = 0.003216142144`, `m(11) = 0.000874551125`, golden_comb's `J = 60` values.

## Reading (written after the run)
- A golden-frequency prime does not pull the gap down harder. Where 11 enters, the drop is smaller than at the levels around it
  (`2.91` against `3.15`–`3.68`); where 19 enters it is unchanged. The decay runs at about `3.2`–`3.4×` per level whether or not a prime
  enters; the low ratios at 16 and 17 sit around the small entry `16 = 2⁴` and the inert 17, which adds nothing.
- So, at these levels, the gap's fall is not driven by individual primes; it comes from the windows growing, with the primes acting
  jointly through the explicit formula. The split/inert distinction that set the golden form's margin at low levels (2 and 3 inert)
  does not show up one prime at a time here.
- Every level is positive: the golden form stays positive on even photon-free windows through level 21 (`m(21) = 1.1·10⁻⁸`).
