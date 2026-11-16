# grassmann_banach — results

**VERDICT (run 2, addendum A): NEG** (H1 NEG at `n = 3 … 8`; H2′ NEG; C1′, C2′ PASS). Run 1's numbers (own `J = 9`
double-precision basis) were not converged and its verdict is withdrawn (addendum A); `data/results.json` and `log.txt` are run 1,
kept as the record.

Controls: C1′ the full form `W_n` on photon-free `(n+1)`-windows reproduces `widen_budget`'s recorded `lam_m` at every `(n, J, dps)`
to all 30 stored digits (relative difference 0); C2′ dps 100 and dps 150 agree to all 30 digits at `n = 2`, `J = 80`. (The rebuilt
cache's file hash, `cd1000e4…`, differs from the recorded `1606f386…`: the pairs are written in completion order; C1′ shows the
contents agree.)

1. **hpos fails at every level `n = 3 … 8`, already with no primes (H1).** `λ_S(n)` is the least value per unit `L²` norm of `Q_S`
   (the Weil form with the determinant over the primes in `S`) on photon-free `(n+1)`-windows; `J = 80`, dps 150; every value below
   is decided (`J = 60` agrees to `≤ 4·10⁻⁴` relative):

   | `n` | `∅` | `{2}` | `{2,3}` | `{2,3,5}` | all primes = `W_n` |
   |---|---|---|---|---|---|
   | 2 | +0.0825 | | | | 9.45e−4 |
   | 3 | −0.154 | −0.067 | | | 9.85e−8 |
   | 4 | −0.308 | −0.372 | | | 3.13e−12 |
   | 5 | −0.419 | −0.424 | | | 8.18e−17 |
   | 6 | −0.506 | −0.431 | | | 1.05e−21 |
   | 7 | −0.577 | −0.484 | −0.346 | −0.103 | 1.37e−26 |
   | 8 | −0.636 | −0.623 | −0.432 | −0.318 | 1.28e−31 |

   Every proper subset `S` of the primes `≤ n` gives a negative `λ_S` at every `n ≥ 3` (`data/run2_analysis.txt`, all subsets),
   so no order of the primes keeps the approximants nonnegative: only the complete determinant does. `Q_∅` is the archimedean
   term alone.
2. **The contraction fails (H2, H2′).** The errors `E_S = Q_S − W_n` are indefinite at every `n ≥ 2` (at `n = 3`: eigenvalues
   `±0.901`). On the zero cone of `E_S` the next error is decided nonzero for **every order at `n = 4, 5, 6`** (e.g. `n = 4`: a
   photon-free window with `E_∅ = 0` and `E_{2} = −0.0986`, `E_{3} = +0.0986`), so no `κ < 1` exists for it. At `n = 3`, and
   for some orders at `n = 7, 8`, the one pencil witness the rule searches gives a next error of size `10⁻¹⁵ … 10⁻²⁴`, not stable in
   `J`: undecided by this method, not a pass.
3. **`n = 2` passes both** (`Q_∅ ≥ 0.0825`, `Q_{2} = W_2`), the level already sealed.

Reading in the Lévy form (sealed `RH.Thesis.LevyEnergy`, `MagicMap.weilForm_rung_mass`): on photon-free windows
`W_n = E + C_n − M_n‖g‖²` with `E` (archimedean jump energy) and `C_n` (prime jump energy) both `≥ 0` and the mass
`M_n = 2Σ_{m≤n} Λ(m)m^{−½} − k(0)`. A partial determinant adds each prime's jump energy with its mass, while the arch's mass
`−k(0) = 5.37` is there from `k = 0`; the negatives above are that mass, not a sign of the energies. The `∅` column is
`2026-11-07_golden_arch_ground`'s `λ_arch` (`0.08250`, `−0.15433` at levels 3, 4; agreement to 6 digits), not cited in the
proposal; the Poincaré form itself is `MagicMap.widen_core_iff_poincare` (`plans_2026-11-07/zq_switch/`).

Reach: building the determinant one prime's local factor at a time gives no nonnegative sequence at any level above 2, in any
order, so the Banach doors gain nothing from the determinant and stay equivalent to `widen_core`. Earlier run of the same forms:
`2026-11-01_widen_budget` (the widening step lowers the archimedean energy, `Δ_arch < 0`; projection monotonicity refuted).
