# shtuka_mass_law — 2026-12-14

Tom, 2026-12-14: "put it all in the tree" (one general law of the shtuka's genera: at every rank 8k and every prime p,
the numerator of the mass divides the product of the cusp gaps of the p-neighbour gluing; no level-by-level work).

The Lean is `Vendor/Whole/Dec14/ShtukaMassLaw/ShtukaMassLaw.lean` (`RH.ShtukaMassLaw`). Every statement there is proved
(numbers by `decide +kernel` / `norm_num`); this run is an independent check of the general law on random gluings, of
the rank-16 and rank-24 numbers, and a look at how far the identity "mass numerator = product of ζ(1 − k) numerators"
reaches beyond the ranks the Lean states (16, 24, 32). A receipt was optional in the brief.

## Proposal
Written with the script, before reading its output. The script was run once to a log, a dead line was then removed
(no effect on output), and it was run again; the two logs are identical apart from the wall time.

- QUESTION: (1) On random reciprocal integer gluings (`n = 2..8` classes; weights `m` with `gcd = 1`, positive or of
  mixed sign; connected and disconnected), does `∑ mᵢ` divide `g = Tr adj(N·I − B)`, with `adj = c·𝟏·mᵀ`, `c ∈ ℤ`, and
  is `g = (−1)^{n−1}` times the `X`-coefficient of `χ_L` and the signed `χ_L/X` at 0 (`mass_dvd_cuspDet`,
  `cuspDet_eq_const_mul`, `charpoly_coeff_one`, `trace_adjugate_eq_prod`)? (2) Rank 16: the weights
  `(autE, autD)/gcd`, the mass, the `p = 2` counts, and `691 ∣ (1+p+p²+p³)(1+p¹¹−τ(p))` and `691 ∣ 1+p¹¹−τ(p)` for
  `p < 60`; `691 ∤ 1 + x²` for all `x`. (3) Rank 24, `p = 2`, Nebe–Venkov's eigenvalues: the product of the 23 gaps
  against the mass numerator; the primitive integer weights `mᵢ = lcm/|Autᵢ|`, their sum, and `c = g/∑mᵢ`.
  (4) For `n = 8, 16, …, 96`: is the numerator of Siegel's mass `|N_{n/2}| · ∏_{j<n/2} |N_{2j}|`, `N_k` the numerator of
  `ζ(1 − k) = −B_k/k`?
- HYPOTHESIS: (1) every instance passes (the Lean theorem; positivity of `m` is not needed). (2) all hold (Ramanujan's
  congruence; `691 ≡ 3 mod 4`). (3) `num ∣ g`; `lcm = den` and `∑ mᵢ = num` exactly; `c` an integer. (4) equality at
  16, 24, 32 (the Lean); expected to fail from rank 40, where `B₃₆`'s denominator carries 37 (`36 ∣ 36`, von
  Staudt–Clausen) and cancels the 37 of `N₃₂`.
- REFUTES / STOP: any instance in (1) with `∑m ∤ g`, `adj ≠ c𝟏mᵀ`, `c ∉ ℤ`, or `g` different from the `χ_L`
  coefficient (a Lean statement contradicted: stop). In (2)/(3) any mismatch with the Lean's numbers (stop). (4) is
  not a Lean claim beyond 32: a ratio other than 1 there is a finding, not a stop.
- NODES: (none)

## Run
- command: `sage -python compute/sage/shtuka_mass_law/shtuka_mass_law.py > compute/receipts/2026-12-14_shtuka_mass_law/log.txt`
- python: Sage's Python 3.14.3 (SageMath 10.9, 2026-05-04); exact arithmetic throughout (`ZZ`, `QQ`, `Fraction`)
- machine: Darwin arm64
- repo commit: 10eeccb66d9d15dfcbd8d86fc84ff0796b1ef4a0 (script, Lean module and this file uncommitted at the run)
- parameters: seeds `20261214` (Python `random` and Sage); 150 gluings per (kind, n), `n = 2..8`, three kinds
  (positive weights, signed weights, disconnected: no edges between the two halves when `n ≥ 4`); weights in
  `[1, 30]`, symmetric `T` in `[0, 5]`, `Bᵢⱼ = mⱼTᵢⱼ` off the diagonal, `N` the largest off-diagonal row sum plus
  `0..10`, diagonal filled to row sum `N`; `τ(p)` from Sage's `delta_qexp(60)`; Bernoulli numbers from Sage.
- wall time: 1.7 s (8 s with Sage start-up)
- log: log.txt
