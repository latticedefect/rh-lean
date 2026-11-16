# grassmann_banach — proposal (registered 2026-11-16, before any computation)

Tom: "why don't you do the banack with prime and the graassmnina determinent", then "Yes, measure them". Do the Grassmann
(Euler-determinant) approximants satisfy the two hypotheses of the sealed `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx`?

## Earlier runs of the idea (read 2026-11-16)
* `2026-11-14_ward_sections` (POS, reach short): the Ward-corrected determinant in the sections door's norm, not the Weil form.
* `2026-11-16_ward_completion` (INCONCLUSIVE, corrected): the determinant's kernel `Ex` with the Ward term; a kernel minimum, not the
  form on windows.
* `2026-10-30_deep_bridge` (NEG): raw partial Euler products near the line.
* `2026-10-27_positive_chase`, `2026-10-29_flow_entropy`: the truncated form `Q^(X)` in the height abscissa `X`, not in primes.
* LIVE_PROOF (Banach + modular polynomials): with `Q` arbitrary the door's hypotheses are `widen_core`
  (`brandt_banach_hyps_of_widen_core`). No run has measured a prime-by-prime approximant against `hpos` and `hbanach`.

## Objects (fixed before the run)
* The door: `hpos`: `0 ≤ Q n k g` for every `k`, for `n ≥ 2`, `g` a window at level `n + 1` with `poleMoment g = 0` (assuming
  `PFLevel n`); `hbanach`: for each such `g` some `κ < 1` with `|Q n (k+1) g − W_n g| ≤ κ |Q n k g − W_n g|` for all `k`.
* `W_n(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ² k − 2 Σ_{m≤n} Λ(m) m^{−½} A_g(log m)` (the sealed `RH.Thesis.weilForm`).
* **Grassmann approximant** for an order `p₁, p₂, …` of the primes ≤ n: `Q_k(g)` = `W_n(g)` with the prime comb restricted to
  the powers of `p₁ … p_k` (each prime its whole local factor up to `n`); `Q_k = W_n` for `k ≥ π(n)` (`A_g(log m) = 0` for
  `m ≥ n + 1`). Error `E_k = Q_k − W_n = 2 Σ_{j>k} Σ_{p_j^a ≤ n} log p_j · p_j^{−a/2} A_g(a log p_j)`.
* Windows: span of `φ_j(w) = b(w/a)·P_{2j}(w/a)`, `a = log(n+1)/2`, `b(x) = exp(−1/(1−x²))` on `|x| < 1` (C^∞, even, support
  `[−a, a]`), `j = 0 … J−1`, `J ∈ {6, 9}`; photon-free subspace `M₀ = ∫ g cosh(w/2) = 0`.
* Quadrature: Gauss–Legendre in `w` (3000 nodes on `[0, a]`); `τ` grid step `0.02` on `(0, 800]`, trapezoid; `k` by mpmath digamma.
* Levels `n = 2 … 8`. Increasing order; also every order of the primes ≤ n.
* `λ_k(n)` = least generalised eigenvalue of `Q_k` against the L² Gram matrix on the photon-free span.

## Hypotheses and decision rules
* **H1 (hpos):** POS if `λ_k(n) ≥ −10⁻⁸` for every `n`, `k` (at `J = 9`); NEG if some `λ_k(n) < −10⁻⁶`, with its eigenvector
  as witness. No expectation by hand (`k < 0` for `τ` below about 7, where these windows' transforms sit; the primes can raise
  the form as well as lower it, since `A_g(t)` takes both signs on photon-free windows).
* **H2 (hbanach, increasing order):** NEG if at some `n`, `k < π(n)` there is a photon-free `g` in the span with
  `|E_{k+1}(g)| ≥ |E_k(g)|` and `E_k(g) ≠ 0`, or `E_k(g) = 0 ≠ E_{k+1}(g)` (searched on the pencil of `E_k`'s extreme
  eigenvectors); POS if no such `g` exists, by the sign of the generalised eigenvalues of `E_k² − E_{k+1}²` not being
  decidable this way: POS is declared only if `E_k` is definite and `sup |E_{k+1}|/|E_k| < 1` over the span. Expectation: NEG
  (`E_k` is indefinite, so it vanishes on a cone where `E_{k+1}` need not).
* **H2′ (any order):** the same for each order of the primes ≤ n; NEG if every order fails at some `n`.
* VERDICT: POS if H1 POS and H2 or H2′ POS with controls passing; NEG if H1 or H2′ NEG with controls passing; else INCONCLUSIVE.

## Controls
* **C1 (Plancherel):** `(1/π)∫₀^{800} ĝ_i ĝ_j dτ = ∫ φ_i φ_j` to `10⁻⁸` relative (Gram matrix).
* **C2 (autocorrelation at 0):** `A(0)` matrix equals the Gram matrix to `10⁻¹⁰` relative.
* **C3 (target):** `λ_{π(n)}(n)`, the least value of `W_n` on photon-free `(n+1)`-windows, is `≥ −10⁻⁸` (Weil positivity, true
  under RH; a failure means a bug).
* **C4 (τ cutoff):** the archimedean matrix at `τ ≤ 400` and `τ ≤ 800` agree to `10⁻⁹` relative.
* Reported, not a rule: `λ_k(n)` at `J = 6` against `J = 9`.

## Addendum A (registered 2026-11-16, after run 1, before run 2): run 1 was not done properly
Tom: "you didn't do it proplery". Run 1 (`grassmann_banach.py`) used its own basis of 9 bump-times-Legendre functions in double
precision, not the record's converged machinery, and its numbers are not converged: its target at `n = 2` (`W_2` on photon-free
3-windows) is `6.8·10⁻³` at `J = 9` and `1.08·10⁻²` at `J = 6`, against the record's converged `λ(3) = 9.451·10⁻⁴`
(`2026-11-01_widen_budget`, `J = 80`, dps 150). The earlier-runs list also missed `2026-11-01_widen_budget`, which measures the
same forms (`Δ_arch < 0` at every `n`; projection monotonicity K2 refuted). Run 1's verdict is withdrawn; run 2 decides.

Run 2 objects: `widen_budget.py`'s own `level(·, n+1, J, 1)` (plain Legendre basis `P_{2j}(w/a)` on `[−a, a]`, exact autocorrelation
polynomials over `ℚ`, w-space archimedean term, the pole vector `c`) and its `cmin` (least value of `vᵀMv / vᵀGv` on `cᵀv = 0`),
read from the same file at commit `a5fd555a`'s hash; cache rebuilt by `widen_budget.py polys 80`. `Q_S = Ar + Σ_{m ≤ n, p(m) ∈ S} Pr_m`
for each set `S` of primes `≤ n` (an order's `Q_k` is `Q` of its first `k` primes), `E_S = Q_S − W_n`. `n = 2 … 8`; `J = 40, 60, 80`
at dps 150; `N = 300` nodes (widen_budget's).

Run 2 rules (replace H1/H2 rules above). A value's sign is **decided** if `|v(J80)| > 10 |v(J80) − v(J60)|` (widen_budget's 10× rule).
* H1: NEG if some decided `λ_S(n) < 0` with `S` a proper prefix of every order (in particular `S = ∅`); POS if every `λ_S ≥ 0`
  decided for some order's prefixes at every `n`; else UNDECIDED at that `n`.
* H2 (per order): NEG at `n` if for some prefix `S ⊂ S′` (one prime added) `E_S` has decided eigenvalues of both signs and the
  window `v` on its zero cone (pencil of its extreme eigenvectors, `E_S(v) = 0`) has `|E_{S′}(v)|` decided nonzero; H2′ NEG if
  every order is NEG at some `n`.
* VERDICT as above.
* Controls: C1′ `λ_{all primes}(n)` reproduces widen_budget's recorded `lam_m` at the same `(n, J, dps)` to `10⁻²⁰` relative;
  C2′ the dps-100 value at `J = 80` agrees with dps 150 to `10⁻²⁰` relative at `n = 2`.
