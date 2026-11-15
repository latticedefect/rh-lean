# The cycle expansion: the Ihara zeta function as a sum of Wilson loops

Tom 2026-11-15: "have we not done some of this work before in the repo … plaquette action, wilson loops and stuff … the
Hurwitz–Wilson and Ihara–Kazakov–Migdal", "Yes, prove it" (to: prove the Wilson-loop cycle expansion in Lean, the missing
link on the lattice side). `../../plans_2026-11-11/ihara_km/NOTES.md` listed it as not proved: Matsuura–Ohta (2.10),
`ζ_G(u; X) = exp Σ_k (u^k/k) Σ_{C reduced, |C| = k} Tr P_C(X)`.

## What is in the file

`WilsonCycles.lean`, namespace `RH.IharaKM` (it continues `IharaKM.lean`, which it imports from `.lake/intake_build/`),
compiled by `test.sh` (`WilsonCycles.out`: no errors, no warnings, no `sorry`; the nine theorems printed have
`[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`.

Directed edges are `E ⊕ E` (`inl e` forward, `inr e` backward), with `src`, `tgt`, the transport `link` (`X e` forward,
`(X e)⁻¹` backward) and `Follows d d'` (`d'` starts where `d` ends and is not `d` run backward). A closed reduced path of
length `n + 1` is `f : Fin (n + 1) → E ⊕ E` with `Follows (f i) (f (i + 1))` for every `i`, the successor cyclic
(`Reduced`); its Wilson loop is `hol f`, the ordered product of the transports; `loopSum n` is the sum of the traces of the
Wilson loops over the closed reduced paths of length `n + 1`.

| theorem | statement |
|---|---|
| `prod_ofFn_apply` | an entry of an ordered product `A 0 ⋯ A n` of matrices is the sum over the chains of indices between its row and column |
| `trace_prod_ofFn` | `Tr(A 0 ⋯ A n) = Σ_c ∏_i A i (c i) (c (i + 1))` over the closed chains `c : Fin (n + 1) → ι` |
| `trace_pow_succ` | `Tr(M^{n+1}) = Σ_g ∏_i M (g i) (g (i + 1))` over the closed walks |
| `derivative_det` | Jacobi's formula for a matrix of polynomials: `(det M)′ = Tr(adj(M) · M′)` (Mathlib at the pin has it only to first order at `0`, `derivative_det_one_add_X_smul`) |
| `derivative_charpolyRev` | `(det(1 − X W))′ = −Tr(adj(1 − X W) · W)` |
| `charpolyRev_logDeriv` | `(det(1 − XW))′ + det(1 − XW) · Σ_{j < N} Tr(W^{j+1}) X^j = X^N · (−Tr(adj(1 − XW) W^{N+1}))`, for every `N`, over any commutative ring |
| `charpolyRev_newton` | Newton's identities for a matrix: `(n + 1) c_{n+1} + Σ_{i + j = n} c_i Tr(W^{j+1}) = 0`, `c_m` the coefficients of `det(1 − X W)` |
| `W_apply` | the block of the edge matrix `W` from `d` to `d'` is `link d` when `Follows d d'`, else `0` (the four entry lemmas of `IharaKM` in one) |
| **`trace_W_pow`** | `Tr(W^{n+1}) = loopSum n`: the trace of a power of the edge matrix is the sum of the Wilson loops over the closed reduced paths of that length |
| `eval_charpolyRev_W`, `zeta_eq_inv_eval` | `det(1 − X W)` evaluated at `u` is `det(1 − u W)`; `ζ_G(u; X)` is its reciprocal |
| **`cycle_expansion`** | for every `N` there is a polynomial `Q` with `P′ + P · Σ_{j < N} loopSum(j) X^j = X^N Q`, `P = det(1 − X W) = ζ⁻¹` |
| `cycle_expansion_coeff` | `(n + 1) c_{n+1} + Σ_{i + j = n} c_i · loopSum(j) = 0` |

Read as power series, `cycle_expansion` is `u ζ′/ζ = Σ_{k ≥ 1} N_k u^k` with `N_k` the Wilson-loop sum over closed reduced
paths of length `k`: the logarithmic derivative of (2.10). It holds in every characteristic, which the exponential form
does not.

## How the proof goes

`Tr(W^k)` is expanded twice by the same statement (`trace_prod_ofFn`): once over closed walks in the index set of `W`,
which is pairs (block index, directed edge), and once, for each closed path of directed edges, over the block indices,
where the sum is the trace of the ordered product of the transports. `W_apply` turns the product of the entries of `W`
into the product of the `Follows` conditions and the transports' entries. For the generating identity: Jacobi's formula
by the permutation expansion and Cramer's rule; `(1 − XW) Σ_{j<N} (XW)^j = 1 − (XW)^N`; multiply by the adjugate and by
`W`, take the trace.

## What the thesis and the DAG already had (looked up 2026-11-15; Tom: "we should have some of this in the thesis or in the RH lean repo")

* **Thesis framework, `intake/raw/thesis_lean_framework/Framework/Brandt/WalkCountsToDeterminant.lean`:** Newton's
  identities (Faddeev–LeVerrier) run as list arithmetic on the walk counts `p_k = Tr(B₂(167)^k)`, giving the whole
  characteristic polynomial and `det B₂(167) = −27` (`elem167`, `det167_from_walkCounts`). Computation-grade there:
  `native_decide`, and `p₇ … p₁₅` are Sage literals. Its docstring lists as open the bridge from that recursion to
  `Matrix.det` and the characteristic polynomial (`open:fl-equals-det-bridge`), naming Newton's identities for a matrix
  as "a real formalization". **`charpolyRev_newton` here is that statement in general** (any matrix over any commutative
  ring, no eigenvalues), and `NewtonBridge.lean` (below) applies it to the thesis's own list function: the bridge is closed.
* **Thesis RH Lean, `intake/raw/thesis_rh/lean_rh_final/ClassicalRH/`:** `ChebyshevIhara.lean` (`iharaWalk`, the
  non-backtracking walk polynomials `W_{n+2} = t W_{n+1} − q W_n` of a regular graph, their Chebyshev form, the Ono–Saad
  link); `KMLogPotentialProved.lean` (the Kesten–McKay log potential resummed to the Euler factor);
  `WeilExplicit.lean` (`cuspidal_walk_bound`). Per eigenvalue on regular graphs; none states `Tr(W^k)` as a sum over loops,
  and none is in the DAG.
* **Sealed in this repository:** `RH.Thesis.Ihara.*` (4), `RH.WalkAngle.*` (9), `RH.WilsonPencil.*` (9),
  `RH.ConnectRuelle.ihara_factor_eq_site`, `RH.EsTower.ihara_root_on_circle`, the Brandt certificates `ihara_rh` at 41, 83,
  167, 263, and `RH.AttackCurves.ihara_closure_of_trace_bound` (if every power sum of the roots is `O(q^{n/2})` the roots
  lie on the circle `√q`). `trace_W_pow` says what those power sums count on a graph; joining the two needs
  `Tr(W^n) = Σ λ_i^n`, which Mathlib at the pin does not have and which is not proved here.
* **Sealed, at every prime of a Hecke tower (found on a broader search; Tom: "I thougth we proved a few things at all
  levels", "can you serach a little more broadly"):** `RH.Thesis.FrobeniusTrace` (11 statements) is this same identity for
  the `2 × 2` Frobenius companion `F_p`, whose `det(1 − X F_p)` is the pencil `1 − T_p X + p X²`:
  `frobSeries_mul_pencil` ("Newton's identity": `(Σ_{k ≥ 1} Tr(F_p^k) X^k)(1 − T_p X + p X²) = T_p X − 2p X²`, the trace series
  is `−X·pencil′/pencil`), `frobSeries_eq`, `trace_frobenius_pow` (`Tr(F_p^k) = α^k + ᾱ^k`), `frobTrace_add_two` (the Ihara
  recursion), `frobTrace_photon` (`1 + p^k` on the photon), `T_prime_pow_eq_dickson`; with
  `RH.Thesis.HeckeLOperator.localSeries_mul_pencil` (the local Euler factor) and `ward_all`. `charpolyRev_logDeriv` here is
  the statement for a matrix of any size; the sealed one is its rank-two case with coefficients in the Hecke ring. The two
  are not derived from each other in Lean.
* **At every level `x` of the Weil form (intake, 2026-11-14; Tom: "didn't we just do teh grassmanian"):**
  `../../plans_2026-11-14/sections/SectionsGrassmann.lean`, `SectionsLevel.lean`: the Grassmann determinant over any finite
  set of primes (`grass`, `grass_periodized_eq`, `hasMellin_grass`), `eulerDet S s = ∏_{p ∈ S}(1 − p^{−s})`,
  `logDeriv_eulerDet`, and `Ex_eq_archKernel_sub_logDeriv`: at every level `x` the certificate's kernel is `archKernel`
  minus `2 Re` of the logarithmic derivative of that determinant over the primes `≤ x`. In the terms of this file,
  `eulerDet S s` is `det(1 − W)` for the diagonal matrix `W = diag(p^{−s})`, its expansion over subsets of `S` is the sum of
  the `(−1)^k e_k`, and `Tr(W^k) = Σ_p p^{−ks}` are the loop sums; that identification is not in Lean.
* **Sealed, on the Brandt side:** the 58 levels `11 ≤ q ≤ 293` with kernel-checked certificates (`RH.FillM8.b11 … b293`,
  `BrandtCert.ihara_rh` at any certified level); `brandt167` with `trace_B` and `charpoly_factor_annihilates`.
* So one shape is in the record three times: the logarithmic derivative of a determinant is a sum over loops. Per prime,
  `2 × 2`, sealed; over the primes up to a level, intake; for any matrix and for a graph with matrices on its links, here.
  Not in the record before this file: the expansion over closed paths with matrices on the links, Jacobi's formula, and
  Newton's identities for a matrix of any size.
* Searched: every intake Lean file for Ihara, non-backtracking, closed walk, walk count, Wilson loop, cycle expansion,
  plaquette; every frozen statement's docstring and signature for a level, a tower or a certificate (170 hits, read by
  group); the frozen statements by name. Read: the headers of the three thesis files above, the sealed statements quoted.
  Not read: the other Brandt framework files that match, the thesis chapters and Sage scripts, `RH.ZQSwitch.OneWindow`
  (31 of the 170 hits).

## The bridge from walk counts to the determinant (`NewtonBridge.lean`; Tom 2026-11-15: "Yes, close it")

`NewtonBridge.lean`, namespace `RH.WalkCounts`, imports `WilsonCycles`; compiled by `test.sh NewtonBridge`
(`NewtonBridge.out`: no errors, no warnings, no `sorry`; the seven theorems printed have
`[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`.

| name | statement |
|---|---|
| `esym M k` | `(−1)^k` times the coefficient of `X^k` in `det(1 − X M)`: the `k`-th elementary symmetric function of the eigenvalues, defined without them |
| `esym_zero`, `esym_card` | `e_0 = 1`; `e_n = det M` for an `n × n` matrix |
| `newton_esym` | `(k + 1) e_{k+1} = Σ_{i ≤ k} (−1)^i e_{k−i} Tr(M^{i+1})`, over any commutative ring |
| `newtonStep`, `elemList` | the thesis's two list functions, copied verbatim from `Framework.Brandt` |
| **`elemList_traces`** | for an `n × n` rational matrix, `elemList [Tr M, …, Tr M^n] = [e_0, …, e_n]` |
| **`elemList_getLast`** | the last entry is `det M`: the thesis's `open:fl-equals-det-bridge` |
| `det_eq_of_traces_eq` | two `n × n` rational matrices with the same traces of the first `n` powers have the same determinant |
| `elem167` | on the thesis's fifteen walk counts the recursion returns `[1, 4, −17, −78, 99, 578, −212, −2066, 10, 3778, 550, −3351, −710, 1113, 324, −27]` (checked by the kernel, `decide +kernel`; the thesis used compiled evaluation) |
| `det_of_walkCounts167` | a `15 × 15` rational matrix with those fifteen traces has determinant `−27` |

What remains for `det B₂(167) = −27` as a statement about the matrix: that the traces of its first fifteen powers are the
listed numbers. The thesis proves the first six by compiled evaluation and takes the other nine from Sage; no matrix is
in this file. A kernel check needs the powers computed on lists and tied to `Matrix` multiplication.

## The join at every level (`GrassmannLoops.lean`; Tom 2026-11-15: "why not all levels", "didn't we just do teh grassmanian", "Yes, join them")

`GrassmannLoops.lean`, namespace `RH.Sections`, imports `SectionsLevel` (2026-11-14) and `NewtonBridge`; compiled by
`test.sh GrassmannLoops` (`GrassmannLoops.out`: no errors, no warnings, no `sorry`; the twelve theorems printed have
`[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`.

`primeDiag S s` is the diagonal matrix with one entry `p^{−s}` for each `p` of a finite set `S`.

| theorem | statement |
|---|---|
| **`eulerDet_eq_det`** | `eulerDet S s = det(1 − primeDiag S s)`: the Grassmann determinant's multiplier `∏_{p ∈ S}(1 − p^{−s})` is `det(1 − W)` |
| `hasMellin_grass_det` | on Mellin transforms the Grassmann determinant over `S` (`grass`) is multiplication by `det(1 − W(s))` |
| `eulerDet_eq_eval` | it is the value at `1` of the polynomial `det(1 − X W)` |
| **`trace_primeDiag_pow`** | the loop sums: `Tr(W^k) = Σ_{p ∈ S} (p^{−s})^k` |
| `esym_diagonal`, **`esym_primeDiag`** | the terms of the Grassmann determinant by degree: `e_k(W) = Σ_{T ⊆ S, #T = k} ∏_{p ∈ T} p^{−s}` |
| `eulerDet_cycle_expansion` | the cycle expansion for every `S`, `s`, `N` (from `charpolyRev_logDeriv`) |
| `eulerDet_newton` | Newton's identities between the Grassmann terms and the loop sums, for every `S` and `s` |
| `hasSum_pow_mul_cos` | the Poisson series: `Σ_{k ≥ 1} r^k cos(kθ) = (r cos θ − r²)/(1 − 2r cos θ + r²)`, `0 ≤ r < 1` |
| **`Ex_loops`** | at every level `x` and every `τ`: `Ex x τ = archKernel τ − 2 Σ_{k ≥ 1} Σ_{p ≤ x} log p · p^{−k/2} cos(k τ log p)` |
| `loopKernel`, `Ex_eq_archKernel_sub_loopKernel` | the loop kernel of a level, and `Ex x τ = archKernel τ − 2 · loopKernel x τ` |
| **`pfLevel_of_loop_completion`**, **`riemannHypothesis_of_loop_completions`** | the sealed certificate doors (`pfLevel_of_magicP`, `riemannHypothesis_of_magicP`) with the prime side written as loops: if at every level `x > 2` the kernel `archKernel − 2 · loopKernel x` becomes nonnegative after adding frequencies beyond `log x` and a multiple of the photon kernel, the Riemann hypothesis holds |

Wired: the last row is a door onto Mathlib's `RiemannHypothesis` through the sealed `riemannHypothesis_of_magicP`; its open
input is the one the level-certificate route already names (a completion at every level), now stated on loops.

So the three statements of one shape are one statement. The sealed level kernel `Ex x` is the archimedean kernel minus
the loops of `det(1 − W)` over the primes up to the level: the loop of `k` turns around `p` has length `k log p`, weight
`log p · p^{−k/2}`, and enters as one cosine at its length. The sealed `Kx` (the level's exact kernel) is by its
definition the same sum kept to the loops with `p^k ≤ x`; that restatement is not in Lean here.

Not joined: the sealed `RH.Thesis.FrobeniusTrace` identities (the `2 × 2` Frobenius at each prime, with coefficients in
the Hecke ring) are not derived from `charpolyRev_logDeriv`; `primeDiag` is the rank-one-per-prime case (`ζ`), not the
rank-two one.

## What it does not say
## What it does not say

* The exponential form `ζ = exp(Σ N_k u^k/k)` (a power series in characteristic zero, or an analytic statement for small
  `|u|`) is not stated; nor the Euler product over primitive cycles.
* The two integrals of the Kazakov–Migdal model (Gaussian over the scalars, Haar over the links) are still not built, so
  the Wilson loops here are for fixed links, not averaged.
* No Brandt graph is built as a `Graph`. Nothing here bears on `widen_core_ge_three`.
* The reading that prompted it (a Wilson loop as the trace of a rotation, `2 cos` per plane; `compute/receipts/2026-11-15_slot_rule`)
  is not in Lean: `trace_prod_ofFn` is the general statement, with no rotation in it.
