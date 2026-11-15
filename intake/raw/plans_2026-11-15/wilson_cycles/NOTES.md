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
  ring, no eigenvalues). It is not applied to `B₂(167)` or to the thesis's list function here.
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
* Not found anywhere: the expansion over closed paths with matrices on the links, Jacobi's formula, Newton's identities
  for a general matrix. Searched: every intake Lean file for Ihara, non-backtracking, closed walk, walk count, Wilson
  loop, cycle expansion, plaquette; the frozen statements by name. Read: the headers of the three thesis files above.
  Not read: the other Brandt framework files that match, the thesis chapters and Sage scripts.

## What it does not say

* The exponential form `ζ = exp(Σ N_k u^k/k)` (a power series in characteristic zero, or an analytic statement for small
  `|u|`) is not stated; nor the Euler product over primitive cycles.
* The two integrals of the Kazakov–Migdal model (Gaussian over the scalars, Haar over the links) are still not built, so
  the Wilson loops here are for fixed links, not averaged.
* No Brandt graph is built as a `Graph`. Nothing here bears on `widen_core_ge_three`.
* The reading that prompted it (a Wilson loop as the trace of a rotation, `2 cos` per plane; `compute/receipts/2026-11-15_slot_rule`)
  is not in Lean: `trace_prod_ofFn` is the general statement, with no rotation in it.
