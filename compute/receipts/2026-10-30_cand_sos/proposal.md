# cand_sos — proposal (registered 2026-10-30, before any computation)

Question (Tom's brief): is Weil's window form `W_x` on even windows `g`, `supp g ⊂ [−a, a]`, `x = e^{2a}`, a non-negative
combination of explicit PSD arithmetic atoms (a candidate `V_x` with `W_x = ‖V_x g‖²`, the Lean door
`zeta_ne_zero_of_definite_double`)? Brute-force NNLS in the matrix representation, no SDP.

## Setting (exact-matrix harness, unchanged)
Window basis `φ_j = (1−u²)⁴ P^{(8,8)}_{2j}(u)`, `u = w/a`, unit L² norm (Gram = I to rounding); `Ĝ_j(τ) = ∫ φ_j cos(wτ)dw`,
`τ ∈ [0, 300]` (Gauss–Legendre, as `compute/sage/ground_state/edge_scan.py` and `dh_window.py`, copied, not edited). For a
multiplier `μ(τ)`, `Q[μ] = (1/π)∫ Ĝ Ĝᵀ μ dτ`. Target: `W = Q[k − 2·prime] + 2 M₀M₀ᵀ`, `prime = Σ_{n<x} Λ(n)n^{−1/2}cos(τ log n)`,
`k(τ) = Re ψ(¼ + iτ/2) − log π` (ζ); DH: `k = log(5/π) + Re ψ(¾ + iτ/2)`, `Λ_DH` from `b(n)` as in `dh_window.py`, no pole.
Note `Q[1 − cos uτ] = G − A(u)` where `A(u)_{ij} = ⟨φ_i, τ_u φ_j⟩`, and `A(u) = 0` for `u > 2a`, so `G` (the Gram,
`‖g‖²`) is itself an atom (the Lévy atom at `u > 2a`).

## Atoms (all PSD)
* P: pole `2M₀M₀ᵀ` (coefficient free ≥ 0; the arithmetic value is 1).
* L−: `Q[1 − cos uτ]` (= `½‖τ_u g − g‖²` up to the harness normalisation), `u_k = 2a·k/400, k = 1..400`; L+: `Q[1 + cos uτ]`
  on the same grid; Gram `G = Q[1]`.
* N∓: prime atoms `Q[1 ∓ cos(τ log n)]`, `2 ≤ n < x` (every integer, not only prime powers).
* M∓: mixed atoms `‖τ_{log m} g ∓ τ_{log n} g‖²`, i.e. `2Q[1 ∓ cos(τ log(m/n))]`, `1 ≤ n < m < x`.
Fits (columns scaled to unit Frobenius norm, `scipy.optimize.nnls`, symmetric upper-triangle vectorisation with √2 on the
off-diagonal): FULL (all families), NOPLUS (drop L+, N+, M+; keep G, P), NOPOLE (FULL without P), A-ONLY (target
`Q[k] + 2M₀M₀ᵀ`, no prime part: does the archimedean + pole piece alone sit in the cone, i.e. is the `k(0)` deficit absorbable?).
Measure: relative residual `‖W − Σ c_k Q_k‖_F / ‖W‖_F`; also `λ_min(W)` (Gram = I) and the cone coefficients on raw atoms.
Levels: ζ at `x = 2.99` (`a = 0.5476366937`), `7.39` (`a = 1`), `20.09` (`a = 1.5`); `J = 20` and `J = 40 + 30a` (edge_scan's J).
Cap 60 min.

## Controls (S2)
* DH at `a = 2` (`x ≈ 54.6`, `J = 100`; `λ_min = −0.70` by the dh_window receipt): same atoms (pole atom included as a free
  generosity, and a NOPOLE run). Any cone element is PSD, so DH must fail at least by its distance to the PSD cone; this is
  the registered control and it is partly trivial.
* ζ at `a = 2`, `J = 100`: for comparison.
* A discriminating control, not in the brief: the same ζ matrix `W` conjugated by a fixed random orthogonal `U`
  (`W' = U W Uᵀ`, seed 1): PSD with the identical spectrum, no arithmetic structure. If `W'` fits as well as `W`, the
  cone says nothing about arithmetic.

## Registered predictions
Verdict rule (the brief's): POS if ζ's relative residual < 1e−6 at all three levels and DH(a = 2) > 1e−3; NEG if ζ's residual
at `x = 20.09` is > 1e−2; MIXED otherwise (the J = 40 + 30a runs decide; J = 20 reported).
Expectation (stated before running): NEG. Reason from the edge_scan/dh_window receipts: from `x ≈ 4.5` on `W` has a large
near-null subspace (eigenvalues ~1e−14, the float floor) while every atom with positive coefficient is strictly positive on
every window except as `u → 0` (`G − A(u) ≈ u²‖g′‖²/2`). A cone element can only be near-null on that subspace if the
coefficients of all non-degenerate atoms are ≈ 0, so the fit must put almost all weight on `u → 0` atoms and the pole, and
cannot reproduce `W`'s O(1) spectrum there. I expect relative residual O(0.1–1) at 20.09, possibly already O(0.1) at 7.39,
and at 2.99 (one prime power, small window) a residual that is small but not 1e−6. I expect the random-conjugate control
to fail comparably or worse, so the cone does not single out arithmetic structure. The `k(0)` deficit (negative Gram
multiple) cannot be absorbed: `G − A(u) ≤ G` as forms, so non-negative combinations of Lévy atoms cannot supply `−|k(0)|·G`.
