# prime_weight — RESULTS

VERDICT: POS — positivity at level 2.99 is razor-thin in the prime coefficient, and ζ's arithmetic weight sits at its
edge. With the prime-2 weight scaled by `λ`, the window form is positive only for `λ ∈ (0.99856, ≈ 1.0000013)`:
`λ_min = −0.075 (λ = 0), −2.1e−4 (0.99), +4.0e−6 (0.999), +1.7e−6 (0.9999), +2.49e−8 (1), −2.0e−6 (1.0001), −3.9e−3
(1.01), −0.24 (1.5)`. The lower crossing (registered bisection on the 0.01 grid) is `λ* = 0.998560`; the upper crossing is
bracketed in `[1, 1.0001]` and, from `dλ_min/dλ = −0.01852` at 1, lies at `λ ≈ 1 + 1.34e−6`. P1 POS (the nearest crossing
is `1.3e−6` from the arithmetic value; the registered bisection reported the lower one, `1.4e−3` away — both recorded).
P2 POS: the ground state's zeros sit on γ₁ only at `λ = 1` (`|z − γ₁| = 2.2e−5`); at `λ = 0.99`: `0.011`, at `λ = 1.01`:
`0.0067` plus a spurious low zero at `4.72`.

## Reading
* The arithmetic value of the prime coefficient is not generic: the window form at `x = 2.99` is positive on an interval
  of width `≈ 1.4e−3` in `λ`, and `λ = 1` lies `1.3e−6` below its upper end. Every other weight either loses positivity
  or stops locating the zeros. The near-null eigenvalue `2.5e−8` is the explicit formula at work: with `λ = 1` the form
  is `Σ_ρ |ĝ(γ_ρ)|²` and the ground state nulls the first zeros; any other `λ` is a function without an Euler product
  and without that structure.
* For the path: this is the Euler product's role made measurable. The open mechanism (LIVE_PROOF §0.0) is that the true
  coefficients keep `λ_min(x)` on the right side of an edge they sit on to `1e−6` at the first level past a prime.
* Not done: the same scan at other levels (does `λ = 1` sit at the edge at every `x`, and how does the edge move?), and
  the Davenport–Heilbronn control (window ≈ 20× wider).
