# parity_gap — proposal (registered 2026-11-01 08:30 EST, before any high-precision run)

Tom: "attack it". Question: on the windows `[−a, a]`, `a = ½ log x`, is the ground state of ζ's Weil form even and
simple (Connes's "simple even ground state"), do the two parity sectors interlace, and where does the margin come from?

## Disclosure (what was seen before this proposal)
An exploratory double-precision run was done **before** this proposal: `data/exploratory_double.py` (script, copied
verbatim) and `data/exploratory_double.json` (its output). Same form and basis as below; t-space trapezoid on
`s = at ∈ [0, 600]`, J = 10 and 14 per sector, x = 1.05 … 6. It showed: ground state even and simple, strict interlacing
even₀ < odd₀ < even₁ < odd₁ for x = 1.05 … 4.5; odd₀/even₀ growing 1.7 → ≈ 1000; J = 10 vs 14 agreeing to ≈ 10–20 %
up to x ≈ 3.5 (so only qualitatively converged; at 2.99 J = 14 gives even₀ = 7.9e−8 against 2.49e−8 at J = 20–45 in
`2026-10-30_ground_state`), and broken at x = 6 (below double precision: odd₀ < even₀ there is numerical noise).
The predictions below were therefore shaped by having seen those numbers for x ≤ 4.5; x ∈ (4.5, 10] is unseen.

## Form
`W(g) = pole(g) + (1/π)∫₀^∞ |ĝ(t)|² m(t) dt`, `m(t) = Re ψ(¼ + it/2) − log π − 2 Σ_{n≤x} Λ(n) n^{−½} cos(t log n)`,
`ĝ(t) = ∫ g(w) e^{itw} dw`; `pole = 2M² − 2S²`, `M = ∫ g cosh(w/2)`, `S = ∫ g sinh(w/2)`. The form commutes with
`w ↦ −w`, so it splits into an even block (pole `+2|M⟩⟨M|`) and an odd block (pole `−2|S⟩⟨S|`). Generalised
eigenvalues against the L² Gram matrix. Basis `(1 − (w/a)²)² P_n(w/a)`, n = 0, 2, … (even) and 1, 3, … (odd), J per
sector. `A₀` = the form without its pole term (archimedean + primes).

## Method (and one deviation from the brief, stated before the run)
The brief suggested t-space: ĝ as spherical-Bessel sums, panelled Gauss in `s = at` plus an asymptotic tail. Instead the
archimedean part is computed **exactly in w-space**, which leaves no tail at all: with `f = g ⋆ g` (autocorrelation,
supported in `[−2a, 2a]`, a polynomial in `y` on `[0, 2a]` for this basis) and the integral representation
`ψ(z) = −γ + ∫₀^∞ (e^{−t} − e^{−zt})/(1 − e^{−t}) dt`,
`(1/π)∫₀^∞ |ĝ|²(Re ψ(¼+it/2) − log π) dt = −(γ + log π + log(1 − e^{−4a})) f(0) + 2∫₀^{2a} (f(0)e^{−2y} − e^{−y/2} f(y))/(1 − e^{−2y}) dy`,
and the primes give `−2 Σ_{n≤x} Λ(n) n^{−½} f(log n)`. The integrand on `[0, 2a]` is analytic (removable point at 0,
nearest singularity at `y = iπ`), so Gauss–Legendre converges geometrically; the autocorrelation polynomials are
computed exactly over ℚ, independent of x. The w-space formula is cross-checked against the exploratory t-space numbers
at J = 10, 14 (same basis; agreement to the exploratory run's own accuracy is the check). Code validation at low
precision against those numbers happens before the high-precision runs and is not a result.

## Registered predictions
- **P1** For every x on the grid up to 10: ground state even and simple (even₀ < odd₀ and even₀ < even₁), and the
  interlacing even₀ < odd₀ < even₁ < odd₁ holds.
- **P2** (rank-one decomposition) Record A₀'s per-sector ground states, the even gain `λ_e0(A) − λ_e0(A₀)` from
  `+2|M⟩⟨M|` and the odd loss `λ_o0(A₀) − λ_o0(A)` from `−2|S⟩⟨S|`. Perron–Frobenius prediction: A₀'s off-diagonal kernel
  is negative (`−e^{−y/2}/(1−e^{−2y})` and the prime shifts), so A₀'s ground state is even, simple, and of one sign as a
  function of w (tested as: `Σ c_n P_n(u)` has no sign change on `[−1, 1]`, dense grid of 4001 points).
- **P3** Measure the margin `λ_o0(A) − λ_e0(A)` against the rank-one shifts (gain, loss, `λ_o0(A₀) − λ_e0(A₀)`).
- **Refuting outcomes:** an odd ground state; a degenerate ground state; broken interlacing; an A₀ ground state that
  changes sign — at any converged grid point.
- **Convergence criterion:** a number counts only where two basis sizes (J = 20 and 30 per sector; 40 where time allows)
  and two precisions (mp.dps = 100 and 150) agree; eigenvalues to 3 significant digits, and an ordering or sign decision
  only when the gap exceeds 10× the largest disagreement. Points failing this are reported as unconverged, not counted.
- **Verdict rule:** POS if P1 and P2's sign/parity test hold at every converged point and the converged range reaches
  x = 10; NEG if any refuting outcome occurs at a converged point; MIXED if no refutation but the converged range stops
  short of 10.

## Grid and cap
x ∈ {1.05, 1.5, 1.99, 2, 2.01, 2.5, 2.99, 3, 3.01, 3.5, 3.99, 4, 4.01, 4.5, 4.99, 5, 5.01, 6, 6.99, 7, 7.01, 7.5, 7.99,
8, 8.01, 8.5, 8.99, 9, 9.01, 9.5, 10} (both sides of 2, 3, 4, 5, 7, 8, 9). `sage -python`, mpmath. Cap ≈ 2 h wall.
NODES: none edited (bears on the Weil-positivity / HSP door as context only).

## Addendum P4 (registered 2026-11-01, after the main run and its commit 7e358a84, before computing any of P4)
Coordinator's request (relayed during the run): extra recorded quantities, **not new predictions**. Computed from the same
matrices (same script, a separate `extras` stage; the main eigenvalues are recomputed there and must match
`data/parity_gap.jsonl` exactly), for every x, J ∈ {20, 30, 40}, dps ∈ {100, 150}. In the G-metric: generalised
eigenpairs A₀φₖ = μₖGφₖ, φₖᵀGφₖ = 1; c = the cosh(w/2) moment vector (cᵢ = ∫ basisᵢ · cosh(w/2)), s = the sinh one.
- (a) even μ₀(A₀), μ₁(A₀) with signs; odd μ₀(A₀).
- (b) R₊ = cᵀA₀⁻¹c = Σ (cᵀφₖ)²/μₖ (even), R₋ = sᵀA₀⁻¹s (odd); overlap cᵀφ₀ and its cosine cᵀφ₀ / √(cᵀG⁻¹c).
- (c) Weinstein–Aronszajn: predicted [min of A₀ on {x : cᵀx = 0} ≥ 0] ⟺ [μ₁ ≥ 0 and (μ₀ ≥ 0 or R₊ ≤ 0)], compared with the
  directly computed constrained minimum (generalised eigenproblem on a basis of the hyperplane cᵀx = 0).
- (d) secular functions F₊(λ) = 1 + 2 Σ (cᵀφₖ)²/(μₖ − λ), F₋(λ) = 1 − 2 Σ (sᵀφₖ)²/(μₖ − λ) (odd φₖ); first zeros by
  bisection (F₊ on (μ₀, μ₁), F₋ below μ₀), compared with even₀(A), odd₀(A).
Results in RESULTS.md as their own table; same convergence bookkeeping (J 30 → 40, dps 100 → 150).

## Addendum P5 (registered 2026-11-01 ~08:45 EST, before computing any P4 data or any plain-Legendre number)
Coordinator (relayed; "Tom doesn't want stops for it"): rerun the whole grid with the **plain Legendre basis Pₙ(w/a)**
(no edge factor), same code, same exact w-space archimedean term, same convergence criterion (J = 30 vs 40 at dps 150 and
dps 100 vs 150 at J = 40; 3 significant digits on every tracked quantity; ordering decisions at 10× the largest
disagreement), same grid, J ∈ {20, 30, 40}, dps ∈ {100, 150}, N = 200. P1–P3 are tested on it as registered above, and
its verdict line follows the same rule. The P4 quantities are computed on both bases, extended by:
- A₀'s inertia: number of negative μₖ(A₀) in each sector; 1 + 2R₊ (and 1 − 2R₋);
- determinant lemma: det(A) = det(A₀)(1 + 2R₊), so when A₀'s even block has exactly one negative eigenvalue,
  even-sector positivity (even₀(A) ≥ 0) ⟺ 1 + 2R₊ ≤ 0; checked against the computed even₀(A).
Disclosure: before this addendum, the P4 code was smoke-tested at J = 10, dps 40 on x = 1.5 and 4.5 (edge basis) only.
The plain-Legendre polynomials are a new `polys ... legendre` cache; nothing else changes in the computation.
