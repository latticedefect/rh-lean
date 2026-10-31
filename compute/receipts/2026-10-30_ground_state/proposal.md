# ground_state — proposal (registered 2026-10-30, before any computation)

Tom: "be creative and look for the hidden connections and the proof path". Hypothesis (Connes–Consani–Moscovici,
prolate wave operators, 2023–24): the ground state of Weil's quadratic form restricted to a window `|w| ≤ a`
(`a = log(x)/2`) has a Fourier transform whose real zeros approximate the zeros `γ_k` of ζ, better as the window grows.
Our band pencil (receipts band_sweep, rung_x2) is exactly that form in the even-Legendre (prolate-limit) basis, with
`λ_min` collapsing from `0.06` (x₀ = 1.5) to `1e−3` (1.99) to `2.5e−8` (2.99). If the near-null vector carries the zeros,
the levels' ground states are a concrete candidate for the operator of the sealed HSP door.

## Method
Same pencil as `band_sweep.py` (`M`, `G` in the even-Legendre basis, mpmath 40 digits, Gauss–Legendre degree 40;
`m(τ) = archKernel τ − 2·D_x(τ)`, `μ = archKernel T − 2·combMass x₀`). Ground state: the eigenvector `v` of
`G^{−1/2} M G^{−1/2}` for `λ_min`; coefficients `c = G^{−1/2} v`; `ĝ(τ) = Σ_i c_i ĉ_i(τ)`, `ĉ_i(τ) = 2a(−1)^i j_{2i}(aτ)`.
Real zeros of `ĝ` on `[0, 60]` by sign changes on a step-0.01 grid, refined by bisection to 1e−10. Settings:
`(x₀, T, J) = (1.5, 15, 8), (1.99, 20, 12), (2.99, 45, 45)`, and (2.99, 45, J) for J = 20, 30 (stability in J). Also the
second eigenvector at 2.99 (control: should not track the γ_k as well). Compare with
`γ = 14.134725, 21.022040, 25.010858, 30.424876, 32.935062, 37.586178, 40.918719, 43.327073, 48.005151, 49.773832`.

## Registered predictions
P1 (POS): at `x₀ = 2.99` the ground state's first real zero lies within `0.5` of `γ₁ = 14.1347`, and the match to the
first zeros improves from 1.5 → 1.99 → 2.99 (distance of the nearest ĝ-zero to γ₁ decreasing). NEG: no ĝ-zero within
`2` of `γ₁` at 2.99, or no improvement with `x₀`. MIXED otherwise.
P2 (control): the second eigenvector at 2.99 matches γ₁ worse than the ground state.
Cap 30 min; verdict in RESULTS.md; §8 entry if NEG.
