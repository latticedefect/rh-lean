# cand_theta — proposal (registered 2026-10-30, before any computation)

Tom: a "definite double" for Weil's window form: vectors `V_x(g)` in a Hilbert space with `W_x(g) = ‖V_x g‖²`, built from
lattice/arithmetic data only, no zeros. RH ⟺ `W_x ≥ 0` for all x. This run tests whether two arithmetic constructions
already in the repository can be that double at three levels, against a control that must fail.

## Setting (frozen; harness copied from `compute/sage/ground_state/edge_scan.py`)
* Levels `x ∈ {2.99, 7.39, 20.09}`, `a = ln(x)/2`, window `g` even, supported on `|w| ≤ a`.
* Basis `Φ_j = (1−u²)⁴ P^{(8,8)}_{2j}(u)`, `u = w/a`, `j < J = 14`, normalised so the window Gram is the identity
  (checked in the run). Matrices on this basis: `W = A + B`, `A` = archimedean kernel `k(τ) = Re ψ(¼+iτ/2) − log π` plus the
  pole term `2 M₀M₀ᵀ` (`M₀ = 2∫ Φ cosh(w/2)`), `B = −(2/π) ∫ ĝ² Σ_{n<x} Λ(n)n^{-1/2} cos(τ log n) dτ`; `τ ∈ [0, 300]`,
  Gauss–Legendre 2400 (w) and 60 per unit (τ). This is exactly the edge_scan W at `λ = 1`.
* Candidate Gram `G = VᵀV` on the same basis (PSD by construction). Sample points for every candidate: `s_n = ½ log n`
  (`n ≤ x` ⟺ `s_n ≤ a` = the support of g; the plain `s_n = log n` would leave only `n ≤ √x`, i.e. for `x = 2.99` the single
  point `n = 1`; its rank is recorded as a degeneracy check, not as the registered candidate).
  Why `½ log n`: the prime side of `W` is `(g*g)(log n)`, and the diagonal of the convolution is the square of the sample at
  the midpoint `½ log n`; the windows' support doubles under `g*g` exactly to `log x`.

## Candidates
**T1, E8 theta.** `Z_E8(s) = Σ 240σ₃(n) n^{-s} = 240 ζ(s)ζ(s−3)`, centre `s = 2`. Map `(V g)_n = u_n g(s_n)`, `1 ≤ n ≤ x`.
Derivation of the weights. Explicit formula of the product: `−Z'/Z(s) = Σ Λ(n)(1 + n³) n^{-s}`, so the theta's prime side is
ζ's times `(1 + n³)`; the weight that cancels it and restores ζ's `2Λ(n)n^{-1/2}` (the coefficient in `B`) is
`1/(1 + n³)`, applied to the E8 shell amplitude `σ₃(n)` (shells `240σ₃(n)`, theta normalised by 240):
  * T1-B (registered primary, "prime-matched"): `u_n² = 2 σ₃(n) Λ(n) / (√n (1 + n³))`; at a prime p this is `2Λ(p)/√p`
    exactly (ζ's prime-side magnitude), at prime powers it carries the true shell ratio `σ₃(p^k)/(1+p^{3k})`.
  * T1-A (secondary, "shell-count"): the centred shell amplitude with no prime filter, `u_n² = 240 σ₃(n) n^{-2}`
    (`σ₃(n) n^{-3/2}` is the Ramanujan-normalised coefficient at centre 2; the `n^{-1/2}` is the sample measure of `B`).
Stated limitation, registered with the candidate: any `V` of sampled form gives `G = Σ_n u_n² Φ(s_n)Φ(s_n)ᵀ`, positive on each
prime, while `B` has the opposite sign and is bilinear (`g*g`), not a square of samples. The weighting can match
magnitudes of the prime side, not its sign nor its structure.

**T2, Brandt vectors.** `q ∈ {167, 1009}`, `h = 15, 85` classes. Sage `BrandtModule(q).hecke_matrix(n)` for `1 ≤ n ≤ x`
(`q ∤ n`). Eichler metric `M = diag(m_i)` with `m_i` the Eichler weights, taken as the metric in which every `T_n` is
self-adjoint (the run asserts `M T_n = T_nᵀ M` and fixes the row/column convention by that test). `η` = Eisenstein ("photon")
vector (`T_p η = (p+1) η`); `e` = M-orthogonal projection of class-0 basis vector onto `η^⊥`, normalised `⟨e,e⟩_M = 6`
(the "mass 6 cusp vector" of `RH.BrandtTower.exists_level_full`). Map `V g = Σ_n c_g(n) T_n e`, `c_g(n) = n^{-1/2} g(s_n)`;
`G_{ij} = c_iᵀ K c_j`, `K_{nm} = ⟨T_n e, T_m e⟩_M`. Primary: that `e`. Variants: `e` from class bases 1, 2, 3 and three
seeded random cusp vectors; spread of residuals recorded.

**T3, control.** `G = R`, `R = XXᵀ`, `X` a `J × J` standard Gaussian, scaled to `trace(R) = trace(W)`; 20 seeds (0..19);
medians reported. Must fail the zero test.

## Measures (per candidate, per level)
1. `s = ⟨W,G⟩/⟨G,G⟩` (Frobenius), `r = ‖W − sG‖_F / ‖W‖_F`; also `r₊` with `s` clamped to `≥ 0` (wrong sign ⇒ `r₊ = 1`).
2. Inertia of `G` (counts of eigenvalues `> tol`, `|·| ≤ tol`, `< −tol`, `tol = 1e−10 · λ_max`) and of `W − sG`; `λ_min(W)`.
3. Ground state of `G` (lowest eigenvector, coefficients `c` in the Φ basis; Gram = I), real zeros of `ĝ(τ) = Σ c_j Ĝ_j(τ)`
   on `(0.01, 40]` step `0.005` by sign changes with bisection; distance from the nearest zero to
   `γ₁ = 14.134725, γ₂ = 21.022040, γ₃ = 25.010858`. A nullity `> 1` is flagged "degenerate" (eigenvector then arbitrary
   in the null space; it is reported as is, not optimised).
4. Positive control T0 (harness check): the same zero test on the ground state of `W` itself.

## Registered predictions
POS for a candidate: `r < 1e−2` at all three levels AND ground-state zero within 0.1 of `γ₁` and of `γ₂` (at every level
where the window resolves them; the T0 control states which levels those are).
NEG: `r > 0.3` at any level, or no zero within 1 of `γ₁` at any level. MIXED otherwise.
Verdict for T2 is the worse of the two q. Cap ~60 min; `RESULTS.md` first line `VERDICT: …`; a NEG goes to
`LIVE_PROOF.md` §8 the same day.

## My own expectation (written before the run)
All three NEG, T1 and T2 with `r` of order 0.5–1.0, not close to the 0.3 line. Reasons: (i) `W`'s archimedean part is a
full-rank continuum kernel (`k(τ) ~ log τ`) while `G` has rank `≤ min(#n ≤ x, #classes, J)`; at `x = 2.99` that is `≤ 2` for
T1 and T2 (n ∈ {1, 2}); (ii) the sign mismatch of the prime side (positive squares versus `−2Λ(n)/√n`); (iii) the
ground state of a low-rank `G` is a degenerate null vector, with no reason to have Fourier zeros at the ζ zeros. T3: `r`
near 1, median zero distance to `γ₁` of order 1. The one thing I do not predict is T2 at `x = 20.09`, where
`n ≤ 20 > J`: `G` can reach full rank, and its fit to `W` is then the real question.
