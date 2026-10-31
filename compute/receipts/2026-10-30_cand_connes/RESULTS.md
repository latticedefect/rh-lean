VERDICT: MIXED. Connes's semilocal Sonin compression gives a zero-free double that is positive by construction, but it is not `W_x`. At the one level we fully resolved (x = 2.99), the best relative residual `‖G_cand − W‖_F/‖W‖_F` is 3.8e−2, at Λ = 1. It is 0.19–0.38 at the other cutoffs that pass the checks. That rules out POS: it is far above 1e−3. NEG is not established. At x = 7.39 and 20.09 the exact prolate sum fails its own positivity checks, so those residuals are indicative only: about 0.08–0.09 and 0.19 at Λ = 1, and ≥ 0.19 at every other Λ. The semiclassical model gives 0.12 and 0.19 at Λ = 1, and agrees with the exact numbers to within 0.04 wherever the exact numbers pass their checks. The obstruction is structural and stated below.

# cand_connes — RESULTS

## What was implemented (no zero of ζ used)
Space: the unramified part of `L²(X_S)`, with S = {∞} ∪ {p < x}. Through Mellin on the module u it is `L²(ℝ₊^*)`.
- Windows act as `U(g)` = multiplication by `ĝ(t)`.
- Cutoff: `P_Λ = 1_{u≤Λ}`.
- Semilocal Fourier transform: `(F_Sξ)~(1−z) = Π_{v∈S} [L_v(1−z)/L_v(z)] ξ̃(z)`, from Tate's local factors.
- Phase: `Θ_S' = k − 2Σ_{p∈S,m} log p · p^{−m/2} cos(mt log p)`, so `W_x = (1/π)∫₀^∞ ĝ_iĝ_j Θ_S' + 2M₀M₀ᵀ` on windows. The model's version of this matches the harness to 2.8e−3, 7.2e−4 and 1.4e−3 relative; the gap is truncation of the t-integral at T = 300.
- Candidate: `V_x g = S_Λ U(g)^*`, where `S_Λ = 1 − P_Λ ∨ P̂_Λ` is the Sonin projection (CC20 §4), so `‖V_x g‖² = Tr(U(g) S_Λ U(g)^*)`.
- Exact reduction (proposal): `G_cand = (1/π)∫₀^∞ ĝ_iĝ_j σ(t) dt` with `σ = Θ_S' − 2 log Λ + h`. Here `h` is a prolate sum over the eigenpairs of `C = P F_S^{−1} P`, and `σ(t)` = 2π × the diagonal of `S_Λ`. Hence `σ ≥ 0` and `G_cand ⪰ 0` are hard checks.
- Residual: `R = G_cand − W = (1/π)∫ĝ_iĝ_j (σ − Θ_S') dt − 2M₀M₀ᵀ`.

## Validations
- **V0.** At S = {∞}, `C` agrees with direct quadrature of the kernel `2cos(2πxy)` on `[0, Λ]²` to 3.8e−7 (Λ = 1) and 3.1e−7 (Λ = e^{1/2}).
- **V1** (Connes–Consani, S = {∞}, Λ = 1, a = log 2/2, J = 50). σ ≥ 1e−8 everywhere. It is ≈ 0 for t < 2πΛ² and ≈ Θ' after, the semiclassical picture.
  - `G_cand ⪰ 0`.
  - `R ≤ 0` on {M₀ = 0, ĝ(0) = 0}: λ_max = 2e−18. This is consistent with their Thm 1, `W_∞ ≥ Tr(ϑ(g)Sϑ(g)^*)`.
  - **Not reproduced:** their need for `c > 13` in `W ≥ Tr − c|ĝ(0)|²`. In this 50-dimensional smooth-window span `R ≤ 0` already holds on {M₀ = 0} (c_min = 0). Their extremal direction is presumably outside this span. This was not resolved within the cap.
- **V2.** The hat basis used for the levels agrees with the Legendre basis at S = {∞}: E to 1.2e−6, μ to 1e−9.
- **V2b.** A "stable" leakage formula (pass 2) failed against the Legendre result (0.8) and was discarded.

## Residuals (relative Frobenius; ✓ = σ ≥ −1e−3 and G_cand ⪰ 0, i.e. the exact computation is trustworthy)
| x (S) | log Λ = −0.5 | −0.25 | 0 | +0.25 | +0.5 |
|---|---|---|---|---|---|
| 2.99 ({2}) | 0.379 ✓ (sc 0.344) | 0.187 ✓ (sc 0.177) | **0.0383 ✓** (sc 0.029) | 0.208 ✗ (sc 0.155) | 0.396 ✗ (sc 0.309) |
| 7.39 ({2,3,5,7}) | 0.376 ✗ (sc 0.390) | 0.191 ✗ (sc 0.237) | 0.090 ✗; 0.082 with r ≤ 64 (sc 0.118) | 0.254 ✗ (sc 0.140) | 0.445 ✗ (sc 0.259) |
| 20.09 (p ≤ 19) | 0.376 ✗ (sc 0.427) | 0.224 ✗ (sc 0.295) | 0.193 ✗ (sc 0.193) | 0.338 ✗ (sc 0.164) | 0.541 ✗ (sc 0.222) |

"sc" is the semiclassical residual: σ replaced by `(Θ_S' − 2 log Λ)₊`.

Convergence tests at x = 7.39, Λ = 1:
- T = 3000 instead of 1200: identical, so the failure is not t-truncation.
- Basis reach r ≤ 64 instead of 32: the residual moves 0.090 → 0.082 and `G_cand` becomes ⪰ 0 (λ_min 1.4e−8), but σ_min is still −4.1. So this level is not converged.

## Eigenvalues and ground state (x = 2.99, the resolved row)
Lowest generalised eigenvalues of `(W, Gram)`: −8.9e−12, 1.1e−11, 1.8e−9, 3.2e−8, 7.6e−8. The ground-state zeros of `W` are 14.13473, 21.02286, 25.02171.

| log Λ | lowest eigenvalues of (G_cand, Gram) | first zeros of ĝ_ground | distance to γ₁, γ₂, γ₃ |
|---|---|---|---|
| 0 | 1.0e−12, 4.2e−11, 2.6e−9, 5.6e−8, 2.2e−6 | 10.30, 13.99, 17.85, 22.59, 27.54 | 0.147, 1.57, 2.42 |
| −0.25 | 7.3e−3, 0.154, 0.5, 0.5 | 9.60, 13.83, 19.34, 24.07 | 0.31, 1.68, 0.94 |
| −0.5 | 7.7e−2, 0.76, 1.0, 1.0 | 7.04, 13.06, 18.35, 23.61 | 1.08, 2.59, 1.40 |

At Λ = 1 the candidate is near-null exactly as `W` is: its four lowest eigenvalues match `W`'s to within a factor 1.5. But its ground state does not carry the zeros. There is a spurious zero at 10.30, γ₁ is missed by 0.15 (versus 2e−5 for `W`), and γ₂ and γ₃ are missed by more than 1.5. The near-null space comes from `σ ≈ 0` for t ≲ 12, not from the zeros. For Λ < 1 the eigenvalues sit at `−2 log Λ` (e.g. 0.5, 1.0): the full-rank mismatch.

## Obstruction (why no Λ, S can make it exact)
1. **Positive density versus a phase derivative.** `G_cand` is a diagonal form in t with a density `σ ≥ 0`. `W` is the same form with density `Θ_S'` plus the rank-one pole term. `Θ_S'` is very negative at low t: `Θ_S'(0)` = −8.7 ({2}), −16.7 (p ≤ 7), −24.3 (p ≤ 19). It also dips below 0 near the prime-aligned t, e.g. t = 2π/log 2.
   - Semiclassically `σ ≈ (Θ_S' − 2 log Λ)₊`, so `R ≈ (1/π)∫ĝĝ[(2 log Λ − Θ_S')₊ − 2 log Λ] − 2M₀M₀ᵀ`. The Sonin compression clips the negative part of the phase derivative; it does not produce the pole term.
   - `W = G_cand + [2M₀M₀ᵀ − (1/π)∫ĝĝ(σ − Θ_S')]`. RH at level x is the positivity of `W`, i.e. of the Sonin double plus a bracket that is not of definite sign. That bracket is the semilocal form of Connes–Consani's correction `∫fε`, and of their `c|ĝ(0)|²`.
   - Equality would require `σ − Θ_S'` to act on every window product like the pole functional `2ĝ(i/2)²`. The data refuse this: 3.8e−2 at the best cutoff of the resolved level.
2. **Cutoff mismatch.** For Λ ≠ 1, `σ − Θ_S' → −2 log Λ` at high t, a full-rank `−2 log Λ · Gram` mismatch. This gives residuals ≥ 0.19 at every level for |log Λ| ≥ 0.25 (exact and semiclassical agree where trustworthy).
3. **Numerics, and the growth of the problem.** The overlap region `P ∧ P̂` has depth `2 log Λ − Θ_S'(0) ≈ 2Σ_{p∈S} log p/(√p − 1)`, which grows with x. Its eigenfunctions are log-periodic down to `u ~ Λe^{−25}`, with polynomial-in-r tails of degree #S. The near-degenerate states (`1 − λ` down to 1e−11) make the exact prolate sum ill-conditioned for |S| ≥ 4 or Λ > 1. This was resolved only for S = {2}, Λ ≤ 1. A provably converged semilocal computation needs a basis carrying the S-unit log-periodicity; not attempted within the cap.

## Lean
None written (the verdict is not POS). For the record, `zeta_ne_zero_of_definite_double` does not exist in this repository.
