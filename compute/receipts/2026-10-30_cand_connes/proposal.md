# cand_connes — proposal (registered 2026-10-30, before any computation)

Tom: test Connes's semilocal construction as a "definite double": a Hilbert space `H_x` and a linear map `V_x` on windows
with `W_x(g) = ‖V_x g‖²`, built without zeros. Window form (thesis `stability_iff_rh`): for even `g` on `|w| ≤ a`,
`a = log(x)/2`, `W_x(g) = (1/π)∫₀^∞ ĝ² k + 2M₀(g)² − 2Σ_{n<x} Λ(n)n^{−1/2}A_g(log n)`, `k(τ) = Re ψ(1/4 + iτ/2) − log π`.

## The construction (formula implemented; references)
[C99] A. Connes, *Trace formula in noncommutative geometry and the zeros of the Riemann zeta function*, Selecta Math.
5 (1999), §VII (semilocal adele class space `X_S = A_S/O_S^*`, cutoffs `P_Λ`, `P̂_Λ = F P_Λ F^{−1}`, semilocal trace
formula `Tr(R_Λ U(f)) = 2f(1) log Λ + Σ_{v∈S} ∫' f(u^{−1})/|1−u| d^*u + o(1)`, `R_Λ = P̂_Λ P_Λ`).
[CC20] A. Connes, C. Consani, *Weil positivity and trace formula, the archimedean place*, arXiv:2006.13771 (Selecta
2021): Sonin projection `S = 1 − (P_Λ ∨ P̂_Λ)` (functions vanishing with their Fourier transform on `[−Λ, Λ]`);
Thm 3 (= Thm 4.7): `Tr(ϑ(f)S) = W_∞(f) + ∫ f(ρ)ε(ρ) d^*ρ` (at `Λ = 1`, `S = {∞}`), `ε` a prolate sum; Thm 1:
`W_∞(g∗g^*) ≥ Tr(ϑ(g)Sϑ(g)^*)` for `supp g ⊂ [2^{−1/2}, 2^{1/2}]`, `ĝ(i/2) = ĝ(0) = 0`; (5): `W_∞ ≥ Tr − c|ĝ(0)|²`,
`13 < c < 17` on `ĝ(i/2) = 0`. CC20 say the same tools "make sense in the general semi-local case" (no formula given).

Semilocal model used (unramified part of `L²(X_S)`, `S = {∞} ∪ {p < x}`): via `E` and the Mellin transform on the
module `u = |x|`, `H = L²(ℝ₊^*)` with `ξ̃(z) = ∫₀^∞ ξ(u)u^{z−1}du` (unitary on `Re z = 1/2`). Windows act by
`U(g) = ∫ g(w)ϑ(e^w)dw`, `ϑ(λ)ξ(u) = λ^{1/2}ξ(λu)`, i.e. multiplication by `ĝ(t)` on `z = 1/2 + it`.
`P_Λ = 1_{u ≤ Λ}`. Semilocal Fourier transform from Tate's local functional equations:
`(F_S ξ)~(1−z) = γ_S(z) ξ̃(z)`, `γ_S = Π_{v∈S} L_v(1−z)/L_v(z)` (`L_∞ = π^{−z/2}Γ(z/2)`, `L_p = (1 − p^{−z})^{−1}`),
so `F_S = F_∞ ∘ A`, `A` the Mellin multiplier `Π_p γ_p(z)` (a norm-convergent combination of scalings `ϑ(p^m)`).
Phase: `γ_S(1/2 − it) = e^{iΘ_S(t)}`, `Θ_S' = k(t) − 2Σ_{p∈S, m≥1} log p · p^{−m/2} cos(mt log p)`, so on the windows
`W_x(g) = (1/2π)∫_ℝ ĝ² Θ_S' dt + 2M₀(g)²` exactly (prime powers `≥ x` do not meet `supp A_g ⊂ [−log x, log x]`).

Candidate double: `H_x = HS(L²(X_S))` (Hilbert–Schmidt operators), `V_x g = S_Λ U(g)^*`, so
`‖V_x g‖² = Tr(U(g) S_Λ U(g)^*) ≥ 0` (a trace of a projection compression: positive by construction, zero-free).
Computation (pair-of-projections decomposition, [C99] §II, [CC20] §4): `S = 1 − P − Q`, `Q` the projection on
`(1−P) Ran P̂`. Let `C = P F_S^{−1} P` on `L²[0, Λ]` (real symmetric; `P P̂ P = C²`), `Cψ_n = μ_nψ_n`, `λ_n = μ_n²`. Then
`Tr(U(f)S) = Tr(U(f)(1 − P − P̂)) + Σ_n [⟨φ_n|U(f)φ_n⟩ − ⟨χ_n|U(f)χ_n⟩]` (`φ_n = P̂ψ_n/μ_n`, `χ_n = (1−P)φ_n/‖·‖`), with
the spectral-shift identity `Tr(U(f)(1 − P − P̂)) = (1/2π)∫ f̂(t)(Θ_S'(t) − 2 log Λ) dt` (Hardy projections conjugated by
the unimodular multiplier; the identity behind [C99]'s formula). Hence, on windows `g_i`,
`G_cand = −2 log Λ · Gram + (W − 2M₀M₀ᵀ) + E_prol`, `E_prol[i,j] = Σ_n 2μ_n(K_n − μ_n B_n)[i,j]/(1 − μ_n²)`,
`B_n = (1/π)∫₀^∞ |ψ̃_n|² ĝ_iĝ_j dt`, `K_n = (1/π) Re∫₀^∞ e^{iΘ_S} conj(ψ̃_n)² ĝ_iĝ_j dt`,
`C_mn = (1/π) Re∫₀^∞ β_m β_n e^{−iΘ_S} dt`, `β_m(t)` = Mellin transform at `1/2 + it` of the orthonormal even Legendre
basis `√((4m+1)/Λ) P_{2m}(u/Λ)` on `[0, Λ]` (closed form `∫₀¹ x^μ P_ν = √π 2^{−μ−1}Γ(1+μ)/(Γ(1+μ/2−ν/2)Γ(3/2+μ/2+ν/2))`).
No zero of ζ enters anywhere. Residual `R = G_cand − W = −2 log Λ · Gram − 2M₀M₀ᵀ + E_prol`.

## Method
Windows, `W = A + B`, `Gram`, `M₀`, `ĝ` exactly as `compute/sage/ground_state/edge_scan.py` (copied):
`(1 − u²)⁴P^{(8,8)}_{2j}`, `J = 40 + 30a`, `T = 300`, float64. Levels `x ∈ {2.99, 7.39, 20.09}` (`a = 0.5476, 1, 1.5`),
`S = {∞} ∪ {p < x}`, cutoffs `log Λ ∈ {−0.5, −0.25, 0, 0.25, 0.5}`; Legendre size `N_L = 32`; `C` by composite
Gauss–Legendre on `t ∈ [0, 4000]`. For each (x, Λ): relative Frobenius residual `‖R‖_F/‖W‖_F`, the generalized
eigenvalues of `(G_cand, Gram)` and of `(W, Gram)` (lowest five), `λ_min(G_cand)` (must be ≥ 0: internal check of the
identity and the numerics), and the real zeros on `[0, 60]` of `ĝ` of `G_cand`'s ground state vs
`γ = 14.1347, 21.0220, 25.0109`. The verdict uses the best (smallest) residual over Λ at each level.
Validations (run first, reported): V0 `C` for `S = {∞}` against direct quadrature of the kernel `2cos(2πxy)` on
`[0, Λ]²`; V1 [CC20] check at `S = {∞}`, `Λ = 1`, `a = log 2 / 2`: on `{M₀ = 0, ĝ(0) = 0}` `R ≤ 0` (Thm 1), and the
least `c` with `R ≤ c ĝ(0)ĝ(0)ᵀ` on `{M₀ = 0}` should be `≤ 17` (and approach `(13, 17)` from below as `J` grows).

## Registered predictions
POS if the residual `< 1e−3` at all three levels; NEG if `> 1e−1` (at some level, for every Λ); MIXED otherwise.
Expectation stated before running: NEG. Reasons: `E_prol` is a sum over the few prolate modes with `λ_n` not negligible
(effective rank ≈ `2·#{λ_n > ε}`), while `R` must cancel the full-rank `2 log Λ · Gram` (unless `Λ = 1`) and the
rank-one pole term; and [CC20] Cor. 2 already shows the Sonin trace needs an extra `c|ĝ(0)|²` beyond the zeros.
If POS: a Lean statement (not proof) of `W_x(g) = ‖V_x g‖²` is written for `zeta_ne_zero_of_definite_double`.
Cap 90 min; verdict in RESULTS.md (first line `VERDICT: …`); LIVE_PROOF §8 if NEG.

## Amendment (2026-10-30 23:0x, after V0/V1 and a basis test, before any level run; predictions unchanged)
The even-Legendre basis on `[0, Λ]` is exact for `S = {∞}` (V0 diff 3.8e−7; V1 Sonin density `σ ≥ −1e−8`), but for
`S ∋ 2` it gave `σ(t) = Θ_S' − 2log Λ + h < 0` (impossible for the diagonal of a projection): the semilocal
eigenfunctions are log-periodic down to `u ~ Λe^{−25}` (overlap region depth `2 log Λ − Θ_S'(0)`, `Θ_S'(0) = −24.3` for
`p < 20`), which polynomials do not resolve. Levels therefore use a hat basis in `r = log(Λ/u)` (half-density
`u^{−1/2}h_j(r)`; exact Fourier transforms; spacing 0.0125 on `[0, R1]`, `R1 = 2 + 2·max log Λ − min Θ_S'`, then graded
to 0.25 up to `r = 32`; Galerkin `C c = μ O c`), `t`-quadrature 48 nodes per unit to `T = 1200`, and no state dropped
(all `|μ_n| > 1e−9`). Added check V2: hat vs Legendre at `S = {∞}` (must agree). Internal checks unchanged:
`σ(t) ≥ 0`, `G_cand ⪰ 0`.
