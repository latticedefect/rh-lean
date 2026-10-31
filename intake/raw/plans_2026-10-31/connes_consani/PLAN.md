# Proof plan: Connes–Consani Theorem 1 on our definitions, and the elementary route that was actually carried out

Companion to `DICTIONARY.md`. Lean files: `Main.lean` (everything proved, no `sorry`), `Open.lean` (the open
statements, with `sorry`). Nothing here is built or in the lake roots; every claim of "PROVED" below was seen to
compile through the lean-lsp tools and `lean_verify` printed `[propext, Classical.choice, Quot.sound]` for it.

## A. CC's own proof, as a lemma list (and why it was not attempted in Lean)

The list is reconstructed from the part of the paper I could read (Intro, §§1–5 of the HTML); §6 and Theorem 11 are
read from the Introduction only.

| # | CC lemma (their numbering where I saw it) | status for formalisation |
|---|---|---|
| C1 | explicit formula + `W_ℝ(f) = ∫ f(ρ^{-1}) τ(ρ) d*ρ`, `τ(ρ) = ρ^{1/2}/2 (1/(1+ρ) + 1/|1−ρ|)` (PV) | standard (Weil); needs the digamma-side identity; our `weilForm` already is the Fourier side. Not formalised. |
| C2 | Boas–Kac: `f̂ ≥ 0`, supp `f ⊂ [−A, A]` ⇔ `f = g*g*`, supp `g ⊂ [−A/2, A/2]` | classical; not in Mathlib; not needed for our window formulation (windows are already `g`). |
| C3 | ideal `J` of `f` with `∫ f ρ^{±1/2} d*ρ = 0`; `J = Q(C_c^∞)`, `Q = −(ρ∂_ρ)² + ¼`, same support (§3 Lemma 3); positivity on `J` ⇔ positivity of `φ∘Q` (Prop. 5) | **PROVED in our coordinates**: `exists_Qpre`, `poleMoment_Q`, `cosTransform_Q` (`Main.lean`). |
| C4 | `δ(ρ) = Tr((ϑ_m(ρ^{-1}) − Pϑ_m(ρ^{-1})P)·½(u*(−du))^g)`, `δ(ρ) = 4ρ^{1/2}∫_Δ cos(2πρxy)cos(2πxy)` (Prop. 2, §2), `L = D + W_∞` positive (Cor. 3) | needs trace-class/Hilbert space set-up for the scaling action; not attempted. |
| C5 | Hilbert–Schmidt operator `K_I` with `D∘Q(ξ*ξ*) = ⟨ξ|(−2 Id + K_I)ξ⟩` and `‖K_I‖ < 2` for `I = [u^{-1}, u]`, `u ≈ 1.10246` (Thm 6, Cor. 8) | rigorous in the paper (explicit kernel `Qδ(u/v)`); would give photon-free positivity for `x ≤ 1.10246`. Not attempted: the elementary route below already reaches `7/5`. |
| C6 | pair of projections `(P̂₁, P₁)` on `L²(ℝ)_ev`, angle operator, Slepian–Pollak operator, prolate eigenvalues `λ(n)` with `|λ(n)| ≤ 2^{2n}π^{2n+1/2}((2n)!)²/((4n)!Γ(2n+3/2))` (§4, eq. 71) | **new content of the paper**. Needs: truncated Fourier transform on `L²[−1,1]`, its spectral decomposition, prolate functions (none in Mathlib). Not attempted. |
| C7 | Theorem 7 (Thm 3 of the intro): `Tr(ϑ(f)S) = W_∞(f) + ∫ f(ρ^{-1}) ε(ρ) d*ρ`, `ε(ρ) = Σ λ(n)/√(1−λ(n)²)⟨ξ_n|ϑ(ρ^{-1})ζ_n⟩`, Sonin projection `S` onto functions vanishing with their transform on `[−1,1]` | **new content**. Needs C6 and the trace of the scaling action restricted to `S`. Not attempted. |
| C8 | `E∘Q` has the same jump structure as `D`: `ε'(1⁺) ≈ 22.9965`; `E∘Q = −2ε'(1⁺)(Id − K)` with `K` Hilbert–Schmidt (§5, Prop. 3 and Appendix F for convergence of the series) | **new content**, series convergence in an appendix I could not read. |
| C9 | spectrum of `K` on `L²([1/2,2], d*ρ)`: discretise by `q^ℤ`, Toeplitz matrices, guess a `q`-independent formula, finite-rank `T`, conditioning on the one eigenvector with eigenvalue `> 1` (§6) | **numerical** ("guess a formula", "compute the spectrum"); the intro lists these as steps. A Lean proof would need rigorous interval linear algebra. This is the step that costs the `ĝ(0)` condition: it removes the one bad eigenvector, and `ĝ(0)` is the corresponding character. |
| C10 | Theorem 11 (`13 < c < 17`) and the assembly of Theorem 1 | not read. |

Conclusion on route A: the paper's new content is C6–C9 (prolate/Sonin identity plus a numerical spectral estimate).
None of C4–C10 can be stated on our current definitions without first building an `L²(ℝ)` operator layer
(Fourier cutoff projections, a trace for the scaling action) that the repository does not have, and C9 is not a proof
but a numerical check. I judged that not completable in this session and did not start it. Its only proven
Lean-side ingredient, C3, is done.

## B. The route that was carried out: Q-reduction + Fourier-side bathtub

Idea. After C3, photon-free positivity at `x < 2` is `B_x(h) = (1/π)∫_0^∞ W(τ) ĥ(τ)² dτ ≥ 0` for every window `h`,
with weight `W(τ) = (τ²+¼)² k(τ)`. `k < 0` exactly on `[0, 6.29…)`, where `W ≥ −147`, but `W` grows like `τ⁴ log τ`
beyond; and a window supported in `[−a, a]` (`a = ½ log x`) cannot put all its Fourier mass `∫_0^∞ ĥ² = π∫h²` at low
frequency. Only the *amount* of mass that can sit in a band `0 < τ ≤ B` is needed.

| # | lemma | file / name | status | axioms |
|---|---|---|---|---|
| B1 | `g = h/4 − h''` with `IsWindow x h` for every photon-free window `g` | `Main.lean` `exists_Qpre` | PROVED | std |
| B2 | `Q h` is photon-free | `poleMoment_Q` | PROVED | std |
| B3 | `ĝ(τ) = (τ²+¼) ĥ(τ)` | `cosTransform_Q` (`ibp_cos`, `ibp_sin`) | PROVED | std |
| B4 | series `k(τ) = k(0) + Σ termK n τ`, `termK ≥ 0` (from the sealed `RH.DigammaSeries.hasSum_digamma_of_re_pos`) | `hasSum_termK`, `archKernel_ge_partial` | PROVED | std |
| B5 | `k(0) > −5.39` (true `−5.3722`): tail `Σ t0 ≥ S_N − (3/4)/(N−1/8)`, `γ < 0.5851` (from `γ < H_64 − log 64`), `log π < 1.1448` | `archKernel_zero_ge`, `euler_lt`, `log_pi_lt2`, `archKernel_zero_gt2` | PROVED | std |
| B6 | certified lower bounds `k(j/2) ≥ κ_j` (30 terms) and `k(j) ≥ κ2_j` (100 terms) | `κ_le`, `κ2_le` | PROVED | std |
| B7 | step-function bathtub: `0 ≤ e ≤ E`, `∫W e ≥ φ_J ∫e − Eδ Σ(φ_J − φ_j)` | `step_bathtub` | PROVED | std |
| B8 | cumulative (band) bathtub: `∫W e ≥ φ_J T + (Σ_i min(0, φ_i − φ_{i+1}) θ_{i+1}) T` from `∫_{(0,jδ]} e ≤ θ_j T` | `cumulative_bathtub` | PROVED | std |
| B9 | Plancherel `∫_0^∞ ĥ² = π∫h²` and Cauchy–Schwarz `(∫|h|)² ≤ log x ∫h²` | copied from `BaseCase.lean` (`plancherel_window`, `sq_integral_abs_le`) | PROVED (copy) | std |
| B10 | **`photonFree_upto_1_4`**: `log x ≤ 0.337`, `IsWindow x g`, `poleMoment g = 0` ⇒ `0 ≤ weilForm x g` | `photonFree_upto_1_4` | PROVED | std |
| B11 | **`photonFree_le_seven_fifths`**: the same on `1 < x ≤ 7/5` (replaces `x₀ − 1 < e^{−340}`) | `photonFree_le_seven_fifths` | PROVED | std |
| B12 | `photonFree_le_1_7_of_band`: `BandHyp → ` photon-free positivity on `1 < x ≤ 17/10` | `photonFree_le_1_7_of_band` | PROVED (conditional on the hypothesis `BandHyp`) | std |
| B13 | `BandHyp` (band concentration, `∫_{(0,j]} ĥ² ≤ θ2_j π∫h²`, `j = 1..12`, level `17/10`) | `Open.lean` `band_concentration` | **SORRY** — see §C | — |

How B10 works (so the proof can be audited): with `e = ĥ²`, `E = log x · ∫h² ≤ 0.337 ∫h²`, nodes `τ = j/2`, `j = 0..18`,
`φ_j = ` the monotone lower bound of `(τ²+¼)² k(τ)` on the cell (`P(u)κ` if `κ<0` else `P(t)κ`), the numerical
certificate `φ_18 π ≥ 0.337·½·Σ_{j<18}(φ_18 − φ_j)` holds with margin ≈ 33 on a scale of ≈ 4700 (`numeric_cert`).
The continuous optimum of this crude bathtub is `x ≈ 1.504`; `7/5` is chosen for slack in the rounded `κ`.

Why `7/5` is the limit of B10 and what replaces it. The only input about `ĥ` is `ĥ(τ)² ≤ (∫|h|)² ≤ log x ∫h²`,
i.e. the trace bound `λ₀(c) ≤ 2c/π` for the top eigenvalue of the sinc kernel on `[−1,1]`, `c = ½ log x · B`. The true
`λ₀(c)` is `0.17, 0.33, 0.47, 0.60, 0.71, 0.79, 0.85, 0.90, 0.93, 0.96, 0.97, 0.98` at `c = ½ log(1.7)·j`,
`j = 1..12` (floating point, 48–64 point Gauss–Legendre, power iteration; **not rigorous**).

## C. What closes `(7/5, 2)`

Needed lemma (B13 in general form): for a window `h` of level `x ≤ 2` and `B > 0`,
`∫_{0<τ≤B} ĥ(τ)² dτ ≤ Λ(½ log x · B) · π ∫h²`, with `Λ(c) < 1` an explicit upper bound for the top eigenvalue of the
time-band limiting operator `sin(c(s−t))/(π(s−t))` on `L²[−1,1]`. Plus nodes and `κ` bounds for a longer list.
Floating-point value of the certificate (Abel form, `B8`), using `λ₀ + 10⁻³` and exact `k`:

| x | step 1 | step 1/2 | step 1/4 |
|---|---|---|---|
| 1.5 | 1721 | 1932 | 2036 |
| 1.6 | 846 | 1018 | 1100 |
| 1.7 | 366 | 510 | 577 |
| 1.8 | 96 | 221 | 278 |
| 1.9 | −61 | 52 | 102 |
| 2.0 | −154 | −49 | −4 |

(units: the weight scale, where the positive tail is `~10⁴`; at `x = 1.7` the exactly-rounded rational certificate with
`J = 12`, step 1, `κ2`, `θ2` is `+182` and is what `numeric_cert2` checks; at `x = 1.8`, `J = 14`, I got `+38`.)
So with a rigorous `λ₀` bound at ~12–14 values of `c`, `(7/5, 1.8]` closes with the machinery already in `Main.lean`;
`x → 2` needs step `≲ 1/8`, `k` bounds accurate to `10⁻³`, and `λ₀` bounds to `~5·10⁻⁴`, consistent with the repo's
`1e−3` margin at `1.99`. The input is genuinely prolate: no softer bound reaches it (crude bound dies at `1.504`).

Candidate ways to bound `λ₀(c)` from above rigorously (none tried in Lean):
1. `λ₀^p ≤ tr K^p`, with `tr K^p` an explicit `p`-fold integral of sinc kernels (Fourier side: convolution powers of the indicator of `[−1,1]`); `p = 2` is the Hilbert–Schmidt closed form and is already sharp for `c ≲ 2.5`;
2. Gershgorin / Schur test on a Legendre-Galerkin discretisation with an a-posteriori tail bound;
3. CC's own §4 route (Slepian–Pollak commuting operator), which also gives `λ(n)` decay (their eq. 71).

## D. Honest status relative to the assignment

* The CC theorem itself (route A) is not proved and I did not find a way to prove it in this session. Its
  statement on our definitions is in `Open.lean` (`cc_theorem1_translated`, `sorry`). Its blocking pieces are C6–C9.
* Even if proved it would cover only `∫ g = 0`.
* The interval `(x₀, 7/5]` with `x₀ − 1 < e^{−340}` is now covered **without** the `ĝ(0)` restriction by `photonFree_le_seven_fifths`.
* `(7/5, 17/10]` follows from the single open lemma `band_concentration` (`photonFree_le_1_7_of_band` is proved).
