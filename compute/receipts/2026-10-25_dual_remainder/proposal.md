# exp_dual_remainder: the η level's own window form Q_level and the dual remainder R_level (proposal, written before any run)

Date 2026-10-25. Levels p = 5003, 20021, 50021 (D = −108, η row), N = p // 108 = 46, 185, 463, N₀ = N + 1 = 47, 186, 464.
Inputs (read-only): `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz` (S, D; the intake copy
has no npz), `rh-lean/intake/.../forward_zeros/zeros_<p>.json` (strip zeros), `.../level_explicit/dual_<p>.json` (far
zeros of P_D), `.../joint_weil/lfun_zeros.json` (L(η) zeros), the formulas of `level_explicit/RESULTS.md` §B and
`pontryagin_index/mp_window.py`. Outputs only in this folder.

## 1. Objects (centre c = ½ throughout)

Spans V (joint_weil `basis`): **thesis** = {cosh(w/2)β, cos(0.9πw/L)β, w sinh(w/2)β, Gaussians of width L/4, L/8, L/16
times β} (M = 6); **cosine** = {cos(2πkw/L)β, k = 0..15} (M = 16); L = log N, β(w) = S((L/2 − |w|)/δ), δ = min(L/4, ¼),
S(x) = e^{−1/x}/(e^{−1/x} + e^{−1/(1−x)}). Support |w| < L/2. ĝ(z) := ∫ g(w) e^{izw} dw (entire).
A_kl(t) = ∫ g_k(w) g_l(w + t) dw (support |t| < L), whose transform is ĝ_k(z)ĝ_l(z) (g real, even). Test function of the
explicit formula: h_kl(τ) = ĝ_k(τ)ĝ_l(τ), H_kl(s) = h_kl((s − ½)/i), ĥ_kl(x) = 2π A_kl(x).

From level_explicit §B with this h (exact, no new derivation beyond rewriting):

  Q_level := arch_p − comb_S − log N₀·A0 − comb_D^rem, with
  * arch_p = (1/2π)∫h[log(p/4π²) + Re ψ(½ + iτ) + Re ψ(3/2 + iτ)]dτ = arch_108 + log(p/108)·A0 + Γcorr,
  * Γcorr_kl = (1/2π)∫ h_kl(τ) Re 1/(½ + iτ) dτ = ∫_0^L A_kl(t) e^{−t/2} dt (positive semidefinite: e^{−|t|/2} is a
    positive-definite kernel),
  * A0 = A(0) (the L² Gram), arch_108 as in mp_window (kernel log(108/4π²) + 2Re ψ(½ + iτ)),
  * comb_S = Σ_{n<N} c_S(n) n^{−½} A(log n) = comb_η^{1s} (c_S = Λ_η for n < N, and A(log n) = 0 for n ≥ N),
  * comb_D^rem = Σ_{0<λ<L} c̃_D(λ) e^{−3λ/2} A(λ), c̃_D = λ·log*(δ₀ + R) in the convolution algebra,
    R = Σ_{n>N₀} (D(n)/D(N₀)) δ_{log(n/N₀)}; finite and exact on windows.
  Q_η := arch_108 − 2·comb_η^{1s} (= mp_window's Q_eta; its "comb" is the two-sided 2Σ).
  **R_level := Q_level − Q_η = Γcorr + log(p/(108 N₀))·A0 + comb_η^{1s} − comb_D^rem.**

Zero side. Q_level(g_k, g_l) = Σ_{ρ ∈ Z(Λ_S)} ĝ_k(γ_ρ) ĝ_l(γ_ρ), γ_ρ := −i(ρ − ½), over **all** zeros of
Λ_S (multiplicity, symmetric in height), including zeros off Re s = ½, the zero at −0.0705 + 34.57i (20021) and the
far-left zeros s = 2 − w of P_D. Likewise Q_η = Σ_{L(η) zeros} ĝ_kĝ_l(γ).
**The pairing, written down.** The formula is bilinear: H_kl(ρ) = ĝ_k(γ_ρ)ĝ_l(γ_ρ). Since S is real, ρ̄ is a zero with
γ_{ρ̄} = −conj(γ_ρ), and ĝ(−z̄) = conj ĝ(z) for real even g, so each conjugate pair gives 2 Re[ĝ_k(γ)ĝ_l(γ)].
In sesquilinear form ĝ_k(γ_ρ)ĝ_l(γ_ρ) = conj(ĝ_k(γ_{ρ*})) ĝ_l(γ_ρ) with **ρ* = 1 − ρ̄** (reflection across the centre
Re s = ½ of the test function), whether or not ρ* is itself a zero. The partner 2 − ρ̄ of the functional equation
Λ_S(s) = Λ_D(2 − s) maps Z(Λ_S) to Z(Λ_D), not to Z(Λ_S); it does **not** appear in the centre-½ formula. Hence:
a conjugate pair on Re s = ½ adds 2vvᵀ, v real (PSD, rank 1); a pair at β ≠ ½ adds 2(aaᵀ − bbᵀ), v = a + ib
(signature (1, 1) when a, b are independent), with |v| ≈ e^{|β − ½|L/2}·(decay of ĝ at height γ). So the sign of
R_level is decided by whether off-line zeros of Λ_S (in particular the far-left ones, |β − ½| ≈ 8, weight
e^{8L} ≈ 1e13 / 1e18 / 1e21) carry weight on the span.

## 2. Two independent evaluations of comb_D^rem

(ii) **Dual / prime side.** Cloud-in-cell binning of R on the grid λ_j = jΔ, Δ = L/M (each n splits D(n)/D(N₀)
between the two neighbouring bins linearly, error O((Δ|w|)²) per term instead of O(Δ|w|)); the formal logarithm of
1 + r(z) mod z^M (z = e^{−Δw}) by FLINT/arb ball arithmetic (power-series log) at ≥ 256 bits, so no tilt is needed for
stability; if arb is unavailable, float64 with exponential tilt e^{−bλ}, b right of the largest real part of the
binned zeros. c_j = jΔ·ℓ_j·e^{−3jΔ/2}; comb_D^rem = Σ_j c_j A(jΔ), A(jΔ) = Δ Σ_i g_k(w_i)g_l(w_i + jΔ) on the same
grid (trapezoid; spectrally accurate for these C^∞ compactly supported g), evaluated in the same ball arithmetic.
M = 2^19 at p = 5003 (Δ ≈ 7e−6), and M = 2^17, 2^18 for the convergence check; at 20021 and 50021 as far as the budget
allows (target the same M). Check: c̃ for λ < 2 log((N₀+1)/N₀) equals λ_n D(n)/D(N₀) exactly (up to binning).
(i) **Zero side.** Σ over the known zeros of Λ_S: strip zeros of forward_zeros (0 < Im ≤ 40.3, Re ∈ [−0.993, 2.987]:
39 / 41 / 41), far zeros of dual_<p>.json (5003: −7.4614 ± 77.9145i; 20021: −7.9536 ± 83.0438i, −8.5768 ± 98.7799i;
50021: none in Re w ∈ [5, 640], Im ≤ 120), with conjugates. **Not included** (caveat): strip zeros above Im 40.3; any
zero in the uncertified band −3 < Re s < −0.99; far zeros with Im > 120. Truncation estimate: strip zeros above T from
N(T) ≈ (T/π)log(√108·T/2πe) against max over V of |ĝ(T + i(½ − β))|²; far zeros from their observed density
(found/120 per unit height) against e^{(½ − β)L}|ĝ|² at height T. (Optional, if time: extend the P_D zero search to
larger heights.) The difference (ii) − (i) is the omitted zeros' total; agreement is reported entrywise and spectrally.

## 3. Precision
Cosine span: A0, arch_108, comb_η^{1s}, M0 = ⟨g, cosh(w/2)⟩ and Γcorr by mp_window's machinery at dps 30 (one
tanh-sinh level; its two-level difference at a coarser level as the error bar); comb_D^rem from (ii) in arb.
Thesis span: the same pieces by the grid trapezoid (float64 and arb), comb_D^rem from (ii). Generalised eigenvalues
against A0 at dps 30 (mpmath eigsy), more digits if any eigenvalue sits within 1e3 of the floor. Inertia counted at
10× the larger of (quadrature level difference, binning M-difference).

## 4. Reported
Per span × N: full generalized spectra of Q_level, R_level, Q_η; inertia (n₊, n₀, n₋); κ; λ_min; most negative
eigenvector of Q_level and R_level and its overlap with the mirror mode m = cosh(w/2)1_{|w|<L/2} (cos_w in L², cos_s
against m's projection on V); ‖R_level‖ (operator norm in L²-orthonormal coordinates) and λ_min(R_level) against p;
(i) vs (ii) entrywise and spectrally; runtimes.

## 5. Expected outcome under the hypothesis, and refutation
Hypothesis (LIVE_PROOF §7.13 "the one connection not established"): the dual remainder's contribution is the conductor
shift plus a remainder positive on every window, uniformly in the level. On V this predicts
**κ(R_level) = 0 and λ_min(R_level) ≥ 0 at N = 46, 185, 463 on both spans; inertia(Q_level) = inertia(Q_η) =
(M, 0, 0), κ(Q_level) = 0**, ‖R_level‖ bounded (or → small) in p.
**Refuted as stated (NEG)** if at any N, on either span, λ_min(R_level) < 0 beyond the error bar (κ(R_level) ≥ 1),
and in particular if κ(Q_level) ≥ 1. A sign failure at one level refutes "uniformly in p"; a trend (‖R_level‖ or
|λ_min| growing with p) is reported separately. If R_level ⪰ 0 at all three levels within error bars: "consistent"
(not proved: three levels, two spans). If the two evaluations disagree beyond their error bars, or (ii) cannot be
converged in M: TEST (the number of what was not computed), with the reason.
A priori expectation (stated before running, from §1): each far-left conjugate pair contributes 2(aaᵀ − bbᵀ) of size
up to e^{(½−β)L}|ĝ(γ)|², so if the far zeros of dual_<p>.json carry weight on the span, R_level has a large negative
eigenvalue at 5003 and 20021 (NEG); 50021 has no known far zero and is decided by (ii) alone.
