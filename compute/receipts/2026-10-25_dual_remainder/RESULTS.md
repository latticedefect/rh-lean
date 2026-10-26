VERDICT: negative

Refuted, at p = 5003 (N = 46) on both spans: the statement that the dual remainder of the η level's explicit formula (the second comb copy and the Γ-shift) is positive on every window, uniformly in the level; measured κ(Q_level) = 3 (cosine span) and 2 (thesis span) with λ_min = −1.53e13 and −1.52e12, and κ(R_level) = 7 and 3 (N = 185, 463 not computed).

Packaging note (not part of the agent's text): the inertia quoted in the table below is counted per eigenvalue, `per-eigenvalue inertia` lines of analyse_5003_19.txt: Q_level (13,0,3) cosine / (4,0,2) thesis, R_level (9,0,7) / (3,0,3). The first `inertia` column of analyse_5003_19.txt applies one cruder tolerance (the Weyl bound on the whole matrix, tol_R ≈ 7.7e9 cosine, 3.7e9 thesis) and reports (1,14,1) / (1,4,1) for Q_level and R_level; that column is not the one quoted, and it still has n_− ≥ 1 for both.

## The agent's RESULTS.md (verbatim; written by the Opus agent in scratch on 2026-10-25, not edited when packaged)

# exp_dual_remainder: the η level's own window form Q_level and the dual remainder R_level (2026-10-25)

Proposal (written before any run): `proposal.md`. Objects exactly as defined there (centre ½):
Q_level = arch_p − comb_S − log N₀·A0 − comb_D^rem, Q_η = arch_108 − 2 comb_η^{1s},
**R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem**, Γcorr = ∫_0^L A(t)e^{−t/2}dt,
comb_D^rem = Σ_{0<λ<L} c̃_D(λ)e^{−3λ/2}A(λ). Spans: thesis (M = 6) and cosine (M = 16), joint_weil `basis`.
Eigenvalues are generalised against the L² Gram A0 (Rayleigh quotients). Every number is in a log or JSON named below.

**Coverage.** N = 46 (p = 5003): computed both spans, both evaluations, and a third independent one. N = 185, 463
(p = 20021, 50021): **comb_D^rem not computed** (reason in §5). Their Q_η, Γcorr and strip-zero pieces were computed.

## 1. The pairing (proposal §1, restated because the brief's version differs)
The centre-½ formula is bilinear: Q_level(g_k, g_l) = Σ_ρ ĝ_k(γ_ρ)ĝ_l(γ_ρ), γ_ρ = −i(ρ − ½), over every zero of Λ_S.
Written sesquilinearly, the partner is ρ* = 1 − ρ̄ (reflection across the test function's centre), not 2 − ρ̄. The
functional-equation partner 2 − ρ̄ maps Z(Λ_S) to Z(Λ_D) and does not enter. A conjugate pair on Re s = ½ adds 2vvᵀ
(v real, PSD). A pair at β ≠ ½ adds 2(aaᵀ − bbᵀ), v = a + ib (signature (1, 1)), of size up to e^{|β−½|L}|ĝ|².

## 2. Methods and checks
* **(ii) dual side** (`dr_forms.py`): R binned onto λ_j = jL/M by cloud-in-cell; formal log of 1 + r(z) mod z^M in
  arb (FLINT) balls at 400 bits (largest relative ball radius 5e−113); c̃_j = λ_j ℓ_j. A(λ_j) on the same grid by exact
  integer correlations of the samples (fixed point, 350 bits; trapezoid in w, spectrally accurate). M = 2^17, 2^18, 2^19
  (Δ = 2.9e−5 … 7.3e−6). Γcorr and arch_108: Romberg (6 levels) on the same A, error 1e−30. comb_η^{1s}: off-grid A at
  2^12 and 2^13, which agree to 5e−27. Λ_η from the Euler product equals the level's c_S on n < N to 9e−16.
* **(cs) contour shift, independent of the binning** (`dr_check5.py`): comb_D^rem = I_5 − Σ_{zeros of P_D, Re w > 5}
  H(2 − w_ρ), with I_5 = (1/2π)∫ H(2 − 5 − iτ) G(5 + iτ) dτ (G = −P_D'/P_D − log N₀ from the Dirichlet series,
  n ≤ 7560, tail 7e−8; τ ≤ 3500, |ĝ|² there 3e−24). Uses the 34 zeros of P_D found with Re w ∈ [5, 32] (§3). It does
  not need the uncertified band −3 < Re s < −0.99, which lies left of the line.
* **(i) zero side** (`dr_zeroside.py`, `forms` Zstrip/Zfar): the known zeros (strip list, the far zeros of
  dual_<p>.json), then extended with the 34 far zeros.
* **Machinery checks.** Q_η against pontryagin_index `mp_window_N.json` (60 digits): every eigenvalue agrees to
  4.8e−20 / 4.3e−20 / 4.0e−20 (N = 46 / 185 / 463; lowest 3.0102677e−4, 5.8345623e−10, 2.0848334e−15). Synthetic
  dual with known zeros (`dr_test.py`, `test_synthetic.log`): P = 1 + 1.2(48/47)^{−w}, zeros at Re w = 8.66, heights
  149, 447, …. The exact coefficient sum equals (left expansion − Σ zeros) to 2e−17 on all ten entries, and the binned
  pipeline converges to it (error 1.89, 0.38, 0.028 at 2^13, 2^15, 2^17, entry ≈ 63.1).
* **A bug, found and fixed.** The first full runs at all three levels binned n = N₀ on top of the constant term, so
  they took log(2 + R). The cs check caught it: 2.9e11 against 3. Those runs are kept in `buggy_run_constant_term_2/`
  (see its NOTE.md) and are used here only for their dual-free pieces. Every comb_D^rem number below comes from the
  corrected code.

## 3. Zeros used (p = 5003)
Strip (forward_zeros): 39 zeros, 0 < Im ≤ 40.3, Re ∈ [0.387, 0.716]. Far (zeros of P_D, s = 2 − w), found by phase
winding and Newton (`dr_farzeros.py`; residual ≤ 2e−14; largest grid phase step 2.94 and 3.14, close to π, so a missed
zero is possible). Searched Re w ∈ [5, 20] × Im ≤ 1200 (23 zeros), [20, 32] × Im ≤ 1200 (none), [15, 32] ×
Im ∈ [1200, 3500] (11 zeros). By s:
−7.46+77.9i, −12.20+145.6i, −5.24+163.7i, −5.32+221.3i, −10.11+348.6i, −5.28+381.1i, −9.14+399.1i, −4.98+438.7i,
−12.54+454.9i, −3.79+457.7i, −4.77+532.6i, −4.72+545.6i, −9.48+664.0i, −12.69+706.9i, −3.28+736.9i, −15.87+759.7i,
−4.41+781.6i, −13.77+976.1i, −11.56+1024.0i, −15.53+1065.1i, −3.66+1086.1i, −4.95+1119.1i, −5.35+1146.7i,
−14.20+1287.3i, −13.90+1379.2i, −14.47+1595.6i, −14.67+1651.6i, −15.39+1901.8i, −14.68+1963.0i, −13.29+2501.0i,
−14.60+2582.0i, −13.48+2801.6i, −18.16+3108.1i, −17.73+3414.9i.
(dual_<p>.json had only the first; its Im ≤ 120 scan is correct, the others lie higher.) Not included: zeros in the band
−3 < Re s < −0.99 (uncertified), strip zeros above Im 40.3, zeros with Re w ∈ [5, 15] above Im 1200. Single-zero
weight on the span, max_V |ĝ(γ)|²/‖g‖² (`dr_zweights.py`), cosine / thesis: **−12.20+145.6i: 8.3e13 / 1.7e13**;
−15.87+759.7i: 2.6e9 / 7.1e8; −7.46+77.9i: 4.5e8 / 7.9e7; −12.54+454.9i: 1.1e8 / 2.8e7; the rest ≤ 7e5. Truncation
profile (`dr_profile.py`): the weight at height T and depth y = ½ − β falls from 6.7e12 (T = 20, y = 9) to 4e−21
(T = 3000) on the cosine span. Omitted strip zeros (y ≤ 0.3, T > 40) weigh ≤ 4e−2 each; zeros with Re w ≤ 15 above 1200
weigh ≲ 10.

## 4. Results at N = 46 (p = 5003): `analyse_5003_19.txt`, `summary_5003.json`, `forms_5003_19.json`

**Inertia (n₊, n₀, n₋).** κ is counted per eigenvalue: an eigenvalue counts as resolved when |λ| > 10·|its shift from
2^18 to 2^19| + 5e−26 (10× the quadrature floor). Every sign below is the same at all three binnings and agrees with (cs).

| span | form | inertia | λ_min | ‖·‖ (max abs λ) | most negative vector vs mirror cosh(w/2): cos_w / cos_s |
|---|---|---|---|---|---|
| cosine | Q_η | (16, 0, 0) | +3.0103e−4 | 8.879 | 0.788 / 0.812 |
| cosine | **Q_level** | **(13, 0, 3)** | **−1.5266e13** | 1.5266e13 | 0.274 / 0.282 |
| cosine | **R_level** | **(9, 0, 7)** | **−1.5266e13** | 1.5266e13 | 0.274 / 0.282 |
| cosine | Γcorr | (16, 0, 0) | +7.55e−4 | 1.100 | – |
| thesis | Q_η | (6, 0, 0) | +3.9384e−4 | 6.501 | 0.787 / 0.817 |
| thesis | **Q_level** | **(4, 0, 2)** | **−1.5169e12** | 5.4264e12 | 0.377 / 0.391 |
| thesis | **R_level** | **(3, 0, 3)** | **−1.5169e12** | 5.4264e12 | 0.377 / 0.391 |
| thesis | Γcorr | (6, 0, 0) | +6.35e−3 | 1.094 | – |

**Full spectra (binning 2^19).**
* cosine R_level: −1.52656e13, −7.23195e5, −63.207, −0.52197, −0.26406, −0.16232, −0.047095, +9.053e−5, +3.0855e−3,
  +0.020323, +0.057432, +0.25698, +4.3566, +132.50, +1.07574e5, +4.18872e12.
* cosine Q_level: −1.52656e13, −7.23189e5, −56.374, +0.018695, 3.4917, 3.8220, 4.7714, 5.4020, 5.8686, 6.2415, 6.5646,
  6.6468, 10.303, 139.29, 1.07580e5, 4.18872e12.
* thesis R_level: −1.51689e12, −44528.7, −8.881e−4, +5.6288e−3, +25.365, +5.42637e12.
* thesis Q_level: −1.51689e12, −44524.8, +0.39816, 4.0391, 29.037, 5.42637e12.
* comb_D^rem itself, cosine: −4.189e12 … +1.5266e13 (inertia (9, 0, 7)); thesis −5.426e12 … +1.517e12. Γcorr, the
  conductor term (log(p/108N₀) = −0.0145) and comb_η^{1s} are O(1). **R_level is −comb_D^rem to 1 part in 1e11.**

**Binning convergence (cosine R_level).** λ_min = −1.52662879e13 / −1.5265879e13 / −1.52655703e13 at 2^17 / 2^18 / 2^19
(relative step 2.7e−5, then 2.0e−5). The small eigenvalues are stable to ≤ 1e−8 relative, for example −0.0470939 /
−0.0470944 / −0.0470946 and +9.0520e−5 / 9.0525e−5 / 9.0532e−5. Weyl bound (operator norm of R(2^19) − R(2^18)):
7.7e8 cosine, 3.7e8 thesis. That bound sits on the large-eigenvalue directions; the per-eigenvalue shifts above are the
operative error bars.

**(i) vs (ii) vs (cs).**

| quantity (cosine span) | (ii) binned dual log | (cs) contour shift | (i) record zeros (strip + 1 far) | (i) strip + 34 far |
|---|---|---|---|---|
| Q_level eigenvalues, low end | −1.52656e13, −7.2319e5, −56.374, +0.018695 | −1.52660e13, −7.2319e5, −56.374, +0.018684 | −4.4309e8, +0.00155, … | −1.52660e13, −7.2366e5, +0.014722, … |
| Q_level eigenvalues, high end | 139.29, 1.0758e5, 4.1887e12 | 139.29, 1.0758e5, 4.1886e12 | …, 3.2483e7 | 35.815, 1.0796e5, 4.1886e12 |
| κ(Q_level) | 3 | 3 | 1 | 2 |
| entrywise vs (ii), max relative | – | 4.4e−6 (thesis block 7.3e−6) | – | – |

(ii) and (cs) agree on all 16 eigenvalues on the cosine span and all 6 on the thesis span. The smallest positive
eigenvalue of R_level, +9.05e−5 against +8.02e−5, is the only one whose two values differ in the second digit; it is
positive in both. The zero side with the record's zeros is wrong by 4 orders of magnitude, so the record's lists do not
determine Q_level on windows. With the 34 far zeros it reproduces the two largest negative and the two largest
positive eigenvalues to 3e−5 … 4e−4. It misses the −56.4 / +139 pair, which (cs) captures through I_5. That pair comes
from structure left of Re w = 5 (the uncertified band or the strip). (ii) − (i)ext has operator norm 5.4e8: the omitted
zeros, at the level of the binning bound.

**Strip-zero part alone** (`dr_strip.py`: level strip zeros minus L(η) zeros, both truncated at height ≈ 40; dual-free,
so all three levels are valid). Cosine: λ_min −1.66 / −0.284 / −0.0072, n₋ = 9 / 9 / 7. Thesis: λ_min −0.099 /
−0.0055 / −0.00089, n₋ = 2 / 4 / 3 (N = 46 / 185 / 463). This part is indefinite at every level and shrinks with p, as
the strip zeros converge to L(η)'s.

## 5. N = 185, 463 (p = 20021, 50021): comb_D^rem not computed
With the correct constant term, the window coefficients |ℓ_j| on [0, L) grow with the binning resolution:
* 20021: 2.1e132, 3.0e141, 2.8e164 at 2^15, 2^16, 2^17;
* 5003: 1.6e40, 1.2e40, 1.4e40 at 2^17, 2^18, 2^19, stable.

So at 20021 the binned model's zeros near the Nyquist height π/Δ dominate. Their real parts approach the bound where
Σ|R|(x) = 1 (x ≈ 120 at 20021, ≈ 160 at 50021). Their window weights e^{(x−1.5)L} are 1e268 – 1e422, not killed by
the decay of ĝ at T ≈ 1e5. Converging (ii) needs M well beyond 2^19 and ~1000–1500-bit arithmetic. (cs) needs every
zero of P_D with Re w up to ~30–50 to heights of order 1e4. Neither fits the budget.

What is known at these levels: Q_η is PD and matches mp_window (λ_min 5.83e−10 cosine and 1.29e−6 thesis at 185;
2.08e−15 and 2.12e−7 at 463). The record's two far zeros at 20021 have single-zero weights 6.9e13 and 3.3e14 (cosine).
The strip part of R_level is indefinite (above).

## 6. p-trend
‖R_level‖ and λ_min(R_level) are measured at one level only: N = 46, 1.53e13 / −1.53e13 (cosine) and 5.43e12 /
−1.52e12 (thesis). N = 185 and 463: TEST (§5). Indicators of the trend, not measurements of it:
* the largest single far-zero weight on the cosine span is 8.3e13 at 5003 and 3.3e14 among only two known zeros at
  20021;
* the window coefficient growth rate is ≈ 23 per unit λ at 5003; at 20021 it exceeds 70 and is still rising with M.

## 7. Caveats
* (ii) is a binned model of the dual. Its convergence is shown at 5003 only: three resolutions plus the independent
  (cs). (cs) depends on completeness of the far-zero search for Re w > 5 up to Im 3500; the grid phase steps came
  within 0.003 of π, so a missed zero is possible, but (cs) and (ii) agree to 4e−6.
* D(n) is known for n ≤ NMAX = 7560. Window frequencies need n < N₀N = 2162, and the Dirichlet-series tail at
  Re w = 5 is 7e−8.
* The uncertified band −3 < Re s < −0.99 enters (ii) and (cs) only implicitly, through the exact coefficients and
  through I_5. It does not enter the verdict.
* The machine ran these jobs at nice 5, at about 50 % of one core each.

## 8. Runtimes (wall)
* Corrected 5003 run: 604 s (6.8 GB peak).
* Void first runs: 585 s, 1063 s and 1109 s.
* Far-zero searches: 474 s, 61 s and 4 s.
* (cs): 88 s. Synthetic test: about 2.5 min. Zero-side matrices: about 3 min.
* Total compute about 1 h 40 min, over the 90-minute budget because the bug forced a rerun. The two higher levels were
  dropped, not scaled down to a smaller M, because any M ≤ 2^19 would have given a non-converged number.

## Verdict
**NEG (refuted as stated)** at N = 46 (p = 5003), on both spans.
* The hypothesis predicted κ(R_level) = 0 and κ(Q_level) = 0.
* The level's own pole-free window form has κ(Q_level) = 3 (cosine) and 2 (thesis), with λ_min = −1.53e13 and
  −1.52e12. The dual remainder has κ(R_level) = 7 and 3, with λ_min(R_level) = −1.53e13 and −1.52e12.
* These numbers come from two independent evaluations that agree to 4e−6: the binned arb log of 1 + R, and a contour
  shift to Re w = 5 with 34 explicitly located zeros. The Q_η and synthetic-dual checks above back both.
* R_level is not small. It is −comb_D^rem to 1e−11 and is carried by the far-left zeros of Λ_S. The zero at
  s = −12.20 + 145.6i alone weighs 8.3e13 on the cosine span, because a window test function grows like e^{|β−½|L/2}
  off the line.
* The most negative directions are not the mirror mode: cos_s = 0.28 (cosine) and 0.39 (thesis).
* The hypothesis is stated uniformly in p, so one level refutes it.
* N = 185 and 463: TEST (4: two levels × two spans of R_level / Q_level not computed; the window coefficients do not
  converge at the binning reachable in budget, §5).
* Also measured and dual-free: the strip-zero part of R_level is indefinite at all three levels, with magnitude
  decreasing in p.
