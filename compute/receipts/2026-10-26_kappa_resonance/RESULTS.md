VERDICT: negative
consistent: κ conservation; automatic for continuous pencils

The VERDICT line is for the resonance half, the pre-registered claim "primes are resonances" (hints H16/C1): refuted on the fixed-shape spans tried. The second line is the other half (hints H15/H14): κ is conserved at every window length for ζ and L(η), and the negative square is the pole's mirror mode, but that conservation is automatic for a continuous pencil with positive Gram and is the explicit formula restated.

Verdict as reported by the agent (Opus, 2026-10-26), quoted verbatim:

> NEG on "primes are resonances" (the pre-registered prediction that eigenvalue features sit at L = log(prime power) is refuted: features are no closer to log p^k than random, 4 of 9 avoided crossings within 0.02 against a 26% uniform rate; every comb entry kinks every track and Davenport–Heilbronn kinks as hard at composite entries 6, 12, 14, 18); κ conservation consistent with the hint but its "changes only through a zero crossing" half is automatic for a continuous pencil with positive Gram; κ = 1 for ζ (0 on M0⊥, 0 for W = Q + Pole) and 0 for L(η) at every L ∈ [0.5, 7] in steps of 0.005 at 80 digits (smallest eigenvalues 1e−58 / 4e−65 / 1e−22 resolved; 80 vs 120 digits identical); DH changes κ once per off-line pair by a transversal crossing at L = 4.533 / 3.944 / 4.046 (85.70 pair; cos² taper / untapered / dh_control's β) and 5.304 / 4.572 / 4.658 (114.16 pair), inside dh_control's brackets, a resolution threshold moving 0.6–0.7 in L with the taper, the off-line rank-2 term cancelling the line Gram along the crossing eigenvector; arch alone crosses once per unit L (spacing 1.00 = 2π/τ₀); shuffled combs cross 149 times (ζ) / 23–25 (η); the mirror mode is the negative eigenvector at every L (overlap ≥ 0.984, ≥ 0.9999 by L ≈ 4–5, eigenvalue = −pole Rayleigh quotient × Φ, Φ ∈ [0.906, 0.99999]); conserved integers: κ(Q) − κ(−Pole) = 0 for ζ and L(η), 0→1 for DH at threshold, and κ = 0 on the pole-blind compression throughout; "the stretching term is the off-line part of the zero side: the explicit formula restated, not a new invariant"; "perfectly colour balanced" appears as: arch alone adds one negative square per unit L and the true comb cancels all six to ~1e−60 in 15 directions (RH-strength cancellation, not a per-prime mechanism).

Packaging note (not part of the agent's text):
- The numbers in the verdict are the agent's RESULTS.md sections (i)-(iv) and its crossing / degeneracy table, reproduced below; the machine-readable ones are `data/analysis_{T,0}.json` (keys `kappa`, `crossings`, `features`, `stats`, `mirror`, `null`), `data/targeted_crossings.json`, `data/targeted_split.json`, `data/kinks*.json`, `data/sharp_ac.json`, `data/crossing_stats.json`.
- The driver's verdict rule (`compute/sage/kappa_resonance.py`, never executed as a whole) was evaluated at packaging on the committed `data/analysis_T.json`, `analysis_0.json`, `targeted_crossings.json` (read only, no new measurement): resonance half `negative` (ζ type-A minima of λ₂: median distance to log p^k 0.0431 on S_T and 0.0444 on S_0 against the uniform null 0.0401; the true comb ranks 10 and 6 of 11), conservation `consistent` (κ = 1 / 0 / 0 / 0 / 0 for ζ / W / Q on M0⊥ / L(η) / DH on both spans; DH changes κ exactly once on each of the four targeted spans).
- Gates: the explicit formula passes at the level the zero lists allow: ζ (2000 zeros) 7.8e−17 / 1.2e−17 / 2.3e−18 at L = 2.5 / 4 / 6 (from the corrected zero list, `gate_ef_T_zeta2.log`; the first run with lcalc's low zeros gave 1.7e−8), L(η) 1.8e−12 / 3.2e−13 / 3.8e−13, DH 7e−10 / 3e−11 / 6e−12 (span S_T). The hand-off summary's 1e−17 / 1e−13 / 1e−11 are order-of-magnitude figures for the L = 4 and 6 values; the L = 2.5 residuals are larger. On the untapered span S_0 the residuals (1.8e−3, 2.4e−2, 2.8e−2) are the ĝ ~ 1/γ tail of the truncated zero sum and do not depend on L. The β instrument reproduces dh_control: +0.413 / −0.333 against +0.414 / −0.334.
- Deviations and caveats (the agent's section "Caveats" below has the full list): two fixed-shape 16-cosine spans (cos² taper S_T and untapered S_0) in place of mp_window's β taper (not fixed-shape; about 10 minutes per L at 60 digits); the 6-function thesis span was not run; the feature test is meaningful only for L ≤ 3.6 (above it the log p^k are denser than any feature width); 44–78% of the shuffled ζ positions stay on prime powers at small L (η: 20–100%), and shuffled combs have O(1) eigenvalues, so kink sizes are not comparable to the true comb's; the controls' κ crossings were located by interpolation on the 0.005 grid, the DH crossings were bisected; the DH threshold depends on the instrument (it moves 0.6–0.7 in L with the taper), so "where the reach first covers 85.70" is ill-posed on a fixed-shape span; κ for ζ and L(η) at these heights is RH-verified territory, so conservation there is a consistency check, not a test of RH; about 45 min of wall time on a shared, heavily loaded machine.
- The run was packaged **without rerunning anything**; the command lines are reconstructed (RUN.md).

## The agent's RESULTS.md (verbatim; written by the Opus agent in scratch on 2026-10-26, not edited when packaged)

# exp_kappa_resonance — RESULTS (2026-10-26)

Hint tested: register section C, item C1 ("κ is conserved as the window grows, and the primes are where it could change";
H15, H16, H14). proposal.md was written before any run. Read-only on rh-lean and new-physics; nothing installed (Sage 10.9
`sage -python`, mpmath with gmpy, numpy/scipy/matplotlib, PARI and lcalc from Sage). Everything is in this directory.

## Verdict

**NEG for "primes are resonances" in the pre-registered sense. Consistent for conservation, with a caveat: the
"only through a zero crossing" half holds automatically. DH changes κ exactly once per off-line pair, at a resolution
threshold, not at a prime.**

- **(i)** κ(Q_ζ) = 1, κ(Q_η) = 0 and κ(Q_DH) = 0 at all 1301 window lengths L ∈ [0.5, 7.0] on both fixed-shape spans
  (80 digits, checked at 120 digits). No κ changes. On the targeted spans DH goes 0 → 1 once per off-line pair, through a
  transversal zero crossing (dλ/dL = −0.8 to −3.0), at L* = 3.94 / 4.05 / 4.53 for the 85.70 pair and 4.57 / 4.66 / 5.30 for
  the 114.16 pair (untapered / dh_control's β instrument / cos² taper). Each β threshold falls inside the bracket dh_control
  measured. The crossing is exactly where the off-line pairs' rank-2 term S_off, taken along the crossing eigenvector, cancels
  the line-zero Gram. The threshold moves by 0.6–0.7 in L with the taper. It is a resolution threshold of the instrument. At
  L ≈ 4–5 DH's comb has an entry every 0.01–0.02 in L, 343 of its 548 entries at composite n, so "at a log n" carries no
  information there.
- **(ii)** Pre-registered features are not at log(prime powers):
  - Local minima of the near-zero eigenvalue (ζ: λ₂) have median distance 0.043 (S_T) and 0.044 (S_0) from the nearest
    log p^k. Uniform random points give 0.040. The true comb ranks 10/11 and 6/11 against the 10 shuffled combs.
  - Steepest-descent points rank 7/11 and 4/11.
  - Avoided crossings (all log-gap minima) rank 1/11, but their median distance (0.039, 0.043) is at the uniform level.
    The prediction needed them closer than uniform, so this clause refutes as well.
  - L(η) is the same, except for its 6–7 steepest-descent points on the untapered span, which sit on its own comb entries.
    The shuffled combs show the same thing at their own entries.

  What does hold is mechanical. Every comb entry puts a kink into every eigenvalue track. In log scale the kink is 4–19× the
  background for the near-zero eigenvalues, because they are tiny (10⁻²⁰–10⁻⁶⁵). DH has no Euler product, and its kinks at
  composite entries (n = 6, 12, 14, 18) are larger than at its prime-power entries. The resonances are the comb's entries,
  wherever the comb has support. They are not a property of primes.
- **(iii)** ζ's single negative eigenvector is the mirror mode at every L. cos_s ≥ 0.984 on both spans, rising to
  ≥ 0.9999 by L ≈ 4–5. λ₁(Q_ζ) = −R_pole(L)·Φ with Φ ∈ [0.906, 0.99999] (S_T) and [0.909, 0.9992] (S_0). The pole's own
  Rayleigh quotient sets the negative square at every window.
- **(iv)** Nothing continuous is conserved: λ₁, R_pole, Φ and the margin all vary. The integer κ is conserved.
  - The proposed index excess Ω = κ(Q) − κ(−Pole) stays 0 for ζ and η and jumps 0 → 1 for DH at L*.
  - The pole-blind form (Q_ζ compressed to M0⊥) has κ = 0 at every L, with smallest eigenvalue 2.3·10⁻⁵⁹ (S_T) and
    4.3·10⁻⁵⁶ (S_0), resolved.
  - The literal Navier–Stokes reading works: the "stretching term" S_off (off-line zeros) is the only thing that can raise
    κ, and DH's jump happens exactly where it overtakes the line Gram.

  This is the explicit formula restated, not a new invariant.

The controls show what conservation costs. With the comb removed (arch alone), κ_ζ rises 1 → 7 in six crossings, spaced
≈ 1.00–1.03 in L (2π/τ₀ = 0.999, τ₀ = 6.29 the root of ζ's arch kernel). With the same comb values at shuffled positions,
κ_ζ reaches 8–10 through 9–19 crossings, starting at L ≈ 0.9–2.1. κ_η reaches 2–3. The true comb cancels every archimedean
crossing, to ~10⁻⁶⁰ in 15 directions.

## Crossing / degeneracy table

| object | span | κ along L ∈ [0.5, 7] | crossings: L (κ from→to), slope, notes |
|---|---|---|---|
| ζ (Q), W = Q+Pole, Q on M0⊥ | S_T, S_0 | 1, 0, 0 | none; smallest eigenvalues 1.1e−58, 4.0e−65, 1.1e−58 (S_T); 1.5e−55, 5.2e−62 (S_0) |
| L(η) | S_T, S_0 | 0 | none; λ₁ down to 1.1e−22 (S_T), 5.6e−22 (S_0) |
| DH, standard span | S_T, S_0 | 0 | none (reach 2π·15/L < 85.7 for L > 1.1; no information) |
| DH, targeted at 85.70 (7 cos) | cos² taper | 0 → 1 | **4.533081** (N = e^L = 93.0), dλ/dL = −1.64 |
| | untapered | 0 → 1 | **3.944349** (51.6), −2.96 |
| | dh_control β (their code, fine L) | 0 → 1 | **4.046449** (57.2), ≈ −2.0; their bracket N = 46 no / 100 yes = (3.829, 4.605) ✓ |
| DH, targeted at 114.16 | cos² taper | 0 → 1 | **5.303664** (201.1), −0.83 |
| | untapered | 0 → 1 | **4.572118** (96.7), −1.67 |
| | dh_control β | 0 → 1 | **4.657905** (105.4), ≈ −1.3; their bracket N = 100 no / 185 yes = (4.605, 5.220) ✓ |
| χ₋₄, ζ (W) on targeted spans | all | 0 | none (baselines) |
| ζ arch alone | S_T | 1 → 7 | 1.2721, 2.3009, 3.3264, 4.3506, 5.3743, 6.3980 (spacing 1.024–1.029) |
| | S_0 | 1 → 7 | 1.2393, 2.2443, 3.2475, 4.2507, 5.2544, 6.2589 (spacing 1.003–1.005) |
| η arch alone | S_T / S_0 | 0 → 1 | 2.4975 / 2.4284 |
| ζ shuffled combs (10 seeds) | S_T / S_0 | 1 → 7–10 | 149 / 149 crossings in all, 73–74 % upward; for L ≤ 3.6: median distance 0.035 / 0.046 to log p^k, 0.041 / 0.041 to own entries, median 0.098 / 0.075 after the preceding own entry |
| η shuffled combs | S_T / S_0 | 0 → 2–3 | 23 / 25 crossings, all upward; first at L = 2.95–4.53 |
| ζ sharp avoided crossings (log-gap minimum ≥ log 3 deep), L ∈ [1, 3.6] | S_T | – | 2.765 (16: −0.008), 2.820 (17: −0.013), 3.235, 3.245, 3.250 (25: +0.016…+0.031), 3.435 (31: +0.001), 3.510, 3.520, 3.530 (32: +0.044…+0.064): 4/9 within 0.02 of a log p^k (uniform 26 %; P(≥ 4 of 9) ≈ 0.24) |
| | S_0 | – | 2.765 (16: −0.008), 3.045, 3.060 (23: −0.09, −0.075), 3.315 (27: +0.019), 3.335 (29: −0.032), 3.510 (32: +0.044): 2/6 within 0.02 |

Explicit-formula split at each DH crossing (`targeted_split.json`). Along the crossing eigenvector v,
vᵀ G_line v = −vᵀ S_off v: 0.720 (85.70, cos²), 0.732 (85.70, untapered), 0.227 (114.16, cos²), 0.230 (114.16, untapered).
λ_min(G_line) stays positive throughout (≥ 3·10⁻⁵): the line zeros' Gram is PSD, as it must be. S_off has one significant
negative eigenvalue on each targeted span, −0.85 and −0.31 at L*, growing smoothly with L. The crossing comes from S_off
growing and G_line shrinking as the span resolves the pair. No comb entry enters the balance.

## Objects actually used (and deviations from proposal.md)

- Forms: thesis normalization, identical to mp_window.py and dh_control: Q = Arch − Comb, Pole = 2M0M0ᵀ, generalized
  eigenvalues against Nm = A(0). The arch formulas, kernels, Λ_η (mp_window `lambdas`, copied) and Λ_DH (−f′/f recursion of
  dh_control `common.py`) are the same.
- Spans: S_T = {cos(2πku/L)·cos²(πu/L)}, S_0 = {cos(2πku/L)}, k = 0..15, support |u| < L/2, exactly fixed-shape. A(t),
  M0 and ĝ are closed forms (`core.py`), so the 1301-point sweep could run at 80 digits. This is the one substantive
  deviation from "reuse mp_window.py": its β taper has an absolute width δ = 1/4 and is not fixed-shape, and its tanh-sinh
  quadrature costs ~10 min per L at 60 digits. dh_control's β instrument was rerun exactly (copied code, `dhc/`) only for
  the DH threshold.
- The 6-function thesis span was not run.
- Grid: L ∈ [0.5, 7.0], step 0.005, both spans, 27 forms per L: ζ, W_ζ, ζ on M0⊥, η, DH, arch alone ×2, shuffled ×20.
- Shuffled combs: the values Λ(n)n^{−1/2} were moved by a random permutation of integer labels inside each dyadic block
  (seeds 1001–1010). In L ≤ 3.6, 44–78 % of the shuffled ζ positions stayed on prime powers (η: 20–100 %), because small
  integers are mostly prime powers; this weakens the control at small L.
- κ changes of the controls were located by linear interpolation on the 0.005 grid, not bisected. Only the DH crossings
  were bisected (40 steps, to < 1e−14).

## Gates
- **G1 (explicit formula, S_T).** At L = 2.5, 4, 6, Q + Pole was compared with Σ_{γ>0} 2Re ĝ_iĝ_j:
  - ζ (2000 zeros; the first 400 from mpmath, since lcalc's low zeros are off by 5e−10): max deviation 7.8e−17, 1.2e−17,
    2.3e−18.
  - L(η) (PARI `lfunzeros` of ζ_{ℚ(∛2)}/ζ, 700 zeros to 400): 1.8e−12, 3.2e−13, 3.8e−13.
  - DH (dh_control's zeros to 130, both members of each off-line pair): 7e−10, 3e−11, 6e−12.

  On S_0 the residuals (1.8e−3 for ζ, 2.4e−2 for η, 2.8e−2 for DH) do not depend on L and equal the predicted ĝ ~ 1/γ tail
  of the truncated zero sum (≈ (2/π)·log(T/2π)/T etc.). They pass at the level the zero lists allow (`logs/gate_ef_*.log`).
- **G2 (precision).** dps 80 against dps 120 at every 20th L (66 L per span, ζ/W/M0⊥/η/DH): all eigenvalues agree to
  float64 relative precision (≤ 3.4e−16) with no sign disagreements. The smallest eigenvalue, 3.97e−65, is resolved. dps
  60/100/140 and 240/320 quadrature nodes were compared beforehand (`logs/prec_*.log`).
- **G3 (reproduction).** dh_control's β instrument, rerun at L = 3.83 (N = 46) and 5.22 (N = 185) by interpolation, gives
  DH lowest eigenvalues +0.413 and −0.333. dh_control reported +0.414 and −0.334.

## (ii) Feature statistics in detail (L ∈ [1.0, 3.6], 17 prime powers 3…32; uniform-point median distance 0.0401, 26.2 % within 0.02)

| span, function | type | true: n, median d to log p^k, within 0.02 | shuffled medians (10 seeds) | rank of true / 11 |
|---|---|---|---|---|
| S_T ζ | A (minima of λ₂) | 28, 0.0431, 0.18 | 0.021–0.055 | 10 |
| | B (avoided crossings) | 445, 0.0394, 0.27 | 0.042–0.051 | 1 (but ≈ uniform) |
| | C (steepest descent of λ₂) | 60, 0.0346, 0.30 | 0.019–0.054 | 7 |
| S_0 ζ | A | 29, 0.0444, 0.28 | 0.033–0.058 | 6 |
| | B | 449, 0.0429, 0.25 | 0.045–0.054 | 1 (but > uniform) |
| | C | 56, 0.0377, 0.25 | 0.030–0.050 | 4 |
| S_T η | B / C | 75, 0.0344, 0.27 / 6, 0.0390, 0.17 | 0.032–0.042 / 0.025–0.067 | 4 / 8 |
| S_0 η | B / C | 92, 0.0324, 0.35 / 7, **0.0080, 0.71** | 0.029–0.044 / 0.008–0.083 | 3 / 2 |

For L(η), type A is empty: λ₁ decreases monotonically. Arch alone gives 1–3 features per function, 0.03–0.10 from log p^k.
Full table in `tables.md`. Not pre-registered: the local maxima of λ₂ for ζ (28–29) lie at median distance 0.035 / 0.034,
with 43 % / 34 % within 0.02. That is a weak lean toward the entries, consistent with entries being concave kinks (Λ > 0
pushes eigenvalues down). Minima cannot sit at concave kinks.

Kink test (`kinks.py`, `kinks_shuf.py`, `kinks_dh.py`; jump of d log|λ_i|/dL across L = log n, ±0.03 one-sided fits,
against 300 random L). Near-zero ζ eigenvalues λ₂…λ₉ jump 4.3–19× (S_T) and 4.7–19× (S_0) more at prime-power entries than at
random L, mostly concave. The large eigenvalues λ₁₂…λ₁₆ do not (0.2–1.5×). L(η)'s λ₁ jumps 5× (S_T) and 13× (S_0) at its
entries 7, 13, 19; on S_0 the jumps are convex, because Λ_η(7, 13, 19) = −log p. For the shuffled combs, jumps at their own entries are
0.4–0.9× (S_T) and 0.9–1.8× (S_0) of background, and at prime powers that are no longer entries 0.4–1.9×. Their eigenvalues
are O(1), so a kink is invisible in log scale. DH: λ₁…λ₃ jump 0.3–2.6 at prime-power entries and 1.3–9.7 at composite
entries 6, 12, 14, 18 (larger, eigenvalue by eigenvalue), against a background of 0.05–0.35.

## (iii) Mirror mode and pole, ζ (`analysis_*.json`, `fig_mirror.png`)

| L | S_T: R_pole | λ₁(Q_ζ) | Φ = −λ₁/R_pole | cos_s | S_0: λ₁ | Φ | cos_s |
|---|---|---|---|---|---|---|---|
| 0.5 | 0.974 | −0.883 | 0.9058 | 0.98520 | −0.914 | 0.9094 | 0.98436 |
| 1 | 1.978 | −1.930 | 0.9759 | 0.99586 | −1.987 | 0.9728 | 0.99491 |
| 2 | 4.197 | −4.155 | 0.9898 | 0.99843 | −4.304 | 0.9893 | 0.99873 |
| 3 | 6.957 | −6.931 | 0.9962 | 0.99949 | −7.228 | 0.9958 | 0.99970 |
| 4 | 10.687 | −10.670 | 0.99838 | 0.99981 | −11.227 | 0.99767 | 0.99989 |
| 5 | 16.048 | −16.037 | 0.99935 | 0.99998 | −17.066 | 0.99799 | 0.99992 |
| 6 | 24.090 | −24.090 | 0.99999 | 1.00000 | −25.999 | 0.99859 | 0.99994 |
| 7 | 36.506 | −36.502 | 0.99988 | 0.99999 | −40.043 | 0.99896 | 0.99999 |

The negative square is the pole's square at every L. 1 − Φ is the zero side's energy in the mirror direction. It falls from
0.09 at L = 0.5 to 10⁻³–10⁻⁵ by L = 4–6, not monotonically. The single negative eigenvector never leaves the mirror mode,
so the "one ghost" is the same object at every window length.

## Runtimes (shared machine, load 35–60 from other agents' jobs)
- Sweeps: S_T 1120 s wall on 7 processes (6811 CPU-s, 5.2 s per L for 27 forms at 80 digits); S_0 1054 s (6338 CPU-s).
- dps-120 checks: 119 s and 138 s.
- Targeted DH (float64 closed form): 28–43 s per 1001 L, plus bisection a few s.
- dh_control β bracket: about 100 s per pair.
- Zeros: lcalc 0.4 s, PARI 5 s, mpmath 400 zeros 33 s. Gates: about 20 s per span.
- Total wall about 45 min; experiment start 08:04, sweeps done 08:35.

## Caveats
1. **Fixed-shape trigonometric tapers, not mp_window's β.** κ results are basis-free in the sense that every span gives
   κ = 1/0/0 under RH. The feature locations do depend on the span, and both spans were run for that reason. The thesis span
   was not run.
2. **The feature test is only possible at small L.** It used L ∈ [1, 3.6] (17 prime powers). Above L ≈ 3.6, log p^k are
   denser than any feature width, so "at a prime" carries no information. The pre-registered window had 28–60 features per
   type for ζ, and only 6–7 type-C features for η.
3. **The shuffled control is weak at small L.** 44–78 % (ζ) and 20–100 % (η) of the shuffled positions in L ≤ 3.6 are still prime powers, and
   the shuffled combs break the explicit formula: κ blows up, so their spectra are not near zero. They are therefore not an
   equal-magnitude control for the kink test, and that comparison is reported as such. Uniform points and arch alone are the
   other nulls.
4. **The DH threshold depends on the instrument.** It moves 0.6–0.7 in L with the taper. The hint's "where the reach
   first covers 85.70" is ill-posed on a fixed-shape span, whose reach 2π·15/L falls with L. On targeted spans the reach
   always covers the zero, and the threshold is a resolution threshold.
5. **Eigenvalue magnitudes.** ζ's near-zero eigenvalues (10⁻²⁰–10⁻⁶⁵) are the deep tail of the zero side. Their
   smallness is expected on short windows (§7.12.6) and is not evidence either way. κ for ζ/η at these heights is
   RH-verified territory, so conservation there is a consistency check, not a test of RH.
6. **Not tested.** The DH comb-entry statistics at L ≈ 4–5 (meaningless at that density) and the light-up instrument of
   H7.

## What it means for the hint, in Tom's words

"Prime are resonances.. so the window s make sense" is right in one literal sense. Each comb entry L = log n is a place where
the form changes character: every eigenvalue track kinks there, and the near-zero ("zero-energy") eigenvalues of ζ feel each
prime power far more than background. But the resonances belong to the comb, not to primality. Davenport–Heilbronn
resonates just as hard at 6, 12, 14 and 18, and a shuffled comb resonates at its own positions. κ never changes at any of
them for ζ or L(η). The near-degeneracies, minima and avoided crossings do not sit at log p^k any more than random points do.
"Like 2d naviar stokes" holds in exactly the form the explicit formula already gives. κ is an integer and can only change at
"a zero-energy resonance" (an eigenvalue through zero), which is automatic. The term whose vanishing conserves it, the
"vortex stretching", is the off-line part of the zero side. With it absent (ζ, L(η) here) κ = 1 / 0 at all 1301 window
lengths. With it present (Davenport–Heilbronn) κ jumps once per off-line pair, exactly where that term outweighs the line
zeros on the span: a resolution threshold, L = 3.9–5.3 depending on the taper, not a prime. "Its the photon.. it perfectly
colour balanced": the one negative square is the pole's mirror mode at every L (cos ≥ 0.984, λ₁ = −R_pole to a relative 10⁻³–10⁻⁵).
The arch-alone control shows what the primes do collectively. Without them κ would rise by one per unit of L (one new mode
below τ₀ = 6.29 each time). The comb cancels every one of those archimedean crossings, to 10⁻⁶⁰. That cancellation is the
balance Tom names, and it is RH-strength: it is the explicit formula with all zeros on the line. It is not a per-prime
mechanism this test can see.

## Files
- proposal.md, RESULTS.md, tables.md.
- Code: core.py (closed forms), forms.py, sweep.py, gate_ef.py, get_zeros.sage, fix_zeros.py, targeted.py,
  targeted_analyse.py, targeted_split.py, analyse.py, crossing_stats.py, kinks.py, kinks_shuf.py, kinks_dh.py, maxima.py,
  sharp_ac.py, sharp_list.py, dpscheck.py, plots.py, prec_test.py, time_one.py, tables.py.
- dh_control instrument: dhc/ (common.py, funcs.py, fl_windows.py, jw_copy.py copied unchanged from
  compute/sage/dh_control/; hf_bracket.py new).
- Data: data/sweep_{T,0}.jsonl (full spectra of 27 forms × 1301 L, the ζ mirror data, 30-digit λ₁ and λ₂ strings),
  check120_*.jsonl, targeted_*.jsonl, targeted_crossings.json, targeted_split.json, analysis_*.json, crossing_stats.json,
  kinks*.json, sharp_ac.json, zeros_gate.json.
- Figures: fig_tracks.png (log|λ_i(L)| for ζ, η and DH on both spans, prime-power positions marked), fig_kappa.png (κ(L):
  true comb, arch alone, 10 shuffled combs), fig_dh_targeted.png (DH lowest eigenvalue against L on the targeted spans,
  dh_control bracket and β threshold), fig_mirror.png.
- Logs: logs/.


## The agent's tables.md (verbatim; also `tables.md` in this folder)


### Span S_T (cos^2 taper): kappa along L in [0.500, 7.000] (1301 values, TOL 1e-70)

| form | kappa min..max | first / last | # changes | first changes (L, from->to, d to nearest log p^k, d to own entry) |
|---|---|---|---|---|
| zeta | 1..1 | 1 / 1 | 0 |  |
| W_zeta | 0..0 | 0 / 0 | 0 |  |
| zeta_perpM0 | 0..0 | 0 / 0 | 0 |  |
| eta | 0..0 | 0 / 0 | 0 |  |
| DH | 0..0 | 0 / 0 | 0 |  |
| arch_zeta | 1..7 | 1 / 7 | 6 | 1.2721 1->2 (0.114, -); 2.3009 2->3 (0.097, -); 3.3264 3->4 (0.031, -); 4.3506 4->5 (0.019, -); 5.3743 5->6 (0.022, -); 6.3980 6->7 (0.001, -) |
| arch_eta | 0..1 | 0 / 1 | 1 | 2.4975 0->1 (0.067, -) |
| zeta_shuf1 | 1..8 | 1 / 8 | 17 | 0.9219 1->2 (0.177, 0.177); 1.6459 2->3 (0.036, 0.036); 1.9260 3->4 (0.020, 0.020); 2.0724 4->5 (0.007, 0.007); 2.2224 5->6 (0.025, 0.025); 2.5666 6->7 (0.002, 0.002); ... |
| eta_shuf1 | 0..3 | 0 / 3 | 3 | 3.7806 0->1 (0.019, 0.048); 6.0123 1->2 (0.001, 0.037); 6.8231 2->3 (0.000, 0.012) |
| zeta_shuf2 | 1..8 | 1 / 7 | 18 | 1.4799 1->2 (0.094, 0.130); 1.6482 2->3 (0.039, 0.039); 2.0383 3->4 (0.041, 0.041); 2.1888 4->5 (0.008, 0.008); 2.3932 5->6 (0.005, 0.172); 2.4801 6->5 (0.082, 0.085); ... |
| eta_shuf2 | 0..2 | 0 / 2 | 2 | 4.5264 0->1 (0.038, 0.027); 6.4185 1->2 (0.000, 0.010) |
| zeta_shuf3 | 1..8 | 1 / 7 | 14 | 1.4799 1->2 (0.094, 0.130); 1.6482 2->3 (0.039, 0.039); 2.0386 3->4 (0.041, 0.041); 2.1885 4->5 (0.009, 0.009); 2.3892 5->6 (0.009, 0.009); 2.5599 6->7 (0.005, 0.079); ... |
| eta_shuf3 | 0..3 | 0 / 3 | 3 | 3.5487 0->1 (0.062, 0.217); 6.0774 1->2 (0.007, 0.007); 6.6829 2->3 (0.002, 0.019) |
| zeta_shuf4 | 1..8 | 1 / 7 | 18 | 1.4220 1->2 (0.036, 0.036); 1.5531 2->3 (0.056, 0.056); 1.8229 3->4 (0.123, 0.123); 2.0739 4->5 (0.006, 0.123); 2.2130 5->6 (0.016, 0.016); 2.2233 6->5 (0.026, 0.026); ... |
| eta_shuf4 | 0..2 | 0 / 2 | 2 | 4.0753 0->1 (0.002, 0.015); 6.1030 1->2 (0.004, 0.009) |
| zeta_shuf5 | 1..8 | 1 / 8 | 9 | 2.1108 1->2 (0.031, 0.165); 2.1808 2->3 (0.016, 0.217); 2.2970 3->4 (0.100, 0.101); 2.4601 4->5 (0.062, 0.062); 2.8078 5->6 (0.025, 0.025); 3.4524 6->7 (0.013, 0.013); ... |
| eta_shuf5 | 0..2 | 0 / 2 | 2 | 3.0296 0->1 (0.085, 0.189); 6.3879 1->2 (0.003, 0.013) |
| zeta_shuf6 | 1..8 | 1 / 8 | 15 | 1.4220 1->2 (0.036, 0.036); 1.5531 2->3 (0.056, 0.056); 1.8155 3->4 (0.130, 0.024); 2.0254 4->5 (0.054, 0.234); 2.5922 5->6 (0.027, 0.027); 2.6674 6->5 (0.102, 0.028); ... |
| eta_shuf6 | 0..2 | 0 / 2 | 2 | 4.3233 0->1 (0.033, 0.019); 6.2821 1->2 (0.011, 0.008) |
| zeta_shuf7 | 1..9 | 1 / 9 | 16 | 0.9219 1->2 (0.177, 0.177); 1.4941 2->3 (0.108, 0.108); 1.8695 3->4 (0.076, 0.078); 2.1901 4->5 (0.007, 0.111); 2.2345 5->4 (0.037, 0.068); 2.4003 4->5 (0.002, 0.098); ... |
| eta_shuf7 | 0..2 | 0 / 2 | 2 | 4.3913 0->1 (0.003, 0.063); 6.5294 1->2 (0.003, 0.003) |
| zeta_shuf8 | 1..8 | 1 / 7 | 14 | 1.4799 1->2 (0.094, 0.130); 1.6483 2->3 (0.039, 0.039); 2.0543 3->4 (0.025, 0.108); 2.1937 4->5 (0.003, 0.204); 2.5882 5->6 (0.023, 0.051); 2.6400 6->5 (0.075, 0.001); ... |
| eta_shuf8 | 0..3 | 0 / 3 | 3 | 3.2938 0->1 (0.002, 0.073); 6.3346 1->2 (0.001, 0.003); 6.9748 2->3 (0.000, 0.001) |
| zeta_shuf9 | 1..8 | 1 / 7 | 10 | 0.9219 1->2 (0.177, 0.177); 1.4930 2->3 (0.107, 0.107); 2.0448 3->4 (0.035, 0.099); 2.4941 4->5 (0.071, 0.071); 3.1284 5->6 (0.007, 0.007); 3.8373 6->7 (0.013, 0.034); ... |
| eta_shuf9 | 0..2 | 0 / 2 | 2 | 4.2303 0->1 (0.026, 0.011); 6.0366 1->2 (0.001, 0.023) |
| zeta_shuf10 | 1..9 | 1 / 9 | 18 | 0.9219 1->2 (0.177, 0.177); 1.4930 2->3 (0.107, 0.107); 1.9098 3->4 (0.036, 0.036); 1.9763 4->3 (0.030, 0.030); 2.0217 3->4 (0.058, 0.076); 2.1943 4->5 (0.003, 0.108); ... |
| eta_shuf10 | 0..2 | 0 / 2 | 2 | 4.3834 0->1 (0.011, 0.014); 6.4497 1->2 (0.002, 0.002) |

Feature statistics, L in [1.0, 3.6] (uniform-point null: median distance to nearest log p^k = 0.0401, fraction within 0.02 = 0.262):

| zeta, type | true: n, median d(log p^k), within 0.02, median offset above entry, median d(own entries) [uniform null for own] | shuffled (10 seeds): median d(log p^k) each | rank of true (1 = closest) | arch alone |
|---|---|---|---|---|
| A | n=28, 0.0431, 0.18, 0.062, own 0.0431 [0.0404] | 0.023 0.032 0.039 0.039 0.033 0.055 0.026 0.026 0.021 0.033 | 10 of 11 | n=3, 0.0976 |
| B | n=445, 0.0394, 0.27, 0.067, own 0.0394 [0.0404] | 0.046 0.049 0.048 0.046 0.044 0.051 0.049 0.049 0.042 0.042 | 1 of 11 | n=0 |
| C | n=60, 0.0346, 0.30, 0.062, own 0.0346 [0.0404] | 0.029 0.034 0.036 0.030 0.046 0.054 0.019 0.034 0.040 0.026 | 7 of 11 | n=3, 0.0973 |

| eta, type | true: n, median d(log p^k), within 0.02, median offset above entry, median d(own entries) [uniform null for own] | shuffled (10 seeds): median d(log p^k) each | rank of true (1 = closest) | arch alone |
|---|---|---|---|---|
| A | n=0 | - - 0.061 - 0.085 - - 0.001 - - | - | n=1, 0.0675 |
| B | n=75, 0.0344, 0.27, 0.064, own 0.1006 [0.1295] | 0.036 0.040 0.033 0.042 0.032 0.036 0.041 0.032 0.036 0.039 | 4 of 11 | n=0 |
| C | n=6, 0.0390, 0.17, 0.074, own 0.0620 [0.1295] | 0.037 0.025 0.065 0.029 0.038 0.035 0.041 0.067 0.029 0.029 | 8 of 11 | n=1, 0.0745 |

Mirror mode / pole (zeta): cos_s in [0.985196, 1.000000], cos_w in [0.9543, 0.9820], Phi = -lam1/R_pole in [0.905834, 0.999994], lam1 + R_pole in [1.330e-04, 1.125e-01]; min eigenvalue of Q on M0-perp 2.273e-59 (at L = 6.910); min eigenvalue of W = Q + Pole 1.032e-65 (at L = 6.910).

| L | R_pole | lam1(Q_zeta) | Phi | cos_s | cos_w |
|---|---|---|---|---|---|
| 0.50 | 0.974457 | -0.882697 | 0.90583446 | 0.98519644 | 0.970002 |
| 1.00 | 1.977814 | -1.930198 | 0.97592510 | 0.99586039 | 0.980038 |
| 2.00 | 4.197149 | -4.154539 | 0.98984786 | 0.99842596 | 0.980682 |
| 3.00 | 6.957345 | -6.931102 | 0.99622803 | 0.99948513 | 0.978527 |
| 4.00 | 10.687211 | -10.669938 | 0.99838370 | 0.99981053 | 0.974320 |
| 5.00 | 16.047647 | -16.037285 | 0.99935434 | 0.99997930 | 0.968709 |
| 6.00 | 24.089773 | -24.089540 | 0.99999035 | 0.99999968 | 0.961903 |
| 7.00 | 36.506387 | -36.501854 | 0.99987583 | 0.99999144 | 0.954308 |

### Span S_0 (untapered): kappa along L in [0.500, 7.000] (1301 values, TOL 1e-70)

| form | kappa min..max | first / last | # changes | first changes (L, from->to, d to nearest log p^k, d to own entry) |
|---|---|---|---|---|
| zeta | 1..1 | 1 / 1 | 0 |  |
| W_zeta | 0..0 | 0 / 0 | 0 |  |
| zeta_perpM0 | 0..0 | 0 / 0 | 0 |  |
| eta | 0..0 | 0 / 0 | 0 |  |
| DH | 0..0 | 0 / 0 | 0 |  |
| arch_zeta | 1..7 | 1 / 7 | 6 | 1.2393 1->2 (0.141, -); 2.2443 2->3 (0.047, -); 3.2475 3->4 (0.029, -); 4.2507 4->5 (0.012, -); 5.2544 5->6 (0.002, -); 6.2589 6->7 (0.001, -) |
| arch_eta | 0..1 | 0 / 1 | 1 | 2.4284 0->1 (0.031, -) |
| zeta_shuf1 | 1..8 | 1 / 8 | 15 | 0.8986 1->2 (0.200, 0.200); 1.6135 2->3 (0.004, 0.004); 1.8939 3->4 (0.052, 0.052); 2.0418 4->5 (0.038, 0.038); 2.2219 5->6 (0.025, 0.025); 2.4387 6->7 (0.041, 0.126); ... |
| eta_shuf1 | 0..3 | 0 / 3 | 3 | 3.6744 0->1 (0.039, 0.119); 5.8475 1->2 (0.002, 0.005); 6.6384 2->3 (0.004, 0.013) |
| zeta_shuf2 | 1..8 | 1 / 8 | 13 | 1.4328 1->2 (0.046, 0.177); 1.5872 2->3 (0.022, 0.022); 1.9685 3->4 (0.023, 0.023); 2.1428 4->5 (0.054, 0.054); 2.4198 5->6 (0.022, 0.145); 2.6518 6->7 (0.087, 0.013); ... |
| eta_shuf2 | 0..2 | 0 / 2 | 2 | 4.4028 0->1 (0.008, 0.072); 6.2718 1->2 (0.001, 0.018) |
| zeta_shuf3 | 1..8 | 1 / 8 | 17 | 1.4328 1->2 (0.046, 0.177); 1.5872 2->3 (0.022, 0.022); 1.9687 3->4 (0.023, 0.023); 2.1375 4->5 (0.058, 0.058); 2.4100 5->6 (0.012, 0.012); 2.4826 6->7 (0.082, 0.085); ... |
| eta_shuf3 | 0..3 | 0 / 3 | 3 | 3.4544 0->1 (0.011, 0.122); 5.9113 1->2 (0.006, 0.009); 6.5247 2->3 (0.002, 0.000) |
| zeta_shuf4 | 1..8 | 1 / 8 | 15 | 1.4020 1->2 (0.016, 0.016); 1.4914 2->3 (0.105, 0.105); 1.7551 3->4 (0.146, 0.146); 2.0505 4->5 (0.029, 0.105); 2.3575 5->6 (0.040, 0.127); 3.2048 6->7 (0.014, 0.114); ... |
| eta_shuf4 | 0..2 | 0 / 2 | 2 | 3.9683 0->1 (0.002, 0.057); 6.0467 1->2 (0.004, 0.022) |
| zeta_shuf5 | 1..8 | 1 / 8 | 11 | 2.0951 1->2 (0.016, 0.149); 2.1411 2->3 (0.056, 0.195); 2.2314 3->4 (0.034, 0.167); 2.4123 4->5 (0.014, 0.014); 2.6597 5->6 (0.095, 0.021); 3.2719 6->7 (0.024, 0.024); ... |
| eta_shuf5 | 0..3 | 0 / 3 | 3 | 2.9499 0->1 (0.005, 0.242); 6.2461 1->2 (0.008, 0.002); 6.9365 2->3 (0.002, 0.004) |
| zeta_shuf6 | 1..8 | 1 / 8 | 15 | 1.4020 1->2 (0.016, 0.016); 1.4914 2->3 (0.105, 0.105); 1.7450 3->4 (0.136, 0.047); 1.9612 4->5 (0.015, 0.169); 2.4865 5->6 (0.078, 0.002); 2.5330 6->5 (0.032, 0.032); ... |
| eta_shuf6 | 0..2 | 0 / 2 | 2 | 4.2069 0->1 (0.002, 0.013); 6.1141 1->2 (0.007, 0.002) |
| zeta_shuf7 | 1..9 | 1 / 9 | 18 | 0.8986 1->2 (0.200, 0.200); 1.4619 2->3 (0.076, 0.076); 1.8240 3->4 (0.122, 0.032); 2.3978 4->5 (0.000, 0.095); 2.4590 5->6 (0.061, 0.106); 2.4955 6->5 (0.069, 0.069); ... |
| eta_shuf7 | 0..2 | 0 / 2 | 2 | 4.2781 0->1 (0.012, 0.039); 6.3368 1->2 (0.004, 0.004) |
| zeta_shuf8 | 1..8 | 1 / 7 | 12 | 1.4328 1->2 (0.046, 0.177); 1.5872 2->3 (0.022, 0.022); 1.9877 3->4 (0.042, 0.042); 2.1336 4->5 (0.054, 0.188); 2.6519 5->6 (0.087, 0.013); 3.1176 6->7 (0.018, 0.018); ... |
| eta_shuf8 | 0..3 | 0 / 3 | 3 | 3.2013 0->1 (0.018, 0.066); 6.1946 1->2 (0.002, 0.006); 6.8064 2->3 (0.004, 0.021) |
| zeta_shuf9 | 1..8 | 1 / 7 | 14 | 0.8986 1->2 (0.200, 0.200); 1.4604 2->3 (0.074, 0.074); 1.9691 3->4 (0.023, 0.023); 2.4511 4->5 (0.053, 0.053); 3.0377 5->6 (0.093, 0.053); 3.4032 6->5 (0.031, 0.002); ... |
| eta_shuf9 | 0..3 | 0 / 3 | 3 | 4.1207 0->1 (0.010, 0.084); 5.8829 1->2 (0.000, 0.014); 6.9349 2->3 (0.003, 0.008) |
| zeta_shuf10 | 1..10 | 1 / 10 | 19 | 0.8986 1->2 (0.200, 0.200); 1.4604 2->3 (0.074, 0.074); 1.9071 3->4 (0.039, 0.039); 2.4764 4->5 (0.079, 0.008); 2.5286 5->4 (0.036, 0.036); 2.6187 4->5 (0.054, 0.054); ... |
| eta_shuf10 | 0..2 | 0 / 2 | 2 | 4.2734 0->1 (0.011, 0.044); 6.2741 1->2 (0.003, 0.014) |

Feature statistics, L in [1.0, 3.6] (uniform-point null: median distance to nearest log p^k = 0.0401, fraction within 0.02 = 0.262):

| zeta, type | true: n, median d(log p^k), within 0.02, median offset above entry, median d(own entries) [uniform null for own] | shuffled (10 seeds): median d(log p^k) each | rank of true (1 = closest) | arch alone |
|---|---|---|---|---|
| A | n=29, 0.0444, 0.28, 0.067, own 0.0444 [0.0404] | 0.033 0.033 0.058 0.048 0.035 0.055 0.056 0.036 0.044 0.053 | 6 of 11 | n=3, 0.0476 |
| B | n=449, 0.0429, 0.25, 0.070, own 0.0429 [0.0404] | 0.052 0.045 0.049 0.054 0.054 0.054 0.049 0.054 0.045 0.049 | 1 of 11 | n=0 |
| C | n=56, 0.0377, 0.25, 0.062, own 0.0377 [0.0404] | 0.044 0.030 0.038 0.035 0.050 0.037 0.043 0.040 0.039 0.046 | 4 of 11 | n=3, 0.0419 |

| eta, type | true: n, median d(log p^k), within 0.02, median offset above entry, median d(own entries) [uniform null for own] | shuffled (10 seeds): median d(log p^k) each | rank of true (1 = closest) | arch alone |
|---|---|---|---|---|
| A | n=0 | - - 0.011 - 0.006 - - 0.018 - - | - | n=1, 0.0314 |
| B | n=92, 0.0324, 0.35, 0.068, own 0.0793 [0.1295] | 0.040 0.036 0.029 0.040 0.029 0.042 0.040 0.036 0.040 0.044 | 3 of 11 | n=0 |
| C | n=7, 0.0080, 0.71, 0.068, own 0.0080 [0.1295] | 0.015 0.010 0.020 0.010 0.008 0.021 0.015 0.083 0.028 0.028 | 2 of 11 | n=1, 0.0252 |

Mirror mode / pole (zeta): cos_s in [0.984363, 0.999996], cos_w in [0.9844, 1.0000], Phi = -lam1/R_pole in [0.909374, 0.999158], lam1 + R_pole in [2.251e-02, 1.149e-01]; min eigenvalue of Q on M0-perp 4.339e-56 (at L = 6.910); min eigenvalue of W = Q + Pole 1.103e-62 (at L = 6.910).

| L | R_pole | lam1(Q_zeta) | Phi | cos_s | cos_w |
|---|---|---|---|---|---|
| 0.50 | 1.005225 | -0.914125 | 0.90937377 | 0.98436250 | 0.984363 |
| 1.00 | 2.042191 | -1.986730 | 0.97284241 | 0.99490581 | 0.994906 |
| 2.00 | 4.350402 | -4.303647 | 0.98925269 | 0.99872846 | 0.998728 |
| 3.00 | 7.258555 | -7.227945 | 0.99578299 | 0.99970129 | 0.999701 |
| 4.00 | 11.253701 | -11.227442 | 0.99766668 | 0.99988507 | 0.999884 |
| 5.00 | 17.100335 | -17.066007 | 0.99799250 | 0.99991618 | 0.999914 |
| 6.00 | 26.035526 | -25.998819 | 0.99859014 | 0.99994054 | 0.999936 |
| 7.00 | 40.084643 | -40.042783 | 0.99895571 | 0.99998909 | 0.999981 |
