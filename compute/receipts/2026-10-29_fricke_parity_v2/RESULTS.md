VERDICT: POS by the registered rule, and empty: the free-coefficient fits reach the float floor (d ≈ 1.5e−15) at all three levels, but the random control fits identically, so they carry no Brandt information. NEG on every informative variant. The fixed maps (complex time, heat, multi-prime) stay at d ≥ 0.39, and the control does as well or better. The window-limited several-primes orbit is rank-capped at 1013 (d = 0.54).

# exp_fricke_parity_v2 — RESULTS (2026-10-29, run 15:01–15:12 EDT)

Tom: "the fricke parity gram might not be done properly with the shift or complex time or the same proof harness".
The proposal (registered 15:02, before any run) is `proposal.md`. Numbers are in `data/fits.json` and `data/fits.log`, the
odd-span Q^(X) is in `data/qx_<p>.{npz,json,log}`, and the summary is `tables.md`.

## Gates
- **Spectral data.** At 1013 and 5003 the data were rebuilt from the cached Brandt matrices: M_q symmetric exactly; Σ w_f = 6;
  photon overlap 0; P*M_qP = Σ w_f a_f(q) to 0 (q = 2, 3, 5, 7), with S(7) = −6 = 6a_η(7); eigen-residual ≤ 3e−11;
  W-sign |ε_f| = 1 exactly. W = −1 carries 36 / 194 forms and weight 3.0 of 6, as `‖e₊‖ = ‖e₋‖` in 2026-10-26.
  At 20021 the data are `brandt_decomp_20021.npz`: Σ w = 6 and Ramanujan max 0.999. There is no W at 20021, so that level is unsplit only.
- **Targets.** Q_η (odd, 40-digit `fpw_<N>.json`) has lowest L²-eigenvalues 2.560 / 0.0847 / 7.17e−7, the 2026-10-26 values.
  pcore's float Q_η on the rebuilt sine span agrees with it to 2.5e−14 / 3.0e−14 / 3.3e−14 relative.
- **Rank cap reproduced.** The single-prime window orbit {T(2^j)P : 2^j < N} gives d = 0.781 / 0.623 / 0.381 at N = 9 / 46 / 185
  (ranks 4 / 6 / 8). These equal the 2026-10-26 floors d(M).

## The shift: Q^(X) on the odd span (a = L/2)
| p | Q^(2.5) λ_min | Q^(3.5) | Q^(5) | Q_η |
|---|---|---|---|---|
| 1013 | 2.801 | 2.799 | **−14.76** (1 negative) | 2.560 |
| 5003 | 2.081 | 2.081 | **−1512.6** (1 negative) | 0.0847 |
| 20021 | 1.765 | 1.765 | 1.765 | 7.2e−7 |

Q^(2.5) and Q^(3.5) are positive definite at all three levels. The X = 5 negative square at 1013 and 5003 is the
positive_chase one (far-left zeros). On the odd span Q^(X) is not close to Q_η at 20021 (1.765 against 7e−7): the λ_min
convergence that positive_chase measured on cosine/thesis spans does not show on the sine span at these supports.

## Fits (d = relative Frobenius residual of the best fit)
Ranges are over rows (η unsplit; η W = −1 at 1013 and 5003) and metrics (Eichler, pencil Pen₂). Brandt and control are given separately.

| variant | 1013 (N = 9) | 5003 (N = 46) | 20021 (N = 185) | rank of family | control |
|---|---|---|---|---|---|
| (1a) real time e^{itH₂}P, free coeff., target Q_η | 1.4e−15 | 1.5e−15 | 1.6e−15 | 30–34 | identical |
| (1b) imaginary time e^{−βH₂}P, free | 1.4e−15 (*) | 1.5e−15 (*) | 1.6e−15 (*) | 15–16 | identical |
| (1c) complex time e^{i(t+i/2)H₂}P, free | 1.4e−15 | 1.5e−15 | 1.6e−15 | 30–33 | identical |
| (3b) T(2^a3^b5^c7^d)P, exps ≤ 3, no window, free | 1.4e−15 | 1.5e−15 | 1.6e−15 | 36–256 | identical |
| (3a) same, window n < N (the Lean clause), free | **0.54** | 1.5e−15 | 1.6e−15 | 8 / 28 / 63 | identical |
| (2)+(1)/(3b) the same families against Q^(2.5), Q^(3.5) | float floor | float floor | float floor | as above | identical |
| (2) against Q^(5) | 0.37 (floor = its negative part) | 0.54 (same) | float floor | as above | identical |
| (F1) fixed map 2π g(sH₂)P, best c, s | 0.556–0.773 | 0.500–0.619 | 0.539–0.618 | — | 0.534–0.623 / 0.394–0.518 / 0.482–0.588 |
| (F3) complex-time/heat g(sH₂)e^{−βsH₂}P, best c, s, β | 0.553–0.756 | 0.471–0.567 | 0.533–0.597 | — | 0.534–0.590 / 0.394–0.511 / 0.482–0.546 |
| (F4) Σ_{n<N} g(s log n) n^{−½} T(n)P, 7-smooth n | 0.782–0.809 | 0.661–0.697 | 0.713–0.729 | — | 0.802 / 0.658–0.683 / 0.733–0.743 |
| (F1, F3) against Q^(2.5), Q^(3.5) | 0.56–0.78 | 0.445–0.589 | **0.392**–0.512 | — | 0.534–0.641 / 0.352–0.490 / 0.311–0.466 |
| (F1, F3, F4) against Q^(5) | 0.79–0.88 | 0.75–0.79 | 0.39–0.66 | — | similar |

(*) For imaginary time the analytic d is at the float floor (numerical rank 16 ≥ 15). The explicit float64 construction does
not reproduce it: its residual is 0.2 … 6e4. The heat family is too ill-conditioned (singular values down to 1e−12 of the
largest) for a usable float realisation. Real and complex time reproduce explicitly (residual ≤ 7e−15).

**Signatures.** Every explicitly built fit that reaches the floor has inertia (15, 0, 0), so it is PSD. The pencil Grams are PSD
too, because P_η is photon-free and 8 − a_f(2)² ≥ 0 on cusp forms. Π₁ therefore holds with zero negative squares, and a target
with a negative square (Q^(5) at 1013, 5003) cannot be realised in either metric. The rank-capped fits have inertia
(r, 15 − r, 0).

## What this says
1. **The free-coefficient fits are a tautology, and Tom's suspicion about the harness is right in one sense.** The
   2026-10-26 refutation of `FrickeParityGram` was the rank cap M (powers ℓ^j < N) and nothing else. Any family whose cyclic
   span has ≥ 15 directions realises every positive definite 15 × 15 target exactly. That covers the unitary flow
   e^{itH_ℓ}P, its complex-time continuation, the unrestricted Hecke monoid of {2, 3, 5, 7}, or a random symmetric operator.
   The control reproduces each Brandt d to the last digit. This is the statement "a Gram of free coefficients and rank ≥ 15
   is a tautology" (`PencilGaps` note, 2026-10-26), now measured.
2. **The window clause still bites at the bottom level.** The several-primes orbit restricted to n < N (Lean's `ℓ^j < N`,
   extended to 7-smooth n) has 8 vectors at N = 9, so d = 0.54 at 1013. It fits at 46 and 185 (ranks 28, 63), again
   identically for the control.
3. **The informative variants fail.** These are the fixed maps, which pair the test function with the Brandt spectrum through
   functional calculus (g(sH)P, its heat/complex-time weight, and the multiplicative Σ g(log n)n^{−½}T(n)P). They do not fit
   the odd window form: d ≥ 0.39 at every level, target and metric. The random spectrum in the Ramanujan band does as well
   or better (down to 0.31), so the Brandt spectrum carries no extra alignment with Q_η or Q^(X) on the odd span.
4. **The shift does not change the picture.** Q^(2.5) and Q^(3.5) are PD on the odd span at all three levels, so the free fits
   are exact, and the fixed maps sit at 0.39–0.78. At X = 5 the far-left negative square blocks every realisation (d = 0.37, 0.54).
5. **Lean.** `windowPositive_of_eichlerRealisation` and `kernel_posSemidef` are consistent with all of this. An Eichler
   realisation exists for a PD target with free vectors, and that existence is equivalent to the positivity it would prove.
   So the realisations found here are not independent evidence for `WindowPositive`. `FrickeParityGram` as written (with
   `ℓ^j < N`) stays false at every level by rank.

## Registered predictions, scored
- **Free fits at the float floor at all levels, control identical:** held.
- **(3a) capped at 1013 with d ≈ 0.54, fitting at 46 and 185:** held (0.540).
- **Q^(X) negative square ⇒ d equals its negative part, in both metrics:** held (X = 5 at 1013 and 5003). The proposal did not
  predict that Q^(2.5) and Q^(3.5) would be PD; they are.
- **Fixed maps d ≥ 0.3, Brandt and control alike:** held (minimum 0.392 Brandt, 0.311 control).
