# level_explicit: the η level's own explicit formula and its dual side (2026-10-24 night)

Levels p = 5003, 20021, 50021, D = −108, η row (= η̄). Data from caches only (`README.md`). Every number names its log.
Run time of everything here: about 15 min wall, mostly `le_dual.py` at 50021.

**Caveats, binding.** Zeros are those of `../forward_zeros` (0 < Im ≤ 40.3, grid box Re s ∈ [−0.993, 2.987]) plus the
zeros of P_D found here with Re w ≥ 5 (Re s ≤ −3), Im ≤ 120. The band −3 < Re s < −0.99 is **not certified** (the QR
evaluation is inaccurate there; see B). Gaussian tests with σ ≤ 1 see only heights ≲ 5, where GRH for L(η) is
known numerically. Parts D and E were not computed (reasons in D, E).

## The claim tested

Λ_S(s) = ∫₀^∞ θ_S t^{s−1}dt = X^sΓ(s)P_S(s), X = √p/2π, P_S = Σ S(n)n^{−s}, S(1) = 6, entire of order 1, with
**Λ_S(s) = +Λ_D(2 − s)** (the measured Fricke sign of `../forward_zeros`: θ_S(1/y) = +y²θ_D(y); the brief's "−" is
rows_afe's ε = −1 written as Λ = Ssum − εDsum), D ≠ S, D(n) = 0 for n ≤ N, first D at N₀ = N + 1 = 47, 186, 464.
Hypothesis (Tom): in the level's own explicit formula the dual side's leading log-derivative −log N₀ turns arch_p into
L(η)'s archimedean term with conductor p/N₀ ≈ |D| = 108.

## B. Derivation: explicit formula of a non-self-dual pair

Let h be even, H(s) := h((s − c)/i) for a centre c ∈ (0, 2), H entire and decaying in vertical strips (Gaussian
h(t) = e^{−t²/2σ²}: H(s) = e^{(s−c)²/2σ²}), ĥ(x) = ∫h(t)e^{−itx}dt. For b > 2 to the right of all zeros of P_S and
a = 2 − b' (b' to the right of all zeros of P_D), the residue theorem on the strip a < Re s < b gives
Σ_ρ H(ρ) = (1/2πi)[∫_{(b)} − ∫_{(a)}] H Λ_S'/Λ_S ds. On the right, Λ_S'/Λ_S = log X + ψ(s) + P_S'/P_S(s).
On the left, Λ_S'/Λ_S(s) = −Λ_D'/Λ_D(2 − s); substituting w = 2 − s,
−(1/2πi)∫_{(a)} H(s)Λ_S'/Λ_S(s) ds = +(1/2πi)∫_{(b')} H(2 − w)[log X + ψ(w) + P_D'/P_D(w)] dw. Hence

  Σ_{ρ ∈ Z(Λ_S)} H(ρ) = A_S + A_D − comb_S − comb_D,

* A_S = (1/2π)∫h(τ)[log X + Re ψ(c + iτ)]dτ, A_D = (1/2π)∫h(τ)[log X + Re ψ(2 − c + iτ)]dτ (shift each line to
  Re = c, resp. 2 − c; ψ has no poles there). arch_p := A_S + A_D. **At c = 1 this is the brief's arch_p,**
  (1/2π)∫h[log(p/4π²) + 2Re ψ(1 + iτ)]. At c = ½ it is (1/2π)∫h[log(p/4π²) + Re ψ(½ + iτ) + Re ψ(3/2 + iτ)].
* comb_S = (1/2π)Σ_n c_S(n) n^{−c} ĥ(log n), c_S = (S·log) ⋆ S^{−1} (term-by-term shift of each n^{−s} H(s)).
  **One-sided**: the self-dual L(η) formula has 2Σ (joint_weil's Comb = 2Σ Λ n^{−1/2}A); here the second copy is not
  there, the left line belongs to D.
* comb_D: D(1) = 0, so normalise by the first term: P_D(w) = D(N₀)N₀^{−w}(1 + R(w)),
  R(w) = Σ_{n>N₀}(D(n)/D(N₀))(n/N₀)^{−w}, and
  −P_D'/P_D(w) = **log N₀** + Σ_λ c̃_D(λ)e^{−λw}, λ in the additive semigroup of {log(n/N₀)}, c̃_D = λ·log*(δ₀ + R) in the
  convolution algebra of measures on [0, ∞). Then
  comb_D = **log N₀ · ĥ(0)/2π** + comb_D^rem, comb_D^rem = (1/2π)Σ_λ c̃_D(λ) e^{−λ(2−c)} ĥ(λ).
  The 2 − s reflection puts the constant log N₀ on the left line with the **same sign as a conductor**, so
  arch_p − log N₀·ĥ(0)/2π has conductor p/N₀: at c = 1 the kernel is log(p/(N₀4π²)) + 2Re ψ(1 + iτ); at c = ½ it is
  log(p/(N₀4π²)) + Re ψ(½ + iτ) + Re ψ(3/2 + iτ) = arch_108's kernel + log(p/108N₀) + Re 1/(½ + iτ).
* For compactly supported ĥ (windows) the λ-sum is finite (λ ≥ k·log((N₀+1)/N₀) after k factors), exact, and equal to
  the contour integral on any line right of all zeros of P_D. For a Gaussian it is evaluated here unexpanded:
  comb_D = −I_{b'} − Σ_{zeros of P_D right of b'} H(2 − w), I_{b'} = (1/2πi)∫_{(b')} H(2 − w)P_D'/P_D(w)dw.

The same bookkeeping on the zero count (argument principle on a rectangle whose left edge is right of all zeros of
P_D): **N_S(T) = (T/π)log(√(p/N₀)·T/2πe) + O(1) + (arg variation of 1 + R on the left edge)**. The conductor is p/N₀,
not p, because arg N₀^{−(b'−it)} = t log N₀ removes T log N₀/2π from the count.

**What the dual side holds** (`dual_<p>.log`):

| p | N | N₀ | log N₀ | log N | log(p/108) | p/N₀ | log(108N₀/p) | D(n)/D(N₀), n = N₀+1… | Σ|D(n)/D(N₀)|(n/N₀)^{−x}, x = 3 / 10 / 40 / 160 |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 47 | 3.850148 | 3.828641 | 3.835662 | 106.447 | 0.01449 | 1, ½, 1, 1, 2, 1, 1, 1, 2, 1.5 | 22.1 / 4.18 / 0.65 / 0.035 |
| 20021 | 185 | 186 | 5.225747 | 5.220356 | 5.222406 | 107.640 | 0.00334 | 1, 1, 1, 1, 1, 3, 1, 2, 1, 1 | 88.6 / 18.3 / 3.77 / 0.66 |
| 50021 | 463 | 464 | 6.139885 | 6.137727 | 6.138067 | 107.804 | 0.00182 | ½ ×9, 1, 1, ½ | 111 / 22.8 / 4.82 / 1.01 |

* log N₀ = log(p/108) + log(108N₀/p), the correction 0.0145, 0.0033, 0.0018 (= O(108/p)).
* The remaining coefficients are **not small**: D(n)/D(N₀) = O(1) for every n > N₀ (D is dense, all residues mod 6),
  the frequencies log(n/N₀) start at 1/N₀ (first c̃_D: 0.0211, 0.0208 at 5003; 0.0054, 0.0107 at 20021; 0.0011, 0.0022
  at 50021), and R is not dominated by its first term until Re w ≈ N₀/… (Σ|R| < 1 only at x ≈ 30, 120, 160).
* **Zeros of P_D (= zeros of Λ_S at s = 2 − w) with Re w ≥ 5, Im ≤ 120** (winding over [5, 640] × (0, 120], Newton,
  |1+R| ≤ 1e−15 at the root): 5003: s = −7.4614 ± 77.9145i (one); 20021: −7.9536 ± 83.0438i, −8.5768 ± 98.7799i;
  50021: none in Re w ∈ [5, 40] (the scan of [40, 640] was still running when this was written; it finishes into `dual_50021.log/json`). So Λ_S has zeros far to the left of the
  strip: the level function is not confined to 0 ≤ Re s ≤ 2 (TowerProbe's `visible_zero_le` assumes 0 ≤ β; these
  zeros have γ² ≫ (β − 5/6)², so its Gaussian weight makes them harmless there).
* The band Re w ∈ [2.95, 5] was scanned with QR (`le_dual.py … qr`); QR fails A-independence there by O(1) (cells
  with winding −1), so that run is void (`dual_5003_with_unreliable_qr_region.*`). Zeros with −3 < Re s < −0.99 are
  therefore not certified. The quick Dirichlet scan `le_scan.py` (17 % truncation at Re w = 3) suggested two at 5003
  with Im ≤ 80; the zero count in A (5003 short by ≈ 2 at T = 30, 40) points the same way.

## A. Zero counts against the conductor (`gauss_<p>.log`)

N_sm(T; C) = (1/π)[T log(√C/2π) + Im log Γ(1 + iT)]; C_eff solves N(T) = N_sm(T; C_eff) (a change of one zero moves
C_eff by the factor e^{2π/T}: 1.87 at T = 10, 1.17 at T = 40). "all" = strip zeros + zeros with Re s < 0 found.

| p | T | η: 0<Re<2 / all | N_sm(108) | N_sm(p/N₀) | N_sm(p) | C_eff η (strip / all) | triv | C_eff triv |
|---|---|---|---|---|---|---|---|---|
| 5003 | 10 | 6 / 6 | 6.00 | 5.97 | 12.10 | 108.3 / 108.3 | 12 | 4698 |
| 5003 | 20 | 16 / 16 | 16.16 | 16.11 | 28.37 | 102.8 / 102.8 | 28 | 4459 |
| 5003 | 30 | 27 / 27 | 27.98 | 27.91 | 46.30 | 87.9 / 87.9 | 46 | 4700 |
| 5003 | 40 | 39 / 39 | 40.89 | 40.80 | 65.31 | 80.2 / 80.2 | 65 | 4765 |
| 20021 | 10 | 6 / 6 | 6.00 | 5.99 | 14.31 | 108.3 / 108.3 | 14 | 16509 |
| 20021 | 20 | 16 / 16 | 16.16 | 16.15 | 32.78 | 102.8 / 102.8 | 32 | 15666 |
| 20021 | 30 | 28 / 28 | 27.98 | 27.97 | 52.92 | 108.4 / 108.4 | 53 | 20363 |
| 20021 | 40 | 40 / 41 | 40.89 | 40.87 | 74.14 | 93.9 / 109.8 | 74 | 19589 |
| 50021 | 10 | 6 / 6 | 6.00 | 5.99 | 15.76 | 108.3 / 108.3 | 15 | 30944 |
| 50021 | 20 | 16 / 16 | 16.16 | 16.15 | 35.70 | 102.8 / 102.8 | 35 | 40205 |
| 50021 | 30 | 28 / 28 | 27.98 | 27.98 | 57.29 | 108.4 / 108.4 | 57 | 47063 |
| 50021 | 40 | 41 / 41 | 40.89 | 40.88 | 79.97 | 109.8 / 109.8 | 80 | 50272 |

(T2 of `../forward_zeros` quotes 41.6 / 66.3 for T = 40; its smooth count carries an extra constant ≈ 1; the main term
here is the one of the derivation.) η: C_eff ≈ 108 (within one zero) at every T at 20021 and 50021 once the Re s < 0
zero at 20021 is counted; at 5003 the strip count falls 1–2 below N_sm(108) for T ≥ 30, consistent with zeros in the
uncertified band −3 < Re s < −0.99. Trivial row: C_eff ≈ p (0.89–1.02 p). Height extension to 60–80 was not done
(the coordinator's instruction: no new zero searches).

## C. The explicit formula, checked (`gauss_<p>.log`, `gauss_<p>.json`)

Zero side: Σ 2Re H(ρ) over the found zeros with Re ρ > −0.99 (Gaussian weight of zeros above height 40 or of the far
zeros: < e^{−700}). Prime side: A_S + A_D + C_S + I_{2.99} with the left line at Re w = 2.99 (Re s = −0.99, inside the
certified QR box), C_S over n ≤ NMAX = 7560, 34275, 214419; "tail" = Σ|terms| over n > NMAX/2 (the truncation error bar).

| p | c | σ | zero side | prime side | residual | C_S tail |
|---|---|---|---|---|---|---|
| 5003 | ½ | 1 | 0.037483 | 0.037483 | −3.0e−13 | 1e−13 |
| 5003 | ½ | 0.5 | 0.000000 | 0.000063 | −6.2e−5 | 3.0e−2 |
| 5003 | ½ | 0.25 | 0.000000 | 0.058 | −5.8e−2 | 15 (not converged) |
| 5003 | 1 | 1 / 0.5 / 0.25 | 0.006786 / 0 / 0 | 0.006786 / 1e−6 / 0.0027 | −9e−14 / −7e−7 / −2.7e−3 | 2e−15 / 4e−4 / 0.2 |
| 20021 | ½ | 1 / 0.5 / 0.25 | 0.037410 / 0 / 0 | 0.037410 / −0 / −0.0096 | −3.9e−13 / 6.2e−7 / 9.6e−3 | 4e−19 / 2e−3 / 16 |
| 20021 | 1 | 1 / 0.5 / 0.25 | 0.006692 / 0 / 0 | 0.006692 / 0 / 0.0028 | −1.2e−13 / 3.3e−9 / −2.8e−3 | 3e−21 / 2e−5 / 0.1 |
| 50021 | ½ | 1 / 0.5 / 0.25 | 0.037410 / 0 / 0 | 0.037410 / 0 / 0.0062 | −4.5e−13 / −8.9e−9 / −6.2e−3 | 5e−27 / 8e−5 / 23 |
| 50021 | 1 | 1 / 0.5 / 0.25 | 0.006692 / 0 / 0 | 0.006692 / 0 / 0.0030 | −1.4e−13 / −2.0e−11 / −3.0e−3 | 1e−29 / 2e−7 / 0.06 |

**The identity holds** to 1e−13 at σ = 1 and to the comb truncation at σ = 0.5. At σ = 0.25 the prime side is not
computable at these NMAX (the comb's Gaussian weight e^{−(log n)²/32} is 0.08 at n = NMAX): reported as not converged.

**The three-way comparison** (centre ½, where L(η)'s formula lives; arch_108 = joint_weil's kernel
log(108/4π²) + 2Re ψ(½ + iτ); comb_η^{1s} = (1/2π)Σ Λ_η(n) n^{−1/2} ĥ(log n), Λ_η from η(6z)η(18z) to NMAX; L(η)'s own
formula checks: zeros 0.037410 = arch_108 − 2comb_η^{1s} = 0.037410 at σ = 1):

| p | σ | arch_p − log N₀ĥ(0)/2π − arch_108 | = Γ-corr (1/2π)∫h Re 1/(½+iτ) | + log(p/108N₀)ĥ(0)/2π | comb_S | comb_η^{1s} | comb_D^lead | comb_D^rem | Γ-corr + comb_η^{1s} + cond | J (dual remainder line integral) |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 1 | 0.34384 | 0.34962 | −0.00578 | −0.05563 | −0.05562 | 1.5360 | 0.28815 | 0.28822 | −0.2882 |
| 20021 | 1 | 0.34829 | 0.34962 | −0.00133 | −0.05562 | −0.05562 | 2.0848 | 0.29267 | 0.29267 | −0.2927 |
| 50021 | 1 | 0.34889 | 0.34962 | −0.00073 | −0.05562 | −0.05562 | 2.4495 | 0.29327 | 0.29327 | −0.2933 |
| 5003 | 0.5 | 0.25869 | 0.26158 | −0.00289 | −0.13709 | −0.13700 | 0.7680 | 0.12173 | 0.12169 | −0.1217 |
| 20021 | 0.5 | 0.26091 | 0.26158 | −0.00067 | −0.13699 | −0.13699 | 1.0424 | 0.12392 | 0.12392 | −0.1239 |
| 50021 | 0.5 | 0.26122 | 0.26158 | −0.00036 | −0.13699 | −0.13699 | 1.2247 | 0.12422 | 0.12422 | −0.1242 |

(At σ = 1, comb_S − comb_η^{1s} ≈ 1e−5 even at 5003: the Gaussian sees n ≲ 20 < N. At σ = 0.25, comb_S ≠ comb_η^{1s}
because the window ends: 5003 −0.170 vs −0.119.)

Reading, exact to the digits shown:
1. **arch_p − comb_D^lead = arch_108 + Γ-corr + log(p/108N₀)ĥ(0)/2π.** The conductor goes from p to p/N₀ exactly; the
   mismatch log(p/108N₀) is 1.4e−2, 3.3e−3, 1.8e−3 (in units of ĥ(0)/2π). What is left is not zero: the level's
   Γ-factor pair is Γ(s)·Γ(2 − s) (centred at 1), L(η)'s is Γ(s)·Γ(1 − s); Γ(2 − s) = (1 − s)Γ(1 − s), and the extra
   factor costs Γ-corr = (1/2π)∫h(τ)·½/(¼ + τ²)dτ = 0.350 (σ = 1), 0.262 (σ = ½), 0.168 (σ = ¼), p-independent.
2. **comb_S = comb_η^{1s}** on the window (c_S = Λ_η for n < N to 9e−16, first difference exactly at n = N₀ = 47, 186,
   464, `gauss_<p>.log`) — but it is **one copy**; L(η)'s formula has two.
3. **comb_D^rem = Γ-corr + comb_η^{1s} + log(p/108N₀)ĥ(0)/2π − (Z_level − Z_η)** with Z_level − Z_η = 1e−4, 0, 0: the dual
   remainder (the frequencies log(n/N₀)) supplies exactly the (1 − s) Γ-correction and the **second (mirror) copy of
   L(η)'s comb**. It is O(1), p-independent in the limit (J = −0.2882, −0.2927, −0.2933 at σ = 1), not a small correction.
4. Hence level explicit formula = L(η)'s explicit formula + (zero-side difference), the conductor supplied by −log N₀,
   the Γ shift and the mirror comb by the rest of the dual side.

## D. The window form corrected — not computed

Q_level = arch_p − comb_S − log N₀·A0 − comb_D^rem on the thesis/cosine spans. Two pieces are exact and cheap:
comb_S = ½·joint_weil's Comb_η on the window (one copy, exactly), and comb_D^lead = log N₀·A0 (the L² Gram). **So the
log(p/108)·Gram term of weight_aspect (2)/(4) is cancelled by the dual's leading term, leaving
log(p/108N₀)·Gram = −0.0145, −0.0033, −0.0018 Gram**. comb_D^rem on windows is a finite exact sum over frequencies
λ < L, but its value is dominated by the zeros of Λ_S far left (a zero at β + iγ contributes up to e^{|β − ½|L}, i.e.
e^{7.96·3.83} ≈ 1e13 times the window's Fourier decay at γ = 77.9 for 5003's −7.46 + 77.91i), and the band
−3 < Re s < −0.99 is uncertified. Computing it needs the binned power-series log of δ₀ + R with an exponential tilt
(≈ 4·10⁶ grid points per level; not attempted in the budget). Matrices, κ's and Frobenius distances: **not computed.**
What weight_aspect (2) compared was W_row = Σ_f w_f W_{L(f)}: each L(f) is self-dual of conductor p, so it carries
two copies of its comb and log p; the level's own Λ_S is not Σ w_f Λ_{L(f)} and its explicit formula is the one above.

## E. Grams with the dual component — reduces to pontryagin_index F

For window test functions A_g(log n) = 0 for n ≥ N (support |t| < L = log N), so the proposed dual component
Σ_{n≥N} A_g(log n) n^{−1/2} B(n)WP_η **vanishes identically**: v_g is unchanged and part E is `../pontryagin_index`
F verbatim (no correspondence; d = 0.77–0.95 vs Q_η). The dual side enters the level's explicit formula only through
log N₀ (a multiple of the Gram) and through frequencies log(n/N₀) < L, which are not of the form log n. Comparison of
those Grams against Q_level: not computed (Q_level not computed, D).

## Existing work read, and how this relates (headers / receipts read; nothing rerun)

* **W1 (proof.md 26806–26845, `277_witness_archimedean_sector.sage`).** Measured, for Γ₀(p)'s Eisenstein scattering
  matrix at s = ½ + ir (weight 0), the Fricke-channel correction to level 1's phase density:
  δ_p^±(r) = (log p)/(2πD)[±2√p(p−1)cos(r log p) − 2p(p − cos 2r log p)] → −(log p)/π per channel, residual
  O(log p/√p) (0.37 → 0.34 of 3log p/(π√p), p = 101…2003); sum channel −2log p/π. Normalisation: a density in r.
  Ours as a density: comb_D^lead enters as kernel −log N₀ under (1/2π)∫h, i.e. density **−log N₀/2π =
  −(log p − log 108)/2π + O(1/N)**: half of one W1 channel in the log p coefficient, and with the +log 108 that W1
  (level 1, no conductor) does not have. W1's O(log p/√p) correction is a single frequency log p (the cos(r log p)
  term: one tooth at n = p of weight p^{−1/2}); our remainder Λ̃_D lives on the frequencies log(n/N₀) ∈ (0, ∞), is O(1)
  and p-independent (point 3 of C). **Not the same object, and W1's correction is not our Λ̃_D.** Both say the same
  thing about log p: raising the level adds its own conductor divergence; in the η level it is removed by the dual's
  vanishing window, which leaves −log(p/N₀) = −log 108 + O(1/N).
* **Bridge (1), `PhotonLevelSignal.norm_F_sub_R_le`.** Photon prefactor: λ^{s−2}X_Q^{s−1}/X^s with λ = √(Q/q), X = √q/2π,
  X_Q = √Q/2π equals **2π q^{1−s}Q^{s−3/2}**, modulus 2π q^{1−σ}Q^{σ−3/2}: the p^{1−σ} of `CMStripLevel`'s scope note
  (q = p), log-derivative −log q + log Q + …. η analogue: F(s) = Λ_S(s)/(6X^sΓ(s)) = X^{2−2s}Γ(2−s)/Γ(s)·P_D(2−s)/6
  and P_D(2−s) = D(N₀)N₀^{s−2}(1 + R(2−s)), so
  **F(s) = (D(N₀)/6N₀)·((p/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1 + R(2−s))**: the q^{1−s} becomes (q/N₀)^{1−s} ≈ 108^{1−s}
  (no blow-up on σ < 1), and the log-derivative's −log q becomes −log(q/N₀) = −log|D| + O(108/p). **The conductor
  cancellation measured here is implied by (1) with D's window** (it is the leading term N₀^{s−2}); the part C
  explicit formula is the logarithmic derivative of this identity integrated against H, read on the zero side. What
  (1) does not give for η: for the photon, the dual is L(η₀, s−1) exactly (weight-1 functional equation); for η, 1+R(2−s)
  is not a known L-function, and C measures that its log-derivative supplies Γ(1−s)/Γ(2−s) and L(η)'s comb at 1−s
  (equivalently 1 + R(2−s) ≈ const·L(η, 1−s)/(1−s) in the front, as F → L(η) and L(η)'s functional equation require).
* **(2) `PhotonRenorm.lean`**, R = F + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s): the trivial row, where D = S and the dual must be
  *removed*. For η nothing is removed: the dual is the whole of F in reflected form. Same split, opposite use.
* **(3) `Window.inverse_window`, `WeilWindow.vonMangoldtOf`**: confirmed numerically, c_S = Λ_η below N to 9e−16 and
  differing first at N₀. D has no Dirichlet inverse (D(1) = 0); its "1/L" is the generalized series in (n/N₀)^{−w},
  outside inverse_window's scope.
* **(4) `HalfConnect.signalShift_tendsto`** (Re s = 3): not tested here.
* **`TowerProbe.lean`**: the same kind of identity (residue theorem over the level's zeros, weight e^{(ρ−5/6)²}x^ρ);
  C gives its `rest_p` explicitly (A_S + A_D − comb_S − log N₀ĥ(0)/2π − comb_D^rem). Its `visible_zero_le` assumes
  0 ≤ β; the η level has zeros with β < 0 (−0.0705 + 34.57i at 20021; the far zeros of B).
* Thesis scripts (headers read): 70 (Poisson dual = Fricke at p = 167: the W behind D), 247 (Ihara/graph explicit
  formula on T₂ at 167, integer geodesic counts), 371, 198, 12 (ζ's Weil form, zero side vs prime side), 211 (L(E, s),
  weight-2 Γ in analytic normalisation): none computes the η level's dual log-derivative or its explicit formula over
  its own zeros. Side session `prolate_gate127`: `afe_test/afe_zeros.sage` are the split-Mellin evaluation that
  rows_afe → fz_common.QR inherit (reused here), photon_renorm*/photon_xi_* are the trivial-row (photon) tower
  (headers only read; RESULTS.md beside them not read in the budget). `rows_inverse.py` not read; C's c_S check is
  the same locality statement.

## Verdicts

* **Does the level's own function carry L(η)'s archimedean term with conductor |D| = p/N through the dual's vanishing
  window?** **Yes for the conductor, exactly**: the dual's leading log-derivative is log N₀, N₀ = N + 1, and
  arch_p − log N₀·ĥ(0)/2π has conductor p/N₀ = 106.4, 107.6, 107.8 (log-mismatch with 108: 0.0145, 0.0033, 0.0018);
  the zero counts follow conductor ≈ 108 (C_eff 108 ± one zero at 20021, 50021). **No for the Γ-factor**: the level's
  pair is Γ(s)Γ(2−s), L(η)'s Γ(s)Γ(1−s); the difference (Γ-corr = 0.17–0.35 on Gaussians, p-independent) and the
  second copy of L(η)'s comb are carried by the rest of the dual side (comb_D^rem), measured to 1e−5–1e−9. The level's
  explicit formula equals L(η)'s, term for term, once comb_D is split as log N₀ (conductor) + rest (Γ shift + mirror comb).
* **Explicit formula of the level:** verified to 1e−13 (σ = 1) at all three levels and both centres; σ = 0.25 not
  computable at these NMAX.
* **weight_aspect item (2)/(4): superseded** as a statement about the level. Its log(p/108)·Gram term is the
  conductor of the family sum Σw_f W_{L(f)} (conductor p, self-dual); in the level's own formula the same log p is
  cancelled by the dual's log N₀ to log(p/108N₀)·Gram. Its Γ-shift item is replaced by the smaller Re 1/(½ + iτ)
  correction at centre ½ (which the dual remainder then pays). Window-form matrices (D) and Grams (E): not computed;
  E is identical to pontryagin_index F because the dual component vanishes on windows.
