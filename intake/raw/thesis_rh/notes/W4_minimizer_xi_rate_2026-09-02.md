# W4 — Connes chain A, step (ii): the rate at which the minimizer's transform converges to Xi

Drive W4, 2026-09-02. Angle: Connes' chain A (Connes-van Suijlekom), the one sharp open
statement being SS6.6(ii) (theta_lambda ~ k_lambda, "close enough to transfer" Fact 6.4's
convergence). Corpus stood on: `lean_rh_final/CONNES_SPEC_2026-08-31.md` (read whole),
`lean_rh_final/RiemannHypothesis/ConnesChainA.lean` (read whole),
`lean_rh_final/RiemannHypothesis/HurwitzZeros.lean` (read whole — Hurwitz's zeros-of-limits
theorem is PROVED in-tree, `hurwitzOnLine_holds`), `PinningWire.lean` (read whole),
`LevyEnergy.lean`/`GroundState.lean`/`Oscillator.lean` headers, `sage/263_emap_radical_test.sage`
(read whole), `sage/268_minimizer_vs_goldstone.sage` (read whole),
`sage/269_goldstone_stability_three_ways.sage` (read whole), proof.md H-267/268/269/270/271/272
(read in full at the cited line ranges).

## 1. The exact logical requirement (read off `HurwitzZeros.lean`, not paraphrased)

`ConnesChainA.HurwitzOnLine` (proved by `hurwitzOnLine_holds`) is:

```
∀ (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
  (∀ n, Differentiable ℂ (f n)) → Differentiable ℂ g →
  (∀ᶠ n in atTop, ∀ z, f n z = 0 → z.im = 0) →
  TendstoLocallyUniformly f g atTop →
  g ≠ 0 →
  ∀ z, g z = 0 → z.im = 0
```

Two hypotheses carry the whole weight:

* **eventually-real zeros** of `f n` (a discrete sequence, `n : ℕ`) — this is exactly
  Theorem 6.1's output, which the tree's SS6.6(i) route produces via `FaithfulDescent`'s
  antecedent: `∃ Λ₀, ∀ lam > Λ₀, Function.Injective (weil lam) ∧ (argmax is index 0, even
  parity)` — eventual simplicity + eventual evenness of the bottom eigenvector.
* **`TendstoLocallyUniformly f g atTop`** — uniform convergence on *every* compact subset
  of ALL OF ℂ, no strip restriction baked into the Lean statement. Since any compact set
  sits inside some rectangle `|Re tau| <= T, |Im tau| <= sigma0`, this is equivalent to:
  for every `sigma0, T > 0`, `sup` over that rectangle of `|f_n - g| -> 0`. Connes' Fact 6.4
  ("k_lambda-hat -> Xi uniformly on compact substrips") is worded exactly to match this.

**Which object must converge to which, in which norm:** the SEQUENCE that must satisfy both
hypotheses is `f_n := ghat_{x_n}` (the Fourier transform of the ACTUAL minimizer at level
`x_n`, i.e. Connes' `theta_lambda`, NOT his prolate object `k_lambda`) and the LIMIT must be
`g := c * Xi` for the fixed normalizing constant `c`. Fact 6.4 is proved for `k_lambda`, not
for `theta_lambda`; SS6.6(ii) is exactly the missing step "`theta_lambda` inherits `k_lambda`'s
convergence" — and Hurwitz needs the convergence STATED FOR `theta_lambda` (the object whose
zeros SS6.6(i)/Theorem 6.1 makes real), not for `k_lambda`. So SS6.6(ii) is NOT optional
scaffolding around Fact 6.4: it is the load-bearing step that hands Hurwitz its `g` via the
right `f_n`. The convergence needed is `TendstoLocallyUniformly`, i.e. LOCALLY UNIFORM
(sup-norm on compacts), not L^2 — a strictly stronger statement than an L^2/energy bound, which
is exactly why 268's L^2 overlap measurement is not yet Hurwitz's hypothesis and a transfer
estimate (Section 2) is the actual content owed.

**Object correspondence, read off our own machinery, not asserted:**

| Connes | ours |
|---|---|
| `theta_lambda` (actual extremal eigenvector at scale lambda) | `g_x` (263's `minimizers_mp`, cosine basis N=28, the level-x Weil form's bottom eigenvector) |
| `k_lambda` (his prolate/concentration object, proved `k_lambda-hat -> Xi`) | `Phi . 1_I` (Polya's kernel Phi cut to the window I = (-a,a), a = log(x)/2 — H-270: `2Phi = -1/2 . A-dagger A . K`, the theta-kernel Casimir) |
| Fact 6.4 (PROVED, quantitative rate) | the TAIL term: `W(tail) = W(2Phi . 1_{I^c})`, measured directly (269-C): `8.137e-9` at x=5, `1.098e-13` at x=7 |
| SS6.6(ii) (OPEN, unquantified) | the INTERIOR residual: `1 - |cos(angle(g_x, 2Phi))|` (268), measured `~ x^{-2.3}` across x=3..7 |

## 2. No circularity in the radical identification (task's explicit check)

`W(Phi) = 0` and more strongly `B(Phi, h) = 0` for every window `h` (Phi is in the radical of
the Weil form) hold **UNCONDITIONALLY** — verified in-tree to 1e-20/1e-32 (268/269) via the
explicit formula applied to `g = Phi`: the zero-side sum is `Sum_rho Xi(gamma_rho) * hhat(gamma_rho)`,
and `Xi(gamma_rho) = xi(rho) = 0` **for every nontrivial zero rho, on or off the line** — this
is the definition of "nontrivial zero", not a consequence of RH. So the radical identification,
and hence the whole `g_x = c*Phi + r_x` decomposition below, uses NOTHING about the location of
the zeros. No circularity.

## 3. The decomposition and the derived rate (Cauchy-Schwarz, explicit constants)

Since `g_x` is supported on `I = (-a,a)` and `2Phi`'s cosine transform is `Xi` EXACTLY
(unwindowed, over all of R):

```
ghat_x(tau) - c*Xi(tau) = FT[g_x - c*2Phi](tau) = FT[r_x](tau) - FT[c*2Phi*1_{I^c}](tau)
```

where `r_x := (g_x - c*2Phi)*1_I` is the interior residual and the second term is minus the
truncation tail. Cauchy-Schwarz against the weight `exp(2*sigma0*|w|)` on each piece's support
gives, for `|Im tau| <= sigma0`:

```
|FT[r_x](tau)|   <= ||r_x||_{L2(I)}   * sqrt( (exp(2*sigma0*a) - 1)/sigma0 )     ~  ||r_x||  * x^{sigma0/2}/sqrt(sigma0)
|FT[tail](tau)|  <=~ ||tail||_{L2}    * x^{sigma0/2}   (tail's own super-exponential decay
                                                         dominates the weight for a >~ 2)
```

so

```
sup_{|Im tau| <= sigma0} |ghat_x(tau)/c - Xi(tau)|  <~  C(sigma0) * x^{sigma0/2} * ( ||r_x||_{L2(I)} + ||tail||_{L2} )
```

**With the measured rates** `||r_x||_{L2(I)} ~ sqrt(2*(1-|cos theta_x|)) ~ x^{-1.15}` (from
268's `1-|cos| ~ x^{-2.3}`) and `||tail||_{L2}` three-plus orders smaller at every measured x
(269: sqrt(4.528e-9)=6.7e-5 at x=5 vs ||r_x|| = sqrt(4.15e-3) = 0.064; sqrt(5.257e-14)=2.3e-7
at x=7 vs ||r_x|| = sqrt(1.93e-3) = 0.044), **the interior residual dominates the bound**, so:

```
sup_{|Im tau| <= sigma0} |ghat_x(tau)/c - Xi(tau)|  ~  x^{sigma0/2 - 1.15}
```

This converges (as x -> infinity, sigma0 fixed) iff `sigma0 < 2.30`. **This is a genuine,
named limitation of THIS bound** (Cauchy-Schwarz is lossy; the L2 rate on `r_x`, transferred to
sup-norm through the crude Gaussian weight, buys only a finite range of strip widths) — not
necessarily a limitation of the true rate. Numbers below test this law directly by evaluating
`ghat_x` at genuinely complex tau (closed form: `ghat_x` is a finite sum of `sinc`-type terms,
entire, computable exactly) against `Xi` (via mpmath's zeta/gamma, entire continuation), rather
than inferring it from the L2 proxy.

## 4. Registered predictions (BEFORE the run — verbatim, unchanged from dispatch)

* **P-W4a**: `sup_{|Im tau|<=sigma0, |tau|<=T} |ghat_x(tau)/c - Xi(tau)|` decays like the
  derived law `x^{sigma0/2 - 1.15}` for `sigma0 = 0.25, T = 30`, computed at x = 3..7 from
  263's minimizers (closed-form finite cosine-basis sum for `ghat_x` at complex tau).
* **P-W4b**: the real-zeros property of `ghat_x` on `|tau| <= 10x` holds at every x in the
  grid; test for complex (non-real) zeros of the entire function `ghat_x` directly — falsifier
  is a genuine complex root found by grid-modulus-minimum + Newton search that does not
  collapse onto the real axis.

## 5. Instrument

`sage/280_minimizer_xi_convergence_rate.sage` — `sage -python`, mpmath dps=30, single process,
reuses `263.minimizers_mp` (N=28, dps=40) and 268/269's `Phi`/`gPhi`/`ghat_cos` machinery
extended to complex `tau`. Receipt `sage/_out/280_minimizer_xi_convergence_rate.json`.

## 6. Results

**Run outcome: TIMED OUT after level x=3 only** (`sage/_out/280.stdout.txt`: `EXIT:124`,
361.6s consumed by x=3 alone against the 580s budget — `minimizers_mp(3, N=28, dps=40)` plus
the complex-tau/Xi evaluation grid is far slower than 268's per-level cost, apparently
dominated by repeated `mp.zeta` calls at dps=30 for the strip-error grid). Per the
coordinator's explicit instruction, **no further run was launched**; x=4..7 are UNTESTED by
this instrument (P-W4a as registered — "decay in x" — is therefore not directly verified;
only the x=3 point and the bound's validity are established here). The underlying rate
ingredients (`||r_x|| ~ x^{-1.15}`, `||tail|| ~ x^{-...}`) remain grounded in the
already-sealed 268/269 receipts across x=3..7 (Section 3), not in this script.

### P-W4a (x=3 only): the Cauchy-Schwarz bound HOLDS with room to spare

`a(3) = log(3)/2 = 0.549306` (exact), `||r_3||_{L2(I)} = sqrt(0.0142468) = 0.119360`.

| sigma0 | measured sup-error (13-pt Re-grid, Re<=30) | argmax Re tau | derived C-S bound | ratio measured/bound |
|---:|---:|---:|---:|---:|
| 0.00 | 0.05069 | 7.5 | 0.12511 | 0.405 |
| 0.25 | 0.05088 | 7.5 | 0.13421 | 0.379 |
| 1.00 | 0.05383 | 7.5 | 0.16880 | 0.319 |
| 2.00 | 0.06384 | 7.5 | 0.23872 | 0.267 |
| 3.00 | 0.08427 | 0.0 | 0.35139 | 0.240 |

The measured sup-error stays below the derived bound at every sigma0 tested, and the SLACK
grows with sigma0 (ratio falls 0.405 -> 0.240): the true error grows much more gently with
strip width than the Cauchy-Schwarz bound's `x^{sigma0/2}` factor predicts (measured growth
factor 0.0843/0.0507 = 1.66 from sigma0=0 to 3, vs the bound's growth factor 0.351/0.125 =
2.81, vs a naive `3^{3/2}` = 5.2). This is a single-x data point: it confirms the INEQUALITY
is not violated and hints the true local-uniform rate may reach past the 2.30 threshold this
argument names, but it cannot confirm or refute the x-asymptotic rate x^{sigma0/2-1.15} —
that requires x = 4..7, not run.

### P-W4b (x=3): NO non-real zeros found — clean positive verdict at this one level

Three real zeros of ghat_3 on [0,30]: **14.13478** (zeta gamma_1 = 14.134725, matches to
4 digits), **21.02687** (zeta gamma_2 = 21.022040, off by 0.005 -- H-268's "degrading with
height" already flagged this), **25.05180** (zeta gamma_3 = 25.010858, off by 0.04). No
sign changes found beyond 25.05 up to tau=30 (zeta gamma_4 = 30.4249 sits just past the grid).

Grid modulus scan off-axis (Re in [0,30] x 40 pts, Im in {0.05,...,1.0}): global minimum
`|ghat_3| = 5.171e-5` at `(Re,Im) = (21.0, 0.05)` -- immediately adjacent to the real zero at
21.027, ratio to the typical on-slice modulus `0.00644`: the expected shadow of a nearby
REAL simple zero, not evidence of a complex one on its own.

**Newton root search, three off-axis seeds, ALL THREE collapse cleanly onto the real axis**
(imaginary parts land at 1e-44 to 1e-61 -- far below the dps=30 noise floor of ~1e-30, i.e.
mathematically exact collapse, not numerical residue):

| seed (Re, Im) | converged root (Re, Im) |
|---|---|
| (17.581, 0.3) | (21.02687, -6.0e-44) |
| (23.039, 0.3) | (25.05180, +5.1e-61) |
| (21.000, 0.05) [the grid minimum] | (21.02687, +3.9e-53) |

**Verdict at x=3: P-W4b holds — no non-real zero of ghat_3 was found anywhere in the probed
box** `Re tau in [0,30], Im tau in (0,1]`. This is genuinely new evidence (a direct complex-plane
search on the object itself, not inferred from the real-line sign-change count as 267/268 did)
that Theorem 6.1's conclusion is not merely consistent with, but actively confirmed on, the
level-3 minimizer. Untested at x=4..7 (timeout).

## 7. The theorem (ii) would be (Lean-shaped prose)

```
theorem ghat_locallyUniform_to_Xi :
  ∃ c : ℝ, c ≠ 0 ∧
    ∀ sigma0 T : ℝ, 0 < sigma0 → 0 < T →
      Tendsto (fun x : ℝ =>
        sSup {r : ℝ | ∃ tau : ℂ, |tau.im| ≤ sigma0 ∧ |tau.re| ≤ T ∧
                       r = Complex.abs (ghat x tau / c - Xi tau)})
        Filter.atTop (nhds 0)
```
proved via: `ghat x tau - c * Xi tau = FT[r_x](tau) - FT[tail_x](tau)` (radical decomposition,
unconditional), each piece bounded by Cauchy-Schwarz against `exp(2*sigma0*|w|)`, with
`||r_x||_{L2(I)} = O(x^{-1.15})` (268, x=3..7) and `||tail_x||_{L2}` three-plus orders smaller
at every measured level (269). The theorem as stated needs the bound for EVERY sigma0 (not a
fixed one); this drive's argument only delivers it for sigma0 < 2.30.

## 8. The obstruction — formula and number

```
sup_{|Im tau| <= sigma0} |ghat_x(tau)/c - Xi(tau)|  <~  C(sigma0) * x^{sigma0/2 - 1.15}
```
converges as x -> infinity **only for sigma0 < 2.30** (this specific Cauchy-Schwarz transfer);
diverges in this bound for sigma0 >= 2.30. The critical width is

```
sigma0* = 2 * 1.15 = 2.30   (twice H-268's measured L2 decay exponent 1.15 = 2.30/2,
                              itself half of the measured 1-|cos(theta_x)| ~ x^{-2.30})
```

This is an obstruction of the ARGUMENT (Cauchy-Schwarz is lossy — it loses the actual
cancellation between the interior residual and the exterior tail that 269-C measured exactly,
`W(delta_in) = W(tail)` to every printed digit, `B(delta_in,tail) ~ -W(tail)`), not a proven
obstruction of the FACT. The x=3 numerics (Section 6) show the true error growing markedly
slower with sigma0 than this bound, consistent with the true threshold being larger than 2.30
or the bound holding on all of C — but this is Identification-grade, not proven, and untested
past x=3 by this run.

## 9. No circularity (restated from Section 2)

`W(Phi) = 0` and `B(Phi, h) = 0` for every window h hold UNCONDITIONALLY (Poisson summation /
the explicit formula applied to Phi; `Xi(gamma_rho) = xi(rho) = 0` is the DEFINITION of a
nontrivial zero, on or off the line). The whole `g_x = c*Phi + r_x` decomposition, hence the
whole derivation above, uses nothing about the zeros' location. No circularity.

## 10. Tiers

* Hurwitz's zeros-of-limits theorem (`HurwitzZeros.lean`, `hurwitzOnLine_holds`): **Theorem-grade**
  (proved, pure trio, in-tree).
* The radical property `W(Phi)=0`, `B(Phi,h)=0` (268/269): **Theorem-grade** mathematically
  (classical Poisson summation), **Computation-grade** as verified here (1e-20/1e-32).
* The object correspondence theta_lambda=g_x, k_lambda=Phi.1_I, Fact 6.4 <-> the tail term:
  **Identification-grade** (a compelling reading — 0.999 overlap at x=7 — not a formalized
  identity with Connes' own objects).
* SS6.6(ii) itself (the interior-residual rate `x^{-2.3}`): **Computation-grade**, five levels
  (268), 40 digits — an empirical fit, not a derived asymptotic law.
* The Cauchy-Schwarz local-uniform transfer (Section 3, this drive): **Theorem-grade as an
  inequality** given its inputs; **Identification-grade overall** since the inputs are
  empirical fits, and the sigma0 < 2.30 restriction is a named, unresolved limitation.
* P-W4b at x=3 (no non-real zeros found): **Computation-grade**, ONE level, genuinely new
  (direct complex-plane search, not inferred from real-line sign changes).
* SS6.6(i) (simplicity+evenness margins, H-271/272): **Identification-grade** per the ledger's
  own tier (ratio laws Computation-grade; their sufficiency for (i) Identification-grade).

