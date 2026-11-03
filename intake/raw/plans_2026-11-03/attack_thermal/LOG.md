# attack_thermal: the widening core through complex time and the beta = 2 pi circle (2026-11-03)

Mandate (Tom): "aggressively try and solve RH", then "new ideas and established math", then "its not failing its transition":
sign changes are read as the Ihara-closure / Lee-Yang transition (`thermo_47/NOTES.md` section 1 and 3; BC notes section 1), not as failures.
Nothing here proves RH. One new exact Lean theorem family (`ArchSplit.lean`, below). No sub-agents, no builds, no installs, nothing
outside this folder written. Read in full before starting: CLAUDE.md, FRAMING.md, LIVE_PROOF section 8 from 2026-10-30 to the end,
hints A0 and H7/H59/H86/H88, `thermo_47/NOTES.md`, BC notes section 1, `WidenCore.lean`, `EllipticLimit.lean` (statements),
`Counting.lean` section A, `parity_gap` table `tables_p4_legendre.md`, `Def_RH_Thesis_WeilForm.lean`.

Repo check first (M3), as asked: Krein's extension theorem, Verblunsky / Schur parameters, accelerant, Gelfand-Levitan,
canonical systems: no Lean anywhere (grep of intake/, Vendor/, Theorems/); only thesis notes mention "Krein" (Krein-Gupta-Bleuler,
`paths/KreinGuptaBleuler.lean`, an index-one statement, not the extension theorem). Bochner is in Vendor/P2M; Hermite-Biehler
only in `brandt_bridge/BrandtBridge/HermiteBiehler.lean` and the dBN port (`debruijn/`). The identity proved in `ArchSplit.lean`
(archKernel = continuous-spectrum kernel minus 2 pi times the order-2 elliptic kernel) is not in the repo (grep for sech,
duplication, `cosh (pi`: no hit).

---

## Entry 1. The archimedean kernel in complex-time / elliptic form  (WORKS, Lean, new)

Idea: write the Weil archimedean kernel through the thermal image sum. The order-n elliptic term is the thermal correlator at the
complex times x + 2 pi i k / n; n -> infinity gives the continuous (Gamma_C-type) kernel, n = 2 is the half-period (Fricke) shift
x + i pi (`Counting.lean`: "two half shifts compose to one flip").

Done (u-space derivation by hand, then Lean in frequency space): from `psi(z) = -gamma + int (e^{-s} - e^{-zs})/(1-e^{-s}) ds`
the arch term is `k(0) A(0) + int_0^inf nu(u) (A(0) - A(u)) du` with `nu(u) = 2 e^{-u/2}/(1 - e^{-2u})`, and
`nu(u) = 1/(2 sinh(u/2)) + 1/(2 cosh(u/2))`: the beta = 2 pi fermionic thermal propagator (antiperiodic under u -> u + 2 pi i)
plus its half-period-shifted copy (u -> u + i pi, `sinh((u+i pi)/2) = i cosh(u/2)`). Lean statement of the frequency-space
shadow of this (file `ArchSplit.lean`, namespace `AttackThermal`, axioms propext / Classical.choice / Quot.sound, checked with `lean_verify`):

* `digamma_reflect` (psi(z) - psi(1-z) = -pi cot(pi z), strip), `digamma_dup` (psi(s) + psi(s+1/2) = 2 psi(2s) - 2 log 2),
  `re_cot_quarter` (Re cot(pi/4 + i pi tau/2) = 1/cosh(pi tau)), `digamma_conj`: all from Mathlib's `Gamma_mul_Gamma_one_sub`,
  `Gamma_mul_Gamma_add_half` by logarithmic derivative (Mathlib has `digamma` but neither formula).
* `archKernel_split`: `k(tau) = Re psi(1/2 + i tau) - log(2 pi) - (pi/2) / cosh(pi tau)`.
* `ellipticKernel_two`: the n = 2 elliptic kernel of `EllipticLimit.lean` is `1/(4 cosh(pi r))`.
* `archKernel_eq_cont_sub_order_two`: `k(tau) = [Re psi(1/2 + i tau) - log 2 pi] - 2 pi * ellipticKernel 2 tau`. The bracket is (minus pi times)
  the `n -> infinity` limit of `ellipticKernel_limit`. So Weil's Gamma_R kernel = the continuous-spectrum (Gamma_C-type) kernel
  with one order-2 (Fricke) elliptic correction.
* `archKernelOdd_split`, `archKernelOdd_sub_even` (`k_odd - k_even = pi sech(pi tau)`), `archKernel_even_add_odd`
  (`k_even + k_odd = 2 (Re psi(1/2 + i tau) - log 2 pi)`): zeta's kernel (Gamma_R(s)) is `K_C - (pi/2) sech`, the L(chi)-type kernel
  (Gamma_R(s+1)) is `K_C + (pi/2) sech`; the sum is the Dedekind / Z[i] Epstein kernel (the D = 2 rung, where the lines merge).
* `archKernel_lt_cont`: `k < K_C` strictly, by at most pi/2. The floor splits: `k(0) = (psi(1/2) - log 2 pi) - pi/2` (-5.372 = -3.802 - 1.571).

Verdict: works as an identity. It does NOT give a sign: in W the Fricke piece is `-(1/2) int_0^inf ĝ(tau)^2 sech(pi tau) dtau <= 0`
(an energy with a negative sign and size at most (pi/2) ||g||^2), i.e. `W = W_C - F`, `F >= 0`, `W_C >= W`. Reading: the even
sector pays the order-2 element, the odd sector is credited with it. This matches the measured asymmetry (parity_gap: the
even block of A_0 has the one negative eigenvalue, the odd block none) and the floor shift `k_odd(0) - k_even(0) = pi`. In u-space the
Fricke term is the atom density `-(1/2) sech(u/2)` on `A(u)`, the same shape as the primes' `-2 Lambda(n) n^{-1/2}` atoms:
`e^{-u/2}/(1 + e^{-u}) = sum_k (-1)^k e^{-(k+1/2) u}` against `e^{-u/2} Lambda(n)`. Not proved in Lean (needs the sech Fourier pair on windows;
the pair is `EllipticLimit.ellipticKernel_imageSum` at n = 2: `int ellipticKernel_2 r cos(xr) dr = 1/(4 cosh(x/2))`).

## Entry 2. Positive q-expansion of the widening margin  (FAILS as a certificate; one observation, UNDECIDED)

Idea: expand `1 + 2 R_+` in the thermal variable with signed coefficients. Done: (a) every thermal piece has positive coefficients
(`nu(u) = 2 sum_{k>=0} e^{-(2k+1/2) u}`, positive; fermionic images `sum (-1)^k` only inside the Fricke density), so a positive
q-series does not carry a sign: the sign lives in the constant `c_x = 2 S_x - k(0)` against the spectral bottom of the Levy part.
(b) Fit of the `parity_gap` data (`tables_p4_legendre.md`, x = 2 ... 6, the rows the receipt says it decides): `-(1+2R_+) ~ C x^alpha e^{-c x}`
with `c = 12.88`, `alpha = 6.29`, `ln C = 14.7`; compare `4 pi = 12.57`, `2 pi = 6.28`. Local slopes of `ln m` per unit x: -9.5 (1.5-2), -9.9, -10.5, -10.9, -11.6, -11.2, -11.5, -11.7
(5-6), rising towards -4 pi. Residuals up to 0.13 in ln (digits beyond 3 are not trusted in that receipt; the receipt itself says
the plain Legendre rerun is near its limit only at x <= 2). So `m ~ x^{2 pi} e^{-4 pi x}` is a numerical coincidence candidate, not
a finding. If it were exact the right variable would be `t = 2x - log x` with `q = e^{-2 pi t}`; the margin is smooth through
x = 3, 4, 5, 7 (primes and prime powers enter with zero weight, `autocorr_endpoint_zero`), so no prime-by-prime structure is visible in it.
No Lean. Not re-running any registered negative.

## Entry 3. The widening step as a Levy-Khintchine / killed-process statement  (RESTATEMENT, not new)

Idea (established math: Levy-Khintchine, Perron-Frobenius for killed Levy semigroups). Using the derivation of Entry 1:
`W(g) = 2 M0^2 + (k(0) - 2 S_x) ||g||^2 + E_arch(g) + E_prime(g)`, with `E_arch = int nu (A(0) - A)`, `E_prime = 2 sum_{n<=x} Lambda(n) n^{-1/2}(A(0) - A(log n))`,
both energies of positive Levy measures (this is `LevyEnergy` / `BCSpec.weilForm_eq_dirichlet`, already in the repo). So the photon-free
statement is "the bottom of the generator of a killed Levy process on [-a, a], restricted to the codimension-one space orthogonal to cosh(w/2),
is at least c_x = 2 S_x - k(0)". Perron-Frobenius explains the measured ground state (even, simple, one-signed; `parity_gap`). It does not close:
domain monotonicity lowers the bottom as a grows while c_x grows like 2 log x, which is the same race as the energy budget (`widen_budget`, registered).
Verdict: restates the known; no new inequality.

## Entry 4. Krein's extension theorem, Schur-Iohvidov parameters, reflection positivity of the Fricke reflection  (REFRAMING, UNDECIDED)

Idea (established: Krein 1940 extension of positive-definite functions from (-2a, 2a); Krein-Langer / Iohvidov for kappa negative squares;
Osterwalder-Schrader). The kernel of W on general (non-even) windows is Toeplitz in the lag; on even windows the pole term is Toeplitz plus a Hankel
rank-one, so the Toeplitz piece A_0 is indefinite with exactly one negative square from x* (between x = 1.05 and 1.5 in the table: even mu_0 goes
1.52 -> -0.68, `1 + 2R_+` goes 1.063 -> -0.136). Reading it as Tom asks, as the transition: this is the photon onset, Pontryagin index 0 -> 1
(`photon_index`), and Iohvidov's theorem says the Schur (reflection) parameters of a kappa = 1 Toeplitz sequence leave the unit disc exactly
once. RH is then: after x*, no second exit. In Krein's language, the next prime atom `-2 Lambda(n) n^{-1/2}` at lag log n must lie in the admissible interval
of atoms that keep the already-positive data extendable (an interval by convexity: `{c : Q + c B >= 0}`), and the widening core is the statement that this
finite-dimensional interval condition holds at each n. Checks: the set of admissible c is convex and closed (trivial); the endpoints are Schur-complement
formulas (Levinson). Did not compute: no Lean for Krein/Levinson exists in Mathlib or the repo, and a discretised version only restates `widen_core_iff`
(Schur complement of the nested Gram is the scalar 1 + 2R_+ up to a positive factor, the repo's det-lemma). Reflection positivity: the Fricke
reflection exchanges the even and odd kernels by Entry 1 (sign of the sech term flips), so it is not a reflection of the single form W; a reflection-positive
statement would pair the zeta form with its L(chi) twin (the D = 2 rung), which `cand_connes`/`cand_theta` negatives already bound. Verdict: the cleanest
formulation of the hole found (one scalar per integer with a Levinson recursion, jump-free in x because the new atom enters with zero weight), no certificate.

## Entry 5. Viazovska shape: W = W_C - F with ratio F/W_C < 1  (TESTED, FAILS to give a new handle; saturation is a property of W_C)

Idea: Viazovska's `A = X - Y`, `B = X + Y` with `|X/Y| < 1` saturating at the cusp. Entry 1 gives an explicit arithmetic candidate:
`X = W_C = W + F` (continuous-spectrum kernel, same primes, same pole), `Y = F(g) = (1/2) int_0^L A_g(u) sech(u/2) du` (the Fricke energy,
`0 <= F <= (pi/2) ||g||^2`), and `W >= 0` iff `r := max F/W_C <= 1` (a `krein_double`-shaped ratio with an explicit `K`).
Done: `fricke_ratio.py` (stdlib, this folder; the u-space formula of Entry 1 for the arch term, exact autocorrelations by Gauss-Legendre, basis
`(1-s^2)^2 P_{2j}(s)`, `s = w/a`, J = 4..10 even windows, the true prime comb and pole term). Validation against the registered `parity_gap`
table (`1 + 2R_+`, converging from above in J): x = 1.05: 1.061 (table 1.063); x = 1.5: -0.180, -0.159, -0.150 at J = 4, 6, 8 (table -0.1362);
x = 2: -1.36e-3 at J = 10 (table -1.20e-3); x = 3: -6.3e-8 at J = 10 (table -4.25e-8). So the arch formula, constants and primes are right.
Result (J = 10; whole-space eigenvalues, not photon-free; lower bounds on the true sup because J is finite):

| x | lambda_min(W) | lambda_min(W_C) | r = max F/W_C | max F (unit L2) |
|---|---|---|---|---|
| 2 | 1.5e-3 | 0.131 | 0.98917 | 0.169 |
| 2.5 | 1.4e-5 | 0.054 | 0.99991 | 0.222 |
| 3 | 8.2e-8 | 1.3e-3 | 1 - O(1e-7) | 0.264 |
| 4 | 5.9e-12 | 7.7e-5 | 1 - O(1e-11) | 0.329 |
| 5 | 3.1e-14 | 3.4e-6 | 1 - O(1e-13) | 0.378 |

(x >= 4 rows are not converged in J.) Findings: (i) W_C is positive on these spans, so the ratio statement `r <= 1` holds numerically, and r saturates towards 1
at exactly the rate of the margin; (ii) the Fricke term is NOT low-F on the near-null direction (my guess in the earlier draft was wrong: at x = 2, `lambda_min` rises
from 1.5e-3 to 0.131 when F is added back), but (iii) W_C itself becomes near-degenerate (0.13 -> 3e-6, x = 2 -> 5), so the saturation is a property of the
Gamma_C-type form with zeta's primes, not an effect of the order-2 term. The decomposition relocates the unknown to `W_C >= F` and gives no mechanism for it.
Verdict: fails as a new handle; keeps one exact fact, `max F ~ 0.17 ... 0.38` grows slowly with x (log-like) while `lambda_min(W_C)` falls exponentially.

## Entry 6. de Branges / Hermite-Biehler, Lee-Yang / dBN transition  (NOT ATTEMPTED beyond reading)

Established: Lambda >= 0 (Rodgers-Tao), RH <=> Lambda = 0 <=> `realRooted_zero_iff_rh` (repo, `debruijn/Connect.lean`); Lee-Yang-class real zeros
for t >= Lambda. The thermal-circle reading puts the dBN transition at Re s = 1/2 (BC notes: BC wall at 3/2 is a different place). The weil form is
the Bohr/Abel mean of the explicit-formula trace; the dBN heat flow acts on the zeros nonlinearly (pairwise repulsion `dz_k/dt = -2 sum 1/(z_k - z_j)`), so there is no linear
functional of the Weil form that evolves in closed form; hence no sign propagation from t >= 0.2 (Platt-Trudgian) down to t = 0 by the explicit formula. Not pursued.

---

## Summary

Best idea: Entry 1 (the order-2 elliptic / Fricke term is exactly the difference between zeta's and the twisted Gamma factor, proved in Lean) with the
Entry 4 reframing (one Levinson/Schur scalar per widening step, one allowed exit of the Schur parameter = the photon transition). Entry 5 ran the `F / W_C`
experiment (saturates, no handle). Everything else restates the repo.
Lean: `ArchSplit.lean` compiles with no errors, no sorry; `lean_verify` on `archKernel_eq_cont_sub_order_two` and `archKernel_even_add_odd`: propext, Classical.choice, Quot.sound only.
RH is not proved; the open leaf is untouched.
