# zq_switch -- proposal (registered 2026-11-07, before any computation)

Tom: "The± plane split", "we have spliiting asa well", "Yes, register it", "can we dig in a bit more pleaase",
"write the proposal then a another round of digging please" (hints register H98). Nothing below has been computed.

## The question
*Z is Diophantine in Q* (elliotglazer/diophantine-z-q @ 5856286a57fb, `manuscripts/quartic_v8.tex`, l. 4773-5135) adds one
prime at a time to a Selmer complex. At the new prime the local space is two isotropic planes F, S; a global duality makes the
localization image its own annihilator (U = U^perp), so adding the prime changes the space by an exact, local, rank-two amount and
keeps the determinant valuations ("determinant-preserving switch"). The repository's analogue is Connes's semilocal construction
(`cand_connes`, receipt `compute/receipts/2026-10-30_cand_connes/`, MIXED): on windows,
`W_x = G_cand(S) + B(S)`, `G_cand(S) = (1/pi) int_0^inf ghat_i ghat_j sigma_S dt >= 0` the Sonin compression,
`B(S) = 2 M0 M0^T - (1/pi) int ghat ghat (sigma_S - Theta_S')` the bracket that carries RH.
**Question:** with the window span held fixed, does adding one prime p to S change the Sonin double by a *local* amount
(depending on p and the windows only, not on the rest of S) of *rank at most two*, as the paper's switch does? Or does the
clipping of the negative part of `Theta_S'` (`cand_connes` obstruction 1) make the change depend on all of S and be full rank?

## Why the window span can be held fixed while S changes
On windows of level x (supp `A_g` in `[-log x, log x]`), every `cos(m t log p)` term of `Theta_S'` with `p^m >= x` integrates to
`A_g(m log p) = 0`. So for every p >= x, `W_x` is the same with or without p in S (`W_model_rel_diff` checks it), and
`Delta_p(S) := G_cand(S + {p}) - G_cand(S) = -(B(S + {p}) - B(S))` is purely the change of the Sonin double. This separates
"adding a prime to S" from "widening the window", which `weilForm_succ_eq` already shows changes nothing in the form.

## Method (no zero of zeta used)
Script: `compute/sage/zq_switch/zq_switch.py`, a copy of `compute/sage/cand_connes/cand_connes.py` (window form, hat basis,
`sonin_density_hat`, `thetaprime`, `eiTheta` unchanged) with one change: S is an argument, not `primes_below(x)`.
Windows: `cand_connes`'s basis at `a = 0.5476366937` (x = 2.99, J = 56), the one level `cand_connes` resolved, and at
`a = log(2)/2` (x = 2, J = 50, no prime meets the windows; CC20's setting). Cutoff log Lambda = 0 only (the best cutoff there).
Basis reach r <= 64, T = 1200, nper = 48 (cand_connes's converged settings at x = 2.99), hat nodes from the depth
`-min Theta_S'` of the largest S used.
Sets S: {}, {2}, {3}, {2, 3}, {5}, {2, 5}, {3, 5}, {2, 3, 5} (overlap depths about 5.4, 8.7, ~8.4, ~11.7, ~8.1, ~11.4, ~11.1, ~14.4).
For each S: `G_cand(S)`, its trust gates (as `cand_connes`: `sigma_min >= -1e-3`, `lambda_min(G_cand) >= -1e-8`), `B(S)`, the
lowest five generalised eigenvalues of `(B(S), Gram)` and the inertia of `B(S)` (count of eigenvalues below `-1e-8` of the largest).
A pair (S, p) is **trusted** only if both `S` and `S + {p}` pass the gates.

## Validation (before any scored number is read; failure = method error)
* V1: at S = {} and S = {2}, a = 0.5476, the residual `||G_cand - W||_F / ||W||_F` reproduces `cand_connes` (3.8e-2 at S = {2})
  to 10% relative.
* V2: `W_model_rel_diff <= 3e-3` for every S (the window form does not see p >= x).
* V3 (semiclassical cross-check, reported, not scored): the same Delta with sigma replaced by `(Theta_S' - 2 log Lambda)_+`.

## Registered criteria (log Lambda = 0, both window levels, trusted pairs only)
* Locality: for p = 3 compare `Delta_3({})` with `Delta_3({2})`; for p = 2 compare `Delta_2({})` with `Delta_2({3})`; for p = 5
  compare `Delta_5({})` with `Delta_5({2})`, `Delta_5({3})`, `Delta_5({2, 3})`.
  `eps_loc = ||Delta_p(S) - Delta_p(S')||_F / ||Delta_p(S')||_F` (S' the smaller set).
* Rank: `r_p(S)` = number of generalised eigenvalues of `(Delta_p(S), Gram)` with absolute value `> 1e-3` of the largest.
* **POS** (the switch carries over): `eps_loc < 1e-2` and `r_p(S) <= 2` for every trusted pair at both levels.
  **NEG**: `eps_loc > 0.2` for some trusted pair, or `r_p(S) >= 6` for some trusted pair. **MIXED** otherwise.
  If fewer than three trusted pairs exist at a = 0.5476, the verdict is **NOT RESOLVED** (numerics), reported as such.
* Reported: the inertia of `B(S)` for every S (does adding a prime keep the negative-square count, the paper's exact count, and
  `kappa_resonance`'s kappa), and `log det` of `G_cand(S)` restricted to `{M0 = 0}` against S (the paper's determinant).

## Expectation stated before running
NEG on locality. Semiclassically `sigma_S ~ (Theta_S')_+`, and `(Theta_S + theta_p)'_+ - (Theta_S')_+` depends on where
`Theta_S'` is negative, which depends on all of S; the paper's own warning is that isotropy without U = U^perp does not give an
exact count, and the Sonin compression is a positivity operation, not a duality. A POS would be the first exact local structure
in the semilocal double and would be written as Lean statements (not proofs) for the rank-two local change.

Cap 90 min wall clock. Verdict in `RESULTS.md` (first line `VERDICT: ...`); `LIVE_PROOF.md` section 8 the same day if NEG or
MIXED; hints register H98 gains a status line; `scripts/receipts-index.py` regenerates `compute/INDEX.md`.

## Amendment 1 (2026-11-07, before any computation; the arms above are unchanged)
Tom: "anything pentagonal in it", "we have 23,4 in our thesis you should look at both", "yeah or phi scaling/splitting",
"Yes, write both", "what about the sqr 3". Four arms are added. Each uses the same window spans, cutoff, basis and trust gates as above. Nothing is run
until Tom says go.

**Sector split (used by arms B and C).** On the even functions the windows act on, the Fourier transform is an involution
(`intake/raw/plans_2026-11-07/sonin_fourier/SoninFourier.lean`, `isSonin_pm_split`), and even windows commute with it
(`ThetaFourier.lean`, `fourier_theta`, `fourier_theta_of_eigen`). In the `cand_connes` model `C = P F_S^{-1} P` is real
symmetric, and the sign of each eigenvalue `mu_n` is the Fourier sign of its prolate state. So `sigma_S = sigma_S^+ + sigma_S^-`,
with the prolate sum restricted to `mu_n > 0` and `mu_n < 0` (the Theta_S' and `-2 log Lambda` terms are split by the
same projection), and `G_cand = G^+ + G^-`, `Delta_p = Delta_p^+ + Delta_p^-`. Check before any scored number: `G^+ + G^- = G_cand`
to 1e-10 relative, and `G^+, G^- >= -1e-8`.

### Arm A: the octahedral rung, K = Q(sqrt 2) (the paper's own field; the (2,3,4) kernels `ellipticKernel_four`,
`nhKernel_two_four_sub_two_three_closed` carry sqrt 2)
zeta_K = zeta * L(chi_8), chi_8 the even character of conductor 8. Replace the semilocal factor of each finite p in S by zeta_K's:
`L_p(z) L_p(z, chi_8)`, so `Theta_{S,K}' = Theta_S' + Theta_{S,chi_8}'` (archimedean factor of L(chi_8) is Gamma_R(z), plus the
conductor term `log 8`). Split p = 7, 17, 23 (chi_8(p) = 1), inert p = 3, 5, 11 (chi_8(p) = -1), ramified p = 2.
Quantity: `Delta_p^{chi}` = the change of the chi_8 half when p is added (S built from the listed primes, at most three at once).
* **Locality across the split:** at a split p the chi_8 half's local factor is zeta's; at an inert p it is zeta's with
  `p^{-z}` replaced by `-p^{-z}`. POS if `Delta_p^{chi}` equals the plain-zeta `Delta_p` (split) or its sign-flipped counterpart
  (inert, computed with the factor `(1 + p^{-z})^{-1}`) to `eps_loc < 1e-2`, for every trusted pair. NEG if `> 0.2` for one.
  MIXED otherwise.
* Reported: the inertia of the K-bracket `B_K(S)` against S.

### Arm B: the icosahedral rung, K = Q(sqrt 5) (the (2,3,5) kernel `ellipticKernel_five` carries phi^{-1}; open target `RH.Golden.goldenRH`)
The same as arm A with chi_5 (even, conductor 5, `log 5`): split p = 11, 19, 29, inert p = 2, 3, 7, ramified p = 5. The same
criteria. Additionally, sector-resolved: is `Delta_p^{chi,+}` / `Delta_p^{chi,-}` the same split as for plain zeta (both
Fourier sectors behave alike), reported.

### Arm C: phi scaling / splitting
By `fourier_comp_div` the Fourier transform turns scaling by phi into scaling by phi^{-1} = phi - 1, so the pair
`theta(phi) + theta(phi^{-1})` keeps the Fourier sign and `theta(phi) - theta(phi^{-1})` flips it (by hand; the Lean covers
continuous compactly supported windows, so smoothed versions of the two-point window at `+- log phi` are used).
* **Sector ratio:** for each trusted (S, p) of the main arm, `rho_p = ||Delta_p^+||_F / ||Delta_p^-||_F`.
  POS for phi if `|rho_p - phi| / phi < 1e-2` for every trusted p; NEG if the `rho_p` spread by more than 20% across p, or none is
  within 5% of phi. MIXED otherwise. Controls, with the same statistic: the ratios sqrt 2, sqrt 3 and five random ratios in (1.2, 2.0)
  (the test is whether phi is singled out, not whether some constant fits).
* **phi-dilated windows:** the windows `g(w / phi)` against `g(w)`. Reported: the best fit `G(phi-dilated) ~ a G^+ + b G^-` and its
  residual, next to the same fit for sqrt 2 and random dilations. `golden_two_sided` gives only inequalities here, so no POS is defined.

### Arm D: the hexagonal rung, K = Q(sqrt 3) and its imaginary twin Q(sqrt -3) (Tom: "what about the sqr 3")
sqrt 3 = 2cos(pi/6) is the (2,3,6) rung; it is the `cosh(pi r/3)/(3 sqrt 3)` term of `nhKernel_two_four_sub_two_three_closed`.
* D1, K = Q(sqrt 3): zeta_K = zeta * L(chi_12), chi_12 even of conductor 12 (`log 12`, archimedean Gamma_R(z)). Split
  p = 11, 13, 23 (chi_12(p) = 1), inert p = 5, 7, 17 (chi_12(p) = -1), ramified p = 2, 3. The criteria of arm A.
* D2, K = Q(sqrt -3) (Eisenstein, Z[omega]; L(chi_{-3}) is the photon-sector L-function of the eta route, `PhotonSector`):
  chi_{-3} is odd, so its archimedean factor is Gamma_R(z + 1) and its phase derivative is
  `Re psi(3/4 + i t/2) - log(pi/3)` in place of `k(t)`. Split p = 7, 13, 19 (p = 1 mod 3), inert p = 2, 5, 11 (p = 2 mod 3),
  ramified p = 3. The criteria of arm A; reported separately because the archimedean factor differs (an odd character).
* Reported with arm C: the sector ratio rho_p for D1 and D2 next to sqrt 3 (the control value of arm C), so that the
  sqrt 2, sqrt 3 and phi rungs are read off the same table.

Expectation stated before running: arms A, B and D NEG for the same reason as the main arm (the clipping of the negative part of
the phase derivative is not local); if the main arm is POS, A, B and D are POS (they are the main arm per character). Arm C NEG: the
record has phi as a weight NEG (`kernel_ineq_not_eventually`, `golden_cx`, `pentagonal_rows`) and nothing selects phi in a Sonin
sector ratio. Cap: 90 min for A, B and D together, 30 min for C, on top of the main arm's 90.

## Amendment 2 (2026-11-07, Tom: "Run it"; written and committed before any computation, smoke tests included)
Implementation details the text above leaves open, fixed here. No criterion, threshold or expectation changes.
1. **Sector split, exact (corrects Amendment 1).** Amendment 1 assigned each prolate state to the sector of the sign of `mu_n`;
   that is only the semiclassical picture. Exactly: F_S is a self-adjoint involution (`gamma_S(z) gamma_S(1 - z) = 1`), it swaps
   P and P-hat, so it commutes with `S_Lambda = 1 - P v P-hat`, and with `U(g)` for even g (`fourier_theta`). Then
   `G^+- = Tr(U(g) S_Lambda (1 +- F_S)/2 U(g)^*)`, both `>= 0`, `G^+ + G^- = G_cand`. On each prolate block span{psi_n, F psi_n}
   (overlap `mu_n`) F has eigenvectors `psi_n +- F psi_n`; with the same normalisation as `h`,
   `G^+- = (1/pi) int_0^inf ghat_i ghat_j sigma^+- dt`, `sigma^+- = (Theta_S' - 2 log Lambda +- sin(Theta_S(t) - 2 t log Lambda)/t)/2 + h^+-`,
   `h^+ = sum_n mu_n (|psi~_n|^2 + Re(e^{i Theta} conj(psi~_n)^2)) / (1 + mu_n)`, `h^- = -sum_n mu_n (|psi~_n|^2 - Re(e^{i Theta} conj(psi~_n)^2)) / (1 - mu_n)`
   (so `h^+ + h^- = h`). The `sin(Theta)/t` term is `Tr(U (1 - P - P-hat) F U^*)`: `Tr(U F U^*) = ghat(0)^2/2` and
   `Tr(U P F U^*) = ghat(0)^2/4 + (1/2pi) int_0^inf ghat^2 sin(2 t log Lambda - Theta)/t dt`. Added validation **V4**: that identity
   term against the hat basis directly (`sum_n psi~_n(t)^2 = b(t)^T O^{-1} b(t)`), relative Frobenius `<= 1e-2`; failure = method
   error for every sector number (arms B, C, D sector reports). The sector check of Amendment 1 is then `G^+, G^- >= -1e-8` (largest
   generalised eigenvalue scale), with `G^+ + G^- = G_cand` holding by construction.
2. **V2** compares the model `(1/pi) int ghat^2 Theta_S' + 2 M0 M0^T` with the harness window form built from the primes of S below x
   (for S without 2 at x = 2.99 the harness `W_x` itself has the prime 2, so "every S" against `W_x` was a slip). V1 reports
   `||G_cand - W_model(S)|| / ||W_model(S)||`.
3. **One hat-node set for every run**: `hat_nodes(depth + 2, R = 64)` with depth `-min Theta'` over all models below (the main
   arm's {2, 3, 5} is the deepest), so every Delta is a difference on one basis.
4. **Arm pairs (A, B, D1, D2).** P = the arm's three split and three inert primes, r its smallest split, i its smallest inert prime.
   Trusted pairs scored: `(S, p) = ({}, p)` for every p in P, `({r}, i)` and `({i}, r)`. Comparator: the plain-zeta model (archimedean
   `Gamma_R(z)`, no conductor) with the same S untwisted and p's factor `(1 - chi(p) p^{-z})^{-1}`. A pair is trusted when all four
   models it uses pass the gates. Ramified primes have `chi(p) = 0`, a unit factor, and `Delta = 0` identically: not scored.
   The character models: phase `exp(i t log(q/pi) + 2 i Im log Gamma((1/2 + a)/2 + i t/2)) prod_p (1 - chi(p) p^{-1/2+it})/(1 - chi(p) p^{-1/2-it})`,
   a = 0 (chi_8, chi_5, chi_12) or 1 (chi_{-3}); chi values computed and asserted against the lists above.
5. **Arm C.** rho_p over the main arm's Delta's (both levels). Controls: phi, sqrt 2, sqrt 3 and five ratios drawn uniformly from
   (1.2, 2.0) by `numpy.random.default_rng(20261107)`. Dilated windows: the basis of `window_form(c a, J)` (exactly `g_j(w / c)` up to a
   common constant, absorbed by the fit) for c in the same list, at S in {{}, {2}, {2, 3, 5}}, both levels; fit
   `G_dil ~ alpha G^+ + beta G^-` entrywise by least squares, residual relative Frobenius, and the sector ratio of `G_dil` itself.
6. `log det` on {M0 = 0} is reported as `sum log |nu|` over the generalised eigenvalues with the count of `nu <= 0` beside it.
7. Run: `compute/sage/zq_switch/zq_switch.py` (`densities <group>`, then `analyze`); groups computed in at most two processes.

## Closed 2026-11-07: abandoned before any analysis (Tom: "no certifiates use logic and lean to prove")
No verdict. The density runs were stopped and their script and data deleted; no number from them was read or kept. The exact
Fourier-sector split of amendment 2 is proved instead: `intake/raw/plans_2026-11-07/sonin_fourier/SectorSplit.lean` (a projection
commuting with a self-adjoint involution splits into two sector projections, both forms >= 0). The locality question is reframed
by Connes-Consani-Moscovici 2024 Thm 4.6 / Prop 4.7 (`intake/raw/thesis_lean_framework/rh_proof/refs/ccm2024prolate.md`): the
semilocal Sonin space is the archimedean one via `f -> sigma_S (x) f` for every S, commuting with Fourier, so adding p changes only
the inner product, by p's local factor.
