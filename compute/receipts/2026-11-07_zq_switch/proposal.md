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
