# The photon tower, renormalized (2026-10-20)

Script `photon_renorm.sage` (run 2: full level, photon constant S(0) kept as polar terms, D = S, ε = −1).
Logs `photon_renorm_<p>.log`. Level p ≡ 2 mod 3, CM(−108), P₁ the all-ones vector on the 3 CM points.

## Exact checks
* **Fricke identity holds exactly at ε = −1.** The split-point (A) independence error is 2.33e−16, 3.84e−16
  and 2.51e−16 at p = 5003, 20021, 50021. At ε = +1 it is 0.71–0.76.
* **Window**: S(n) = 6 b(n) = 3 Σ_c R_c(n) for every n < p/108.

## Convergence of R_k → L_* (renormalized: R = F + X^{2−2s} Γ(2−s)/Γ(s) L_*(2−s))
| s | p = 5003 | p = 20021 | p = 50021 |
|---|---|---|---|
| 0.55 + 0.5i | 1.0e−4 | 1.9e−8 | 2.7e−12 |
| 0.55 + 4i | 8.7e−3 | — | 4.3e−10 |
| 0.55 + 12i | 1.1e−1 | 1.3e−2 | 1.0e−5 |
| 0.55 + 20i | 7.8e−1 | — | 1.6e−2 |
| 0.95 + 0.5i | 4.9e−5 | 6.9e−9 | 8.3e−13 |

Unrenormalized |F − L| grows with p (27 to 300 at σ = 0.55): the dual carries X^{2−2σ}.

## The target is OpenAI's L(η₀, s)
Epstein coefficients b(n) = ½ Σ_c r_c(n) are multiplicative, with
b(2^a) = 1, 0, 3, 0, 3, … and b(3^a) = 1, 0, 3, 3, 3, ….

L_*(s) = ζ(s) L(s, χ₋₃) · (1 + 2·4^{−s}) · (1 − 3^{−s} + 3·9^{−s}),

with ratio 25/24 at s = 2 and 2585/2592 at s = 3. OpenAI's L(η₀, s) = ζ(s)·L(s, χ₋₃)
(`HeckeDirichlet.LFunction_eq_dirichlet_product`, baseChangeChar 1 = χ₋₃). Both local factors are
Ramanujan Hecke polynomials (a₂ = 0, a₃ = 1), so all their zeros lie on Re s = ½. At s = 0 the product is
9 = S(0): the photon constant is fixed by the functional equation, since S(0)/6 = −L_*(0).

## Lean
`OAI/Bridge/PhotonRenorm.lean` (uncommitted):
* `heckePoly_ne_zero`, `E_ne_zero`, `E_zero` are proved;
* `RenormalizedTower.toPhotonTower` and `riemannHypothesis_of_renormalized` are proved, with standard
  axioms;
* `renormalizedTower_exists` is the one sorry, and it is RH-strength.

## Zero counts of R_k in [0.55, 1.5] × [0.5, 20] (argument principle, 1120 points)
| p | zeros | max phase step |
|---|---|---|
| 5003 | 6 | 1.46 |
| 20021 | 3 | 1.30 |
| 50021 | **0** | 0.93 |

The converged region empties out, the same pattern as the cubic-η strip (13 → 1 → 0 below t = 20).
L_* has no zeros in this box, so this is the local zero-freeness input `hzf` observed on t < 20, not a
proof of it.

## The Ward factor (thesis THE_PICTURE §3, receipt 11_qm_brandt_arithmetic/sage/143)
At both bad places the CM factor is the Eisenstein photon shifted by the gap 3:
E_ℓ(T) = (1 − T)(1 − ℓT) + 3T for ℓ = 2, 3 (T = ℓ^{−s}). The ratio photon_ℓ/E_ℓ = 1 − 3u_ℓ, with u_ℓ = T/E_ℓ, is the
thesis' lepton-kernel Ward factor (at ℓ = 2 exactly (1 − 2^{−s})(1 − 2^{1−s})/(1 + 2^{1−2s})), and it vanishes at s = 1.
So L_* = L(η₀)·∏_{ℓ=2,3} photon_ℓ/W_ℓ. In Lean: photonPoly_eq, heckePoly_two, heckePoly_three, ward_two,
ward_three, ward_one, E_eq_photon_div_ward (PhotonRenorm.lean, all proved).

## Complex time on the photon tower (`photon_tighten.sage`, OpenAI's η₀ target: μ_η₀ = μ_level ∗ e, with 1/L(η₀) = E/L_*)
Window: μ_η₀(n) = μ_K(n) exactly for n < N at all four levels.

| p | N | near ζ_K zeros (\|T−γ\|<½): mean exp | max R(½) | max R(0.4) | T ∈ [3, 6.5]: mean exp | T = 0 exp |
|---|---|---|---|---|---|---|
| 5003 | 46 | 0.481 | 1.353 | 1.985 | 0.582 | 1.860 |
| 20021 | 185 | 0.508 | 1.389 | 2.246 | 0.781 | 1.558 |
| 50021 | 463 | 0.480 | 1.390 | 2.281 | 0.843 | 1.410 |
| 100019 | 926 | 0.492 | 1.594 | 3.157 | 0.874 | 1.326 |

* At ζ_K's zeros the exponent is ½, the bound at ½ is nearly flat (N^0.05 over 20× in N), and the bound at 0.4
  grows (N^0.15). This is the cubic-tower pattern, now for OpenAI's η₀ = ζ·L(χ₋₃).
* Between the zeros the exponent climbs toward 1. These are the level's own weight-2 critical line
  Re s = 1: F = L_* + X^{2−2s}Γ(2−s)/Γ(s) L_*(2−s), so its zeros balance near Re s = 1. This is the dual that
  R_k removes.
* At T = 0 the photon zero shows up. S(0) gives F a pole at s = 2 with residue 1.5/X², which forces a real zero at
  2 − s ≈ 1.5/(X² L_*(2)): measured 0.00919 against 0.00884 predicted (p = 5003), and 0.00224 against 0.00221
  (p = 20021) (`photon_zero2.sage`).

## Hidden zeros on the RENORMALIZED photon tower (`photon_renorm_signal.sage`)
OpenAI's shifted signal of G = E/R_k, computed on Re w = 3 (trapezoid, dy = 0.05). The raw G = E/F_k check
reproduces the Möbius-sum numbers above (p = 1013: T = 0 exponent 2.106 against 2.115).

| renormalized | 5003 | 20021 | 50021 | 100019 |
|---|---|---|---|---|
| T = 0 exponent | 0.881 | 0.580 | 0.535 | **0.499** |
| near ζ_K zeros, mean exponent | 0.492 | 0.499 | 0.488 | 0.485 |
| T ∈ [3, 6.5], mean exponent | −0.061 | 0.089 | 0.167 | 0.213 |
| max R(½), T ≥ 3 | 1.316 | 1.398 | 1.366 | **1.365** |
| max R(0.4), T ≥ 3 | 1.930 | 2.356 | 2.371 | 2.275 |

| raw (same runs) | 5003 | 20021 | 50021 | 100019 |
|---|---|---|---|---|
| T = 0 exponent | 1.856 | 1.556 | 1.408 | 1.324 |
| T ∈ [3, 6.5], mean exponent | 0.581 | 0.780 | 0.843 | 0.874 |
| max R(½), T ≥ 3 | 1.365 | 1.987 | 3.151 | 4.458 |

* With the photon renormalized, the wall at ½ is flat across a 20× range of windows (N = 46 to 926), at
  every complex time 0 ≤ T ≤ 30, including T = 0, which is OpenAI's own signal. That is `HalfConnect`'s `hwin` for
  the η₀ (ζ) tower, measured on x ≤ N.
* Without the renormalization the same levels break the wall: the photon zero sets T = 0, and the level's
  weight-2 line Re s = 1 sets the region between zeros.
* R(0.4) does not grow cleanly here (2.36, 2.37, 2.28). Its maximum sits at small x, so the "tighter bound
  lights up" test is inconclusive on these windows.

## Per-level certificate for the symmetrized level Ξ_p = ½[Λ_R(s) + Λ_R(1−s)] (`photon_xi_count.sage`, `photon_xi_local.sage`)
Box [−½, 3/2] × [0.3, 20]: 16 zeros at every level. On-line sign changes: 12 (5003), 14 (20021), **16 (50021, so all on
the line up to height 20)**.
At p = 50021 every zero is identified:
* E₃: 1.14, 4.54, 6.85, 10.25, 12.56, 15.96, 18.33;
* E₂: 2.22, 6.75, 11.28, 15.81;
* L(χ₋₃): 8.03, 11.23, 15.67, 18.23;
* ζ: 14.09.
Refinement (step 0.004 plus local boxes):
* p = 5003, t ∈ [11.0, 11.5]: 2 zeros in the box, 0 on the line, so the pair L(χ₋₃) 11.25 / E₂ 11.33 has collided and
  sits **off the line**. This is above the front at 5.2.
* p = 20021, t ∈ [11.0, 11.5]: the same pair is back on the line (11.248, 11.332).
* p = 20021, t ∈ [15.5, 16.1]: 3 zeros in the box, 1 on the line (16.008, E₃). The pair L(χ₋₃) 15.70 / E₂ 15.86 is **off the
  line**. This is above the front at 10.5.
* p = 50021: both pairs are on the line.
So the off-line zeros of Ξ_p are collided close pairs (a zero of L next to a local Ward zero of E), above the level's
front. As p grows they separate back onto the line.
