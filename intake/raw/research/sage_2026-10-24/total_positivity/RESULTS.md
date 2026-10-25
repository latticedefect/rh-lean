# total_positivity: PF_k tests of the Pólya-type kernels for Ξ, L(η) and the level rows (2026-10-24)

Scripts, parameters, rerun: `README.md`. Full tables: appended below (from `tables.md`). Every number names its
kernel's `tp_<kernel>.json` / `log_<kernel>.txt`.

## Conventions

All kernels are functions of the log variable u = log t, and the kernel tested is K(u, v) = φ(u − v).
* **polya**: Φ(u) = Σ_n (4π²n⁴e^{9u/2} − 6πn²e^{5u/2}) e^{−πn²e^{2u}}, ∫Φ(u)e^{izu}du = Ξ(z) = ξ(½ + iz). Check:
  ∫Φ = 0.49712077818831410991 = ξ(½); b₁ = ∫u²Φ = ξ''(½), b₂ = ξ''''(½) to 20 digits; Φ(−u) = Φ(u) checked against
  the direct sum to 1.6e−57.
* **eta108**: φ_η(u) = θ_η(e^u)e^{u/2}, θ_η(t) = Σ a(n)e^{−2πnt/√108}, a(n) the coefficients of η(6τ)η(18τ) (the
  weight-1 CM newform of level 108; computed from the q-product, equal to `rows_<p>.npz["aeta"]` for n ≤ 4000).
  Fricke W₁₀₈ gives θ(1/t) = tθ(t), so φ_η is even (direct sum at −u vs φ(u): 1.9e−80), positive, and
  ∫φ_η e^{izu}du = Λ_η(½ + iz), Λ_η(s) = (√108/2π)^s Γ(s) L(η, s). Check: ∫φ_η = 1.2313947413294986856 =
  lfunlambda(ζ_{ℚ(∛2)}/ζ, ½)/2 (PARI's Λ carries Γ_ℝ(s)Γ_ℝ(s+1) = 2(2π)^{−s}Γ(s)).
* **triv<p>, eta<p>**: the forward_zeros kernels φ(u) = θ_S(e^u)e^u (centre s = 1), θ_S(t) = Σ S(n)e^{−2πnt/√p},
  u < 0 by Fricke θ_S(1/y) = y²θ_D(y) (checked against the direct S-sum on u ∈ [−0.6, −0.05]: ≤ 2.2e−76). triv is
  even; η is not (‖φ_o‖₁/‖φ_e‖₁ = 0.995, 1.000). Data from `../brandt_rows/rows_<p>.npz` with exact integer /
  rational coefficients.
* Controls: e^{−u²} and e^{u−e^u} (PF∞; transforms e^{−z²/4}√π and Γ(1+iz), zero-free), 1_{|u|≤1} (PF₂, not PF₃).
* A minor is det[φ(u_i − v_j)]_{i,j≤k} with u₁<…<u_k, v₁<…<v_k; "normalised" = det / ∏ row 2-norms ∈ [−1, 1].
  The coalescent determinant D_k(x) = det[(−1)^j φ^{(i+j)}(x)]_{i,j<k} is the limit of minors with coalescing points
  divided by ∏(u_j−u_i)(v_j−v_i)/(∏i!)²; D_k ≥ 0 for all x is necessary for PF_k (D₂ ≥ 0 is log-concavity).
  Toeplitz sections T_N = [φ((i−j)δ − s)] are the minors with u_i = iδ, v_j = jδ + s.
* Exponential tilts φ(u)e^{cu} have the same minors up to positive diagonal factors, so PF_k does not depend on which
  vertical line (Re s = ½ or 1) the kernel is attached to.

## The mathematics, as stated and as tested

The prompt's reading: "φ is PF∞ iff its transform has only real zeros". The theorem (Schoenberg 1951; Karlin,
*Total Positivity* ch. 7) says something different: an integrable φ is PF∞ **iff ∫φ(u)e^{−su}du = 1/Ψ(s)** with Ψ in
the Laguerre–Pólya class, Ψ(s) = Ce^{−γs²+δs}∏(1+δ_ν s)e^{−δ_ν s}. The transform of a PF∞ function is the
**reciprocal** of a real-rooted entire function and therefore has **no zeros at all** (controls: Gaussian,
e^{u−e^u} ↔ Γ(1+iz)). Ξ, Λ_η and the level Λ's are entire with zeros, so none of these kernels is PF∞, whatever the
location of the zeros. For the even kernels a second classical fact applies (Bochner): if the transform changes sign
on ℝ (a real zero of odd order, i.e. a zero on the critical line), φ is not positive definite, so some principal
minor det[φ(u_i − u_j)] is negative, and principal minors are PF minors. Real zeros on the line force a finite PF
order; the test can only measure that order.

The total-positivity form of real-rootedness is on the Taylor side (Aissen–Schoenberg–Whitney / Edrei): with
F(w) = A(i√w) = Σ a_n w^n, a_n = b_n/(2n)! ≥ 0, b_n = ∫u^{2n}φ (F has order ½, genus 0), "all zeros of A on ℝ" ⟺ "all
zeros of F real negative" ⟺ the Toeplitz matrix [a_{i−j}] is totally positive (a PF sequence). Pólya/Jensen: the same
⟺ every Jensen polynomial of γ(n) = n!a_n is hyperbolic. Item D tests both forms at finite order.
Plücker relations (`OAI/Bridge/Corner.lean`) are identities of all 2×2 minors and contain no sign information;
PF_k is a sign condition on minors.

## A. Pólya's Φ (Ξ)

| order k | min normalised minor, 2200 configs in [−3,3] | negatives (confirmed / rechecked) | coalescent D_k |
|---|---|---|---|
| 2 | 2.3e−80277 (> 0) | 0 | > 0 on [−8, 8] |
| 3 | 3.3e−103362 (> 0) | 0 | > 0 |
| 4 | −2.6e−119 | 38, **0 of 8 confirmed** (floor: positive at 120 digits) | > 0 |
| 5 | **−8.94e−9** | 124 (4 of 8 confirmed, incl. the minimum) | **< 0 on x ∈ [−0.05, 0.05]**, min −3.93e−8 at x = 0 |
| 6 | −7.45e−11 | 139 (4 of 8) | > 0 |

**Verdict A.** Φ is positive, even, and passes PF₂, PF₃, PF₄ on every tested configuration and in the coalescent
limit; it **fails PF₅**. First negative minor: the principal 5×5 minor with equally spaced points, spacing 0.1
(u = v = {0.75, 0.85, 0.95, 1.05, 1.15}, or any translate), normalised −8.94e−9; Toeplitz T₅ is negative at δ = 0.05
(−3.6e−14) and δ = 0.1, T₆ at δ = 0.15, T₁₀ at δ = 0.2, none up to N = 27 at δ ≥ 0.3 (confirmed at 160 digits).
The coalescent D₅(0) < 0 (only at x = 0 ± 0.05) is the same failure in the limit of small spacing. Expected
"all nonnegative" does not hold, as Schoenberg/Bochner require.

## B. The L(η) kernel (conductor 108)

Evenness: exact by Fricke (odd part 0; direct sum vs reflection 1.9e−80). PF₂, PF₃: no negative minor (min
1.4e−35, 7.8e−67), D₂, D₃ > 0. **PF₄ fails**: 355 of 2200 minors negative (8/8 confirmed), min −2.28e−3 at the
principal minor u = v = {−2.25, −1.5, −0.75, 0}, spacing 0.75; D₄(x) < 0 on 0.1 ≤ |x| ≤ 0.5 (min −0.201 at
x = ±0.15); Toeplitz T₄ < 0 for every δ ∈ [0.15, 0.75]. PF₅: 136 negatives (min −1.63e−3); PF₆: 334 (min
−2.87e−4), D₆ < 0 on |x| ≤ 0.4 and 1.05 ≤ |x| ≤ 1.3.
**Verdict B.** The L(η) kernel fails at order 4 (one order earlier than Ξ), on spacings 0.15–0.75 in u, i.e.
arguments u − v within ±(0.1–2.25) of the origin.

## C. The finite levels

| kernel | even | smallest failing order | first negative minor (most negative at that order) | coalescent D_k < 0 at |
|---|---|---|---|---|
| triv5003 | yes | **3** | −1.49e−2: u = {0.5, 1.5, 2.5}, v = {−1.5, −0.5, 0.5} (spacing 1); T₃ < 0 for every δ ∈ [0.05, 1] | D₃: |x| ≤ 0.2 (normalised −1.0 at x = 0), 1.9 ≤ |x| ≤ 2.3 |
| triv20021 | yes | **3** | −1.10e−2: u = {−2.75, −1.75, −0.75}, v = {0, 1, 2}; T₅ (δ ≤ 0.5), T₄ (δ = 0.75, 1) | D₃: 0.7 ≤ |x| ≤ 1.15, 2.6 ≤ |x| ≤ 3.0 |
| eta5003 | no | **4** | −1.70e−3: u = {0.5, 1.25, 2, 2.75}, v = {−1.5, −0.75, 0, 0.75} (args u − v ∈ [−0.25, 4.25]); T₄ < 0 at shift s = −2 for δ ≤ 0.75 | D₄: x ∈ [1.45, 1.8] ∪ [2.0, 2.4] |
| eta20021 | no | **4** | −1.36e−3: u = {0.25, 1, 1.75, 2.5}, v = {−2.5, −1.75, −1, −0.25}; T₆ (s = −2, δ = 0.3) | D₄: x ∈ [2.15, 2.5] ∪ [2.7, 3.1] |

PF₂ holds for all four (log-concavity, as forward_zeros measured), PF₃ holds for the η rows (0 of 2200; D₃ > 0).

**Verdict C.** The prediction is reversed. The trivial row, whose zeros are all on its line, fails earliest
(PF₃ at both levels, the plateau-shaped φ_triv near u = 0 giving D₃(0) normalised −1.0 at p = 5003). The η rows fail
at order 4, and the failure is the L(η) kernel's own: the negative set of D₄ for η at p is the negative set of D₄
for eta108 (|x| ∈ [0.1, 0.5]) translated by u₀ = ½ log(p/108) = 1.918 (5003) and 2.611 (20021): predicted
[1.42, 1.82] ∪ [2.02, 2.42] and [2.11, 2.51] ∪ [2.71, 3.11], measured [1.45, 1.8] ∪ [2.0, 2.4] and
[2.15, 2.5] ∪ [2.7, 3.1] (grid 0.05). The same holds for D₆ (eta108: [−1.3, −1.05] ∪ [−0.4, 0.4] ∪ [1.05, 1.3];
η20021: [1.35, 1.55] ∪ [2.2, 3.0] ∪ [3.7, 3.9]; shift 2.61). So the failing configurations sit at argument
u − v ≈ ½ log(p/108) ± 0.5, i.e. t = e^{u−v} ≈ √(p/108) = √N: the window scale (log N in u), the scale on which θ_S
equals 6θ_η(t√(108/p)), not a separate scale attached to the level's own zeros. No PF_k test distinguishes the
two zero populations: the η-row failure order and location are inherited from L(η).

## D. Jensen polynomials and the Taylor-side total positivity

γ(n) = n!·b_n/(2n)! (the GORZ normalisation: F(w) = Σ γ(n)wⁿ/n! = A(i√w); for Ξ, F(w) = ξ(½ + √w)), b_n by the
trapezoid rule to 60+ digits (b₁, b₂ of Ξ agree with ξ''(½), ξ''''(½) to 20 digits). For the η rows (not even) the
even part A(z) = Re Λ(1 + iz) uses b_n and the odd part B(z)/z uses γ_B(n) = n!c_n/(2n+1)!, c_n = ∫u^{2n+1}φ.

| kernel | part | γ(0), γ(1), γ(2) | Jensen J^{d,n}, d ≤ 6, n ≤ 20 (126 pairs) | ASWE Toeplitz minors of a_n, orders 2–6 |
|---|---|---|---|---|
| Ξ | even | 0.497, 0.0115, 2.47e−4 | all hyperbolic | 0 negatives (≈ 2000 nonzero) |
| Λ_η(½+iz) | even | 1.23, 0.446, 0.137 | all hyperbolic | 0 negatives |
| triv5003 | even | 242, 399, 480 | all hyperbolic | 0 negatives |
| triv20021 | even | 652, 1470, 2410 | all hyperbolic | 0 negatives |
| eta5003 | A / B/z | 55.0, 162, 223 / 125, 151, 139 | all hyperbolic / all hyperbolic | 0 / 0 |
| eta20021 | A / B/z | 110, 523, 1050 / 327, 592, 774 | all hyperbolic / all hyperbolic | 0 / 0 |

(Hyperbolicity is an exact Sturm count of the polynomial rounded to 70 digits. The Gaussian control fails this count
spuriously because its Jensen polynomials are c(1 + X/4)^d, a d-fold root; the Gumbel control is not even and its
A/B split has no real-rootedness claim.)
**Verdict D.** In the form where real-rootedness is a total-positivity statement (Edrei/ASWE on a_n = b_n/(2n)!)
and in Jensen's form, every kernel passes every tested order: Ξ, Λ_η, both triv rows, and both parts A, B of both η
rows. This is consistent with RH/GRH and with forward_zeros (A and B have only real zeros, 65–80 each, in
(0, 40]); finite d, n probe only the global shape.

## E. Order of departure for the η rows, by U (|u|, |v| ≤ U; arguments |u − v| ≤ 2U)

| kernel | U = 0.5 | U = 1 | U = 2 | U = 4 |
|---|---|---|---|---|
| eta5003 | PF₂–PF₅ hold; PF₆: 6/600 negative, min −1.2e−32 (confirmed) | PF₄: 7/600 (min −1.7e−13), PF₆ 10/600 | PF₄: 53/600 (min −1.9e−4) | PF₄: 43/600 (min −6.2e−5) |
| eta20021 | **PF₂–PF₆ all hold** (0/600 each) | PF₂–PF₅ hold; PF₆: 6/600 (min −8.4e−33) | PF₄: 21/600 (min −2.2e−6) | PF₄: 24/600 (min −2.6e−5) |
| eta108 (reference) | PF₄ fails: 530/600 (min −2.5e−7) | PF₄: 352/600 | PF₄: 159/600 (min −2.3e−3) | PF₄: 79/600 |

**Verdict E.** Inside |u|, |v| ≤ U the η row looks PF₆ for U = 0.5 at p = 20021 and PF₅ for U = 0.5 at 5003; it
starts to fail once 2U reaches the translated L(η) feature at |u − v| ≈ u₀ − 0.5 (1.4 at 5003, 2.1 at 20021),
with the large (≥ 1e−6) violations at U = 2. Read against the prompt's picture: near the origin in u the η row is
not yet equal to L(η) (it is the Fricke/D-side and the bulk of θ_S, which for |x| ≤ 1 shows no negative PF_k minor
to k = 6), and it fails exactly where it does equal (a translate of) L(η)'s kernel, with L(η)'s own failure
order 4. It does not "look totally positive where it equals L(η)": the L(η) kernel is itself only PF₃.

## Runtimes

`tp_run.py` per kernel (single thread, run in parallel): polya 7 s, eta108 7 s, triv5003 30 s, triv20021 53 s,
eta5003 33 s, eta20021 49 s, gauss 7 s, gumbel 10 s, box 2 s; `tp_tables.py` < 1 s.

## Caveats

Finite tests: k ≤ 6 (Toeplitz N ≤ 80), u, v ∈ [−3, 3] or [−U, U] on a 0.01 lattice, m ≤ 46, d ≤ 6, n ≤ 20. Counts of
"negatives" include values at the precision floor; only the "confirmed" ones (recomputed at 120 digits, agreement
< 1e−6) are claimed, and each table's minimum is confirmed unless marked. In the Pólya U ≥ 2 PF₄ blocks the reported
negatives (−1e−199, −9e−249) are floor artefacts (positive at 120 digits). Minima printed as 0 in the float tables are positive
mpmath values below the double range (Pólya PF₂: 2.3e−80277, PF₃: 3.3e−103362, from entries such as Φ(6) = e^{−πe^{12}}).

---

### T0. Kernels and checks

| kernel | note | phi > 0 on grid | int phi (= transform at 0) | reference | odd/even L1 | symmetry check | runtime (s) |
|---|---|---|---|---|---|---|---|
| polya | Polya Phi; Phi(-u) = Phi(u) (Jacobi) | True | 0.49712077818831410991 | 0.49712077818831410991 | 0 | 1.58e-57 | 7 |
| eta108 | theta_eta(e^u) e^{u/2}; theta(1/t) = t theta(t) (Fricke W_108, eps = +1) | True | 1.23139474132949868561 | 1.2313947413294986855 | 0 | 1.9e-80 | 7 |
| triv5003 | theta_S(e^u) e^u at p = 5003 (triv row); u < 0 by Fricke theta_S(1/y) = y^2 theta_D(y) | True | 242.312238284283922777 |  | 0 | 6.54e-80 | 30 |
| triv20021 | theta_S(e^u) e^u at p = 20021 (triv row); u < 0 by Fricke theta_S(1/y) = y^2 theta_D(y) | True | 651.729922986134013081 |  | 0 | 5.27e-80 | 53 |
| eta5003 | theta_S(e^u) e^u at p = 5003 (eta row); u < 0 by Fricke theta_S(1/y) = y^2 theta_D(y) | True | 55.0204731757360908867 |  | 0.995 | 2.66e-79 | 33 |
| eta20021 | theta_S(e^u) e^u at p = 20021 (eta row); u < 0 by Fricke theta_S(1/y) = y^2 theta_D(y) | True | 110.070640754324980693 |  | 1 | 2.19e-76 | 49 |
| gauss | e^{-u^2}: PF_inf (Schoenberg), transform Gaussian (no zeros) | True | 1.77245385090551602729 |  | 0 |  | 7 |
| gumbel | e^{u - e^u}: PF_inf, transform Gamma(1+iz) (no zeros) | True | 0.99966626759030935322 |  | 0.264 |  | 10 |
| box | 1_{|u|<=1}: PF_2 only (transform 2 sin z/z has real zeros) | False | 2.01 |  | 0 |  | 2 |

### T1. PF_k minors det[phi(u_i - v_j)], u, v in [-3, 3] (0.01 lattice; >= 2200 configurations per order)

Entry: min normalised minor / negatives of total (negatives confirmed at 120 digits among those rechecked). Coalescent: min over x in [-8, 8] of the normalised D_k(x) = det[(-1)^j phi^(i+j)(x)], and the x-ranges where it is negative.

| kernel | k | min normalised minor | neg / total | confirmed / rechecked | config of min (u ; v) | coalescent min D_k | D_k < 0 on x in |
|---|---|---|---|---|---|---|---|
| polya | 2 | 0 | 0 / 2200 | 0 / 1 | [-2.83, -2.73] ; [1.72, 2.82] | 6.42e-16 | [] |
| polya | 3 | 0 | 0 / 2200 | 0 / 1 | [-2.65, -2.59, -2.41] ; [1.48, 2.59, 3.0] | 5.28e-46 | [] |
| polya | 4 | -2.62e-119 | 38 / 2200 | 0 / 8 | [0.03, 0.11, 0.2, 1.69] ; [0.12, 1.33, 2.47, 3.0] | 8.37e-91 | [] |
| polya | 5 | -8.94e-09 | 124 / 2200 | 4 / 8 | [0.75, 0.85, 0.95, 1.05, 1.15] ; [0.75, 0.85, 0.95, 1.05, 1.15] | -3.93e-08 | [[-0.05, 0.05]] |
| polya | 6 | -7.45e-11 | 139 / 2200 | 4 / 8 | [-1.75, -1.65, -1.55, -1.45, -1.35, -1.25] ; [-1.75, -1.65, -1.55, -1.45, -1.35, -1.25] | 4.44e-224 | [] |
| eta108 | 2 | 1.4e-35 | 0 / 2200 | 0 / 1 | [-2.88, -2.8] ; [1.4, 2.5] | 3.08e-07 | [] |
| eta108 | 3 | 7.76e-67 | 0 / 2200 | 0 / 1 | [2.02, 2.49, 2.71] ; [-2.93, -2.75, -1.35] | 5.88e-20 | [] |
| eta108 | 4 | -0.00228 | 355 / 2200 | 8 / 8 | [-2.25, -1.5, -0.75, 0.0] ; [-2.25, -1.5, -0.75, 0.0] | -0.201 | [[-0.5, -0.1], [0.1, 0.5]] |
| eta108 | 5 | -0.00163 | 136 / 2200 | 8 / 8 | [-2.5, -1.75, -1.0, -0.25, 0.5] ; [-2.5, -1.75, -1.0, -0.25, 0.5] | 2.32e-63 | [] |
| eta108 | 6 | -0.000287 | 334 / 2200 | 8 / 8 | [-2.75, -1.75, -0.75, 0.25, 1.25, 2.25] ; [-2.75, -1.75, -0.75, 0.25, 1.25, 2.25] | -0.000405 | [[-1.3, -1.05], [-0.4, 0.4], [1.05, 1.3]] |
| triv5003 | 2 | 7.36e-06 | 0 / 2200 | 0 / 1 | [-2.87, -2.73] ; [2.35, 2.97] | 1.45e-05 | [] |
| triv5003 | 3 | -0.0149 | 758 / 2200 | 8 / 8 | [0.5, 1.5, 2.5] ; [-1.5, -0.5, 0.5] | -1 | [[-2.3, -1.9], [-0.2, 0.2], [1.9, 2.3]] |
| triv5003 | 4 | -0.00253 | 78 / 2200 | 8 / 8 | [0.0, 1.0, 2.0, 3.0] ; [-2.0, -1.0, 0.0, 1.0] | 1.23e-28 | [] |
| triv5003 | 5 | -0.000204 | 806 / 2200 | 8 / 8 | [-3.0, -2.0, -1.0, 0.0, 1.0] ; [-1.25, -0.25, 0.75, 1.75, 2.75] | -0.00652 | [[-2.7, -2.3], [-1.55, -1.3], [-0.65, -0.35], [0.35, 0.65], [1.3, 1.55], [2.3, 2.7]] |
| triv5003 | 6 | -2.61e-06 | 438 / 2200 | 8 / 8 | [-2.0, -1.0, 0.0, 1.0, 2.0, 3.0] ; [-2.25, -1.25, -0.25, 0.75, 1.75, 2.75] | -0.00105 | [[-3.45, -3.35], [-2.0, -1.85], [-0.05, 0.05], [1.85, 2.0], [3.35, 3.45]] |
| triv20021 | 2 | 5.29e-05 | 0 / 2200 | 0 / 1 | [-1.5, -1.45] ; [-2.5, -2.45] | 5.88e-05 | [] |
| triv20021 | 3 | -0.011 | 766 / 2200 | 8 / 8 | [-2.75, -1.75, -0.75] ; [0.0, 1.0, 2.0] | -0.402 | [[-3.0, -2.6], [-1.15, -0.7], [0.7, 1.15], [2.6, 3.0]] |
| triv20021 | 4 | -0.00132 | 146 / 2200 | 8 / 8 | [-2.75, -1.75, -0.75, 0.25] ; [0.0, 1.0, 2.0, 3.0] | 6.2e-25 | [] |
| triv20021 | 5 | -1.3e-06 | 1038 / 2200 | 8 / 8 | [-2.25, -1.05, 0.15, 1.35, 2.55] ; [-2.5, -1.3, -0.1, 1.1, 2.3] | -0.00986 | [[-3.35, -3.0], [-2.25, -2.0], [-1.35, -0.9], [-0.05, 0.05], [0.9, 1.35], [2.0, 2.25], [3.0, 3.35]] |
| triv20021 | 6 | -1.04e-07 | 385 / 2200 | 8 / 8 | [-2.75, -2.25, -1.75, -1.25, -0.75, -0.25] ; [0.5, 1.0, 1.5, 2.0, 2.5, 3.0] | -0.000101 | [[-4.15, -4.05], [-2.7, -2.55], [-0.75, -0.7], [0.7, 0.75], [2.55, 2.7], [4.05, 4.15]] |
| eta5003 | 2 | 4.8e-226 | 0 / 2200 | 0 / 1 | [-2.76, -2.71] ; [1.36, 2.5] | 6.46e-09 | [] |
| eta5003 | 3 | 0 | 0 / 2200 | 0 / 1 | [-2.75, -2.59, -2.42] ; [1.3, 2.67, 2.72] | 5.39e-25 | [] |
| eta5003 | 4 | -0.0017 | 194 / 2200 | 8 / 8 | [0.5, 1.25, 2.0, 2.75] ; [-1.5, -0.75, 0.0, 0.75] | -0.0811 | [[1.45, 1.8], [2.0, 2.4]] |
| eta5003 | 5 | -0.000859 | 43 / 2200 | 8 / 8 | [-0.72, -0.25, 0.76, 1.83, 2.76] ; [-2.27, -1.51, -1.04, -0.44, 0.83] | 3.65e-80 | [] |
| eta5003 | 6 | -6.5e-05 | 198 / 2200 | 6 / 8 | [-0.75, 0.0, 0.75, 1.5, 2.25, 3.0] ; [-2.5, -1.75, -1.0, -0.25, 0.5, 1.25] | -5.38e-05 | [[0.6, 0.8], [1.5, 2.3], [3.0, 3.2]] |
| eta20021 | 2 | 0 | 0 / 2200 | 0 / 1 | [-2.86, -2.63] ; [1.98, 2.82] | 1.65e-09 | [] |
| eta20021 | 3 | 0 | 0 / 2200 | 0 / 1 | [-2.82, -2.75, -2.44] ; [1.92, 2.82, 2.9] | 8.99e-27 | [] |
| eta20021 | 4 | -0.00136 | 150 / 2200 | 8 / 8 | [0.25, 1.0, 1.75, 2.5] ; [-2.5, -1.75, -1.0, -0.25] | -0.0813 | [[2.15, 2.5], [2.7, 3.1]] |
| eta20021 | 5 | -0.00122 | 31 / 2200 | 4 / 8 | [-0.25, 0.5, 1.25, 2.0, 2.75] ; [-3.0, -2.25, -1.5, -0.75, 0.0] | 4.32e-86 | [] |
| eta20021 | 6 | -1.78e-08 | 146 / 2200 | 4 / 8 | [0.57, 0.78, 1.68, 2.53, 2.65, 2.73] ; [-2.96, -2.1, -0.65, 0.41, 0.55, 1.83] | -7.79e-05 | [[1.35, 1.55], [2.2, 3.0], [3.7, 3.9]] |
| gauss | 2 | 4.56e-06 | 0 / 2200 | 0 / 1 | [-2.76, -2.68] ; [1.91, 2.93] | 0.00049 | [] |
| gauss | 3 | 4.28e-14 | 0 / 2200 | 0 / 1 | [-2.64, -2.5, -2.33] ; [0.46, 1.66, 2.87] | 2.51e-10 | [] |
| gauss | 4 | 1.31e-19 | 0 / 2200 | 0 / 1 | [-2.71, -2.65, -2.56, -2.45] ; [0.59, 1.68, 1.76, 1.84] | 2.12e-19 | [] |
| gauss | 5 | 5.46e-34 | 0 / 2200 | 0 / 1 | [-2.7, -2.64, -2.35, -2.15, -2.01] ; [-0.39, 0.96, 2.32, 2.44, 2.76] | 4.21e-31 | [] |
| gauss | 6 | 9.42e-41 | 0 / 2200 | 0 / 1 | [1.55, 2.43, 2.53, 2.63, 2.74, 2.84] ; [-2.71, -2.64, -2.43, -1.94, -1.77, -0.53] | 2.63e-45 | [] |
| gumbel | 2 | 5.05e-80 | 0 / 2200 | 0 / 1 | [2.58, 2.64] ; [-2.96, -1.68] | 1.13e-07 | [] |
| gumbel | 3 | 2.77e-116 | 0 / 2200 | 0 / 1 | [2.37, 2.64, 2.89] ; [-2.99, -2.43, -1.43] | 2.87e-21 | [] |
| gumbel | 4 | 6.21e-118 | 0 / 2200 | 0 / 1 | [1.9, 2.39, 2.51, 2.64] ; [-2.84, -2.76, -1.73, -1.01] | 2.48e-41 | [] |
| gumbel | 5 | 2.46e-108 | 0 / 2200 | 0 / 1 | [1.75, 2.74, 2.87, 2.93, 2.99] ; [-2.94, -2.89, -2.82, -2.49, -2.44] | 9.73e-68 | [] |
| gumbel | 6 | 3.37e-163 | 0 / 2200 | 0 / 1 | [1.07, 2.13, 2.35, 2.42, 2.69, 2.76] ; [-2.93, -2.87, -2.4, -2.32, -2.07, -1.27] | 2.17e-100 | [] |
| box | 2 | 0 | 0 / 2200 | 0 / 1 | [0.41, 0.62] ; [0.15, 0.22] | n/a | n/a |
| box | 3 | -0.289 | 47 / 2200 | 8 / 8 | [-0.21, 0.38, 0.49] ; [-0.54, 0.56, 1.25] | n/a | n/a |
| box | 4 | -0.204 | 40 / 2200 | 8 / 8 | [-2.09, -1.58, -0.91, -0.14] ; [-2.01, -1.21, -0.97, 0.1] | n/a | n/a |
| box | 5 | -0.0962 | 5 / 2200 | 8 / 8 | [-0.32, -0.15, 0.15, 0.88, 1.08] ; [-1.3, -0.13, -0.01, 1.12, 1.55] | n/a | n/a |
| box | 6 | -0.125 | 9 / 2200 | 6 / 8 | [-0.89, 0.24, 0.3, 0.52, 2.02, 2.35] ; [-0.99, 0.5, 1.25, 1.31, 1.37, 1.89] | n/a | n/a |

### T2. Toeplitz sections T_N = [phi((i-j) delta - s)]: first N with det T_N < 0 (N <= Nmax; recheck at 160 digits)

| kernel | shift s | delta=0.05 | delta=0.1 | delta=0.15 | delta=0.2 | delta=0.3 | delta=0.4 | delta=0.5 | delta=0.75 | delta=1 |
|---|---|---|---|---|---|---|---|---|---|---|
| polya | 0 | **5** (-3.62e-14) | **5** (-8.94e-09) | **6** (-9.05e-07) | **10** (-3.6e-07) | none <= 27 | none <= 21 | none <= 17 | none <= 11 | none <= 9 |
| eta108 | 0 | **6** (-3.51e-35) | **5** (-1.05e-20) | **4** (-2.51e-12) | **4** (-2.02e-10) | **4** (-7.08e-08) | **4** (-3.98e-06) | **4** (-7.37e-05) | **4** (-0.00228) | **6** (-0.000287) |
| triv5003 | 0 | **3** (-5.52e-11) | **3** (-3.9e-09) | **3** (-5.12e-08) | **3** (-3.39e-07) | **3** (-5.34e-06) | **3** (-3.92e-05) | **3** (-0.000179) | **3** (-0.00209) | **3** (-0.00677) |
| triv20021 | 0 | **5** (-9.73e-28) | **5** (-1.47e-21) | **5** (-5.92e-18) | **5** (-1.84e-15) | **5** (-3.53e-12) | **5** (-3.56e-10) | **5** (-5.7e-09) | **4** (-2.68e-06) | **4** (-9.61e-06) |
| eta5003 | -2 | **4** (-2.14e-18) | **4** (-2.1e-14) | **4** (-5.19e-12) | **4** (-2.66e-10) | **4** (-7.01e-08) | **4** (-3.54e-06) | **4** (-6.22e-05) | **4** (-0.0017) | **7** (-0.000983) |
| eta5003 | -1 | **11** (-4.34e-96) | **12** (-5.58e-74) | **13** (-2.8e-61) | **16** (-4.02e-62) | **14** (-1.88e-36) | **10** (-6.24e-19) | none <= 19 | none <= 13 | none <= 10 |
| eta5003 | 0 | **13** (-8.44e-117) | **15** (-3.37e-94) | **17** (-2.28e-81) | **16** (-2.38e-58) | none <= 34 | none <= 26 | none <= 21 | none <= 14 | none <= 11 |
| eta5003 | 1 | **24** (-1.19e-267) | **19** (-4.23e-119) | none <= 61 | none <= 46 | none <= 31 | none <= 23 | none <= 19 | none <= 13 | none <= 10 |
| eta5003 | 2 | none <= 80 | none <= 80 | none <= 54 | none <= 41 | none <= 27 | none <= 21 | none <= 17 | none <= 11 | none <= 9 |
| eta5003 | 3 | none <= 80 | none <= 71 | none <= 47 | none <= 36 | none <= 24 | none <= 18 | none <= 15 | none <= 10 | none <= 8 |
| eta20021 | -2 | **10** (-2.44e-83) | **8** (-6.34e-41) | **8** (-1.19e-31) | **8** (-7.49e-26) | **6** (-2.41e-13) | **6** (-6.05e-10) | **7** (-4.6e-09) | none <= 11 | none <= 9 |
| eta20021 | -1 | **8** (-1.16e-52) | **8** (-2.64e-37) | **9** (-3.67e-34) | **10** (-6.09e-32) | **21** (-4.29e-58) | none <= 23 | none <= 19 | none <= 13 | none <= 10 |
| eta20021 | 0 | **38** (-0) | **21** (-3.04e-141) | none <= 67 | none <= 51 | none <= 34 | none <= 26 | none <= 21 | none <= 14 | none <= 11 |
| eta20021 | 1 | none <= 80 | none <= 80 | none <= 61 | none <= 46 | none <= 31 | none <= 23 | none <= 19 | none <= 13 | none <= 10 |
| eta20021 | 2 | none <= 80 | none <= 80 | none <= 54 | none <= 41 | none <= 27 | none <= 21 | none <= 17 | none <= 11 | none <= 9 |
| eta20021 | 3 | none <= 80 | none <= 71 | none <= 47 | none <= 36 | none <= 24 | none <= 18 | none <= 15 | none <= 10 | none <= 8 |
| gauss | 0 | none <= 80 (floor 46) | none <= 80 | none <= 54 | none <= 41 | none <= 27 | none <= 21 | none <= 17 | none <= 11 | none <= 9 |
| gumbel | -2 | none <= 80 | none <= 61 | none <= 41 | none <= 31 | none <= 21 | none <= 16 | none <= 13 | none <= 9 | none <= 7 |
| gumbel | -1 | **53** (0) [hi: None] | none <= 71 | none <= 47 | none <= 36 | none <= 24 | none <= 18 | none <= 15 | none <= 10 | none <= 8 |
| gumbel | 0 | none <= 80 (floor 34) | **52** (0) [hi: None] | none <= 54 | none <= 41 | none <= 27 | none <= 21 | none <= 17 | none <= 11 | none <= 9 |
| gumbel | 1 | none <= 80 (floor 25) | **41** (0) [hi: None] | **45** (0) [hi: None] | none <= 36 | none <= 24 | none <= 18 | none <= 15 | none <= 10 | none <= 8 |
| gumbel | 2 | none <= 80 (floor 20) | none <= 61 (floor 29) | **37** (0) [hi: None] | none <= 31 | none <= 21 | none <= 16 | none <= 13 | none <= 9 | none <= 7 |
| gumbel | 3 | none <= 80 (floor 17) | none <= 51 (floor 22) | none <= 34 (floor 30) | none <= 26 | none <= 17 | none <= 13 | none <= 11 | none <= 7 | none <= 6 |
| box | 0 | none <= 80 (floor 2) | none <= 80 (floor 2) | none <= 54 (floor 2) | none <= 41 (floor 2) | none <= 27 (floor 2) | none <= 21 (floor 2) | none <= 17 (floor 2) | none <= 11 (floor 2) | none <= 9 (floor 2) |

### T3. First failing order (smallest k with a confirmed negative minor) and where

| kernel | from random+structured k<=6 | from coalescent D_k | from Toeplitz (min over delta, s) | most negative minor at that k: value, u ; v |
|---|---|---|---|---|
| polya | 5 | 5 | 5 (delta=0.05, s=0) | -8.94e-09, [0.75, 0.85, 0.95, 1.05, 1.15] ; [0.75, 0.85, 0.95, 1.05, 1.15] |
| eta108 | 4 | 4 | 4 (delta=0.15, s=0) | -0.00228, [-2.25, -1.5, -0.75, 0.0] ; [-2.25, -1.5, -0.75, 0.0] |
| triv5003 | 3 | 3 | 3 (delta=0.05, s=0) | -0.0149, [0.5, 1.5, 2.5] ; [-1.5, -0.5, 0.5] |
| triv20021 | 3 | 3 | 4 (delta=0.75, s=0) | -0.011, [-2.75, -1.75, -0.75] ; [0.0, 1.0, 2.0] |
| eta5003 | 4 | 4 | 4 (delta=0.05, s=-2) | -0.0017, [0.5, 1.25, 2.0, 2.75] ; [-1.5, -0.75, 0.0, 0.75] |
| eta20021 | 4 | 4 | 6 (delta=0.3, s=-2) | -0.00136, [0.25, 1.0, 1.75, 2.5] ; [-2.5, -1.75, -1.0, -0.25] |
| gauss | None | None | none |  |
| gumbel | None | None | none |  |
| box | 3 | None | none | -0.289, [-0.21, 0.38, 0.49] ; [-0.54, 0.56, 1.25] |

### T4. Item E: PF_k inside |u|, |v| <= U (600 configurations per (U, k): 400 random, 200 structured)

Entry: negatives / total [confirmed / rechecked at 120 digits] (min normalised minor).

| kernel | U | k=2 | k=3 | k=4 | k=5 | k=6 |
|---|---|---|---|---|---|---|
| polya | 0.5 | 0/600 [0/0] (2.76e-05) | 0/600 [0/0] (5.69e-08) | 0/600 [0/0] (1.17e-10) | 45/600 [8/8] (-8.94e-09) | 27/600 [8/8] (-6.54e-09) |
| polya | 1.0 | 0/600 [0/0] (7.74e-32) | 0/600 [0/0] (3.63e-52) | 0/600 [0/0] (1.13e-76) | 33/600 [8/8] (-8.94e-09) | 14/600 [8/8] (-7.45e-11) |
| polya | 2.0 | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 1/600 [0/2] (-1.12e-199) | 22/600 [7/8] (-8.94e-09) | 16/600 [4/8] (-7.45e-11) |
| polya | 4.0 | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 25/600 [0/8] (-8.6e-249) | 42/600 [4/8] (-8.94e-09) | 53/600 [4/8] (-7.45e-11) |
| eta108 | 0.5 | 0/600 [0/0] (0.00114) | 0/600 [0/0] (1.33e-09) | 530/600 [8/8] (-2.48e-07) | 266/600 [8/8] (-1.07e-12) | 563/600 [8/8] (-5.77e-18) |
| eta108 | 1.0 | 0/600 [0/0] (0.00114) | 0/600 [0/0] (1.33e-09) | 352/600 [8/8] (-0.000421) | 57/600 [8/8] (-4.32e-09) | 280/600 [8/8] (-1.18e-11) |
| eta108 | 2.0 | 0/600 [0/0] (1.08e-05) | 0/600 [0/0] (1.33e-09) | 159/600 [8/8] (-0.00228) | 63/600 [8/8] (-0.00163) | 149/600 [8/8] (-0.000227) |
| eta108 | 4.0 | 0/600 [0/0] (1.07e-183) | 0/600 [0/0] (0) | 79/600 [8/8] (-0.00228) | 36/600 [8/8] (-0.00163) | 72/600 [8/8] (-0.000287) |
| triv5003 | 0.5 | 0/600 [0/0] (2.49e-05) | 461/600 [8/8] (-0.000179) | 0/600 [0/0] (1.2e-17) | 82/600 [8/8] (-1.28e-15) | 44/600 [8/8] (-9.54e-29) |
| triv5003 | 1.0 | 0/600 [0/0] (2.49e-05) | 304/600 [8/8] (-0.00677) | 0/600 [0/0] (1.2e-17) | 208/600 [8/8] (-2.92e-10) | 46/600 [8/8] (-1.22e-15) |
| triv5003 | 2.0 | 0/600 [0/0] (2.49e-05) | 241/600 [8/8] (-0.00883) | 14/600 [8/8] (-9.92e-05) | 292/600 [8/8] (-1.68e-06) | 101/600 [8/8] (-1.05e-08) |
| triv5003 | 4.0 | 0/600 [0/0] (1.24e-23) | 189/600 [8/8] (-0.0137) | 18/600 [8/8] (-0.00245) | 181/600 [8/8] (-0.000111) | 96/600 [8/8] (-2.39e-05) |
| triv20021 | 0.5 | 0/600 [0/0] (5.72e-05) | 7/600 [8/8] (-9.82e-10) | 0/600 [0/0] (6.36e-19) | 416/600 [8/8] (-1e-13) | 2/600 [4/4] (-1.07e-38) |
| triv20021 | 1.0 | 0/600 [0/0] (5.01e-05) | 172/600 [8/8] (-0.000145) | 0/600 [0/0] (6.36e-19) | 360/600 [8/8] (-1.68e-09) | 13/600 [8/8] (-1.05e-15) |
| triv20021 | 2.0 | 0/600 [0/0] (5.01e-05) | 193/600 [8/8] (-0.00287) | 33/600 [8/8] (-9.61e-06) | 301/600 [8/8] (-7.24e-08) | 78/600 [8/8] (-2.02e-11) |
| triv20021 | 4.0 | 0/600 [0/0] (2.24e-24) | 168/600 [8/8] (-0.00641) | 36/600 [8/8] (-0.000965) | 241/600 [8/8] (-6.4e-07) | 98/600 [8/8] (-5.4e-06) |
| eta5003 | 0.5 | 0/600 [0/0] (0.000742) | 0/600 [0/0] (2.65e-08) | 0/600 [0/0] (1.02e-14) | 0/600 [0/0] (2.43e-23) | 6/600 [8/8] (-1.18e-32) |
| eta5003 | 1.0 | 0/600 [0/0] (2.63e-08) | 0/600 [0/0] (1.34e-14) | 7/600 [8/8] (-1.66e-13) | 0/600 [0/0] (9.5e-26) | 10/600 [8/8] (-4.35e-16) |
| eta5003 | 2.0 | 0/600 [0/0] (3.84e-38) | 0/600 [0/0] (6.58e-40) | 53/600 [8/8] (-0.000191) | 7/600 [8/8] (-7.08e-06) | 44/600 [8/8] (-6.62e-12) |
| eta5003 | 4.0 | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 43/600 [7/8] (-6.21e-05) | 19/600 [5/8] (-2.9e-05) | 48/600 [4/8] (-0.000153) |
| eta20021 | 0.5 | 0/600 [0/0] (2.12e-06) | 0/600 [0/0] (1.59e-10) | 0/600 [0/0] (6.04e-14) | 0/600 [0/0] (1.71e-20) | 0/600 [0/0] (5.72e-29) |
| eta20021 | 1.0 | 0/600 [0/0] (1.25e-14) | 0/600 [0/0] (1.42e-24) | 0/600 [0/0] (6.46e-38) | 0/600 [0/0] (2.2e-38) | 6/600 [8/8] (-8.43e-33) |
| eta20021 | 2.0 | 0/600 [0/0] (3.09e-51) | 0/600 [0/0] (8.54e-138) | 21/600 [8/8] (-2.24e-06) | 2/600 [4/4] (-1.77e-15) | 15/600 [8/8] (-4.35e-13) |
| eta20021 | 4.0 | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 24/600 [7/8] (-2.65e-05) | 13/600 [4/8] (-0.000317) | 47/600 [4/8] (-7.69e-06) |
| gauss | 0.5 | 0/600 [0/0] (0.00249) | 0/600 [0/0] (4.73e-08) | 0/600 [0/0] (1.14e-14) | 0/600 [0/0] (4.72e-23) | 0/600 [0/0] (4.48e-33) |
| gauss | 1.0 | 0/600 [0/0] (0.00245) | 0/600 [0/0] (4.6e-08) | 0/600 [0/0] (1.02e-14) | 0/600 [0/0] (3.73e-23) | 0/600 [0/0] (3.17e-33) |
| gauss | 2.0 | 0/600 [0/0] (7.06e-05) | 0/600 [0/0] (1.03e-08) | 0/600 [0/0] (6.25e-15) | 0/600 [0/0] (1.64e-23) | 0/600 [0/0] (7.36e-34) |
| gauss | 4.0 | 0/600 [0/0] (6.55e-08) | 0/600 [0/0] (2.37e-15) | 0/600 [0/0] (5.59e-27) | 0/600 [0/0] (4.04e-42) | 0/600 [0/0] (5.64e-48) |
| gumbel | 0.5 | 0/600 [0/0] (0.000534) | 0/600 [0/0] (4.04e-10) | 0/600 [0/0] (1.51e-18) | 0/600 [0/0] (2.73e-29) | 0/600 [0/0] (1.96e-42) |
| gumbel | 1.0 | 0/600 [0/0] (0.000347) | 0/600 [0/0] (2.4e-11) | 0/600 [0/0] (4.73e-21) | 0/600 [0/0] (1.22e-32) | 0/600 [0/0] (6.18e-47) |
| gumbel | 2.0 | 0/600 [0/0] (1.72e-09) | 0/600 [0/0] (6.56e-13) | 0/600 [0/0] (1.22e-25) | 0/600 [0/0] (1.51e-38) | 0/600 [0/0] (1.89e-59) |
| gumbel | 4.0 | 0/600 [0/0] (5.47e-230) | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 0/600 [0/0] (0) |
| box | 0.5 | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 0/600 [0/0] (0) | 0/600 [0/0] (0) |
| box | 1.0 | 0/600 [0/0] (0) | 17/600 [8/8] (-0.289) | 2/600 [4/4] (-0.167) | 2/600 [0/4] (-6.21e-83) | 0/600 [0/0] (0) |
| box | 2.0 | 0/600 [0/0] (0) | 13/600 [8/8] (-0.289) | 10/600 [8/8] (-0.204) | 1/600 [2/2] (-0.118) | 0/600 [0/0] (0) |
| box | 4.0 | 0/600 [0/0] (0) | 9/600 [8/8] (-0.289) | 11/600 [8/8] (-0.167) | 1/600 [0/2] (-1.24e-82) | 0/600 [0/0] (0) |

### T5. Item D: Jensen polynomials J^{d,n}(X) = sum_j C(d,j) gamma(n+j) X^j, d = 1..6, n = 0..20 (exact Sturm count)

| kernel | part | gamma(0..3) | (d,n) pairs | non-hyperbolic pairs | ASWE Toeplitz minors of a_n = gamma(n)/n!: negatives per order k=2..6 |
|---|---|---|---|---|---|
| polya | even (A) | 0.497, 0.0115, 0.000247, 4.99e-06 | 126 | none | 0 of 560 / 0 of 476 / 0 of 364 / 0 of 329 / 0 of 291 |
| eta108 | even (A) | 1.23, 0.446, 0.137, 0.0374 | 126 | none | 0 of 542 / 0 of 425 / 0 of 374 / 0 of 331 / 0 of 280 |
| triv5003 | even (A) | 242, 399, 480, 459 | 126 | none | 0 of 558 / 0 of 445 / 0 of 349 / 0 of 308 / 0 of 282 |
| triv20021 | even (A) | 652, 1.47e+03, 2.41e+03, 3.13e+03 | 126 | none | 0 of 554 / 0 of 442 / 0 of 364 / 0 of 307 / 0 of 280 |
| eta5003 | even (A) | 55, 162, 223, 224 | 126 | none | 0 of 577 / 0 of 425 / 0 of 396 / 0 of 328 / 0 of 284 |
| eta5003 | odd (B/z) | 125, 151, 139, 107 | 126 | none | 0 of 582 / 0 of 454 / 0 of 355 / 0 of 324 / 0 of 297 |
| eta20021 | even (A) | 110, 523, 1.05e+03, 1.47e+03 | 126 | none | 0 of 548 / 0 of 456 / 0 of 393 / 0 of 316 / 0 of 296 |
| eta20021 | odd (B/z) | 327, 592, 774, 819 | 126 | none | 0 of 559 / 0 of 465 / 0 of 370 / 0 of 322 / 0 of 298 |
| gauss | even (A) | 1.77, 0.443, 0.111, 0.0277 | 126 | 3,0, 3,1, 3,2, 3,3, 3,4, 3,5, 3,6, 3,7, 3,8, 3,9, 3,10, 3,11 ... (84) | 0 of 593 / 0 of 469 / 0 of 394 / 0 of 308 / 0 of 316 |
| gumbel | even (A) | 1, 0.975, 1.76, 4.08 | 126 | 2,0, 2,1, 2,2, 3,0, 3,1, 3,2, 4,0, 4,1, 4,2, 4,3, 5,0, 5,1 ... (18) | 0 of 608 / 1 of 451 / 0 of 386 / 0 of 344 / 2 of 320 |
| gumbel | odd (B/z) | -0.574, -0.865, -1.58, -3.26 | 126 | 2,0, 2,1, 2,2, 3,0, 3,1, 3,2, 4,0, 4,1, 4,2, 4,3, 5,0, 5,1 ... (18) | 0 of 555 / 455 of 455 / 1 of 394 / 311 of 311 / 0 of 302 |
