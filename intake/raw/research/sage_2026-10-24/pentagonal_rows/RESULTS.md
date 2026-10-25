# The joint Weil window form with the pentagonal rows added (2026-10-24)

Question (Tom, 2026-10-24, "record and try all 3"; LIVE_PROOF §7.2 bit 13, §7.11 stitch (1)): add to the joint form
W_joint = W_0 + W_η + W_η̄ of `../joint_weil/` (Brandt rows of D = −108 at p = 5003, 20021, 50021; N = 46, 185, 463),
one at a time and then together, (a) the golden pair f₆, f₆^σ at level 167, (b) the icosian photon line ζ_{ℚ(√5)},
(c) the golden-census CM rows of receipt 141. Does any of them pay the η rows' near-band deficit, and does the pole?

Scripts and rerun commands: `README.md`. Every number names its script; full tables: `tables.md` (`pent_tables.py`).

**Caveats, binding on every table.** Same as `../joint_weil/RESULTS.md`: windows are short (L = log N = 3.83, 5.22, 6.14);
every form is fixed by zeros below height ≈ 40 (where GRH is verified numerically; here, zeros to 40 for every factor),
nothing is information about high zeros; eigenvalues are generalized Rayleigh quotients inside a 6-dim ("thesis") or
16-dim ("cosine") span, and the sign of near-band blocks depends on the span and on the split. New caveat for (a): the
golden pair enters through the shift L(f, s + ½) (below); its kernel is positive everywhere, which is a property of the
shifted Γ-factor, not of the Brandt structure. The rows are added with weight 1 each.

## Conventions (`pentagonal_weil.py` docstring)

As `../joint_weil/joint_weil.py` (imported, not modified): g even, support [−L/2, L/2], comb sees exactly n < N;
W_r = Pole_r + Arch_r − Comb_r; Pole_r = 2M₀M₀ᵀ for a row with a pole (every pole here is at s = 1, so **every pole term is
the same rank-one matrix**; the total pole of a configuration is (#pole rows)·2M₀M₀ᵀ). For Γ-factor ∏_j Γ_ℝ(s + μ_j) and
conductor q: k(τ) = log q + Σ_j [−log π + Re ψ((½ + μ_j)/2 + iτ/2)], computed in real space; gate: the generalized code
reproduces joint_weil's arch108 and archzeta to 1.2e−15 and 0 (relative), all three windows.

**The weight shift for (a), stated.** Arithmetic L(f, s) = Σ a_n n^{−s}, Λ(s) = 167^{s/2} Γ_ℂ(s) L(f, s) = −Λ(2 − s), critical line
Re s = 1. The joint form uses L(f, s + ½) = Σ (a_n/√n) n^{−s}: critical line Re s = ½, Γ_ℂ(s + ½) ∝ Γ_ℝ(s + ½)Γ_ℝ(s + 3/2)
(μ = ½, 3/2), conductor 167, kernel k_f(τ) = 2 Re ψ(1 + iτ) + log(167/4π²), Λ_f(p^k) = (α^k + β^k) log p with
α + β = a_p/√p, αβ = 1 (p ≠ 167), and Λ_f(167^k) = (a₁₆₇/√167)^k log 167, a₁₆₇ = −1.

Kernels at τ = 0 and their roots: k_f(0) = +0.2878 (no root: positive on all of [0, ∞)); ζ_{ℚ(√5)}: −9.1349, root 2.826,
k(τ₀) = log 5; CM rows (Γ_ℂ(s), conductor |D|): |D| = 15: −4.895 (root 1.649), 43: −3.842 (1.008), 120: −2.815 (0.649),
163: −2.509 (0.571); for reference 108: −2.921 (0.678).

## Step 1. The added objects and their checks (`pent_lfun.sage 40`, log `pent_lfun.log`; `pentagonal_weil.py`)

**(a) Golden pair.** `Newforms(Gamma0(167), 2)` has orbits of degree 2 and 12; the degree-2 orbit has Hecke field
x² + x − 1, a₂ = a0 (a root), a₁₆₇ = −1. Embeddings: `f6_s1` a₂ = −φ = −1.6180, `f6_s2` a₂ = φ − 1 = 0.6180.
Λ from the Satake recursion = Λ from −L′/L of the Dirichlet series to 9.8e−15 (n ≤ 3000). Dokchitser (53 bits): conductor
167, Γ_ℂ, weight 2, ε = −1: residuals **2.9e−17, 2.6e−17**; ε = +1: 0.63, 1.28; conductor 166: 1.0e−2, 2.0e−2. At 192 bits:
4.4e−60, 1.0e−58. Root number −1: L(f, 1) = 0, L′(f, 1) = 0.819642283577, 1.116700773063 (= receipt 141's L′ values),
one central zero each, plus 43 zeros in (0, 40] each (first: 2.6874874940, 4.2823728136 / 3.2903596035, 4.7180661798).

**(b) ζ_{ℚ(√5)} = ζ·L(χ₅).** Dokchitser: conductor 5, Γ_ℝ(s)², pole at 1: **5.4e−20** (conductor 1: 3.7e−4); L(χ₅) alone,
conductor 5, Γ_ℝ(s): 5.4e−20. Zeros: ζ 6, L(χ₅) 16 in (0, 40] (γ₁ = 6.6484533447).

**(c) Golden-census CM rows.** Receipt 141 is `thesis_final/11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census`
(the 16_riemann_hypothesis receipt 141 is the ratio-constancy gate, not a census): the fundamental Heegner D for 167,
with rungs c_D. The four requested D are one per rung class: −15 (φ), −43 (φ⁻¹), −120 (√5), −163 (2). Class groups
(Sage): h = 2, 1, 4, 1 with Cl = ℤ/2, 1, (ℤ/2)², 1 — **every class-group character is a genus character, so no weight-1
cusp form occurs**: L(s, χ) = L(χ_{d₁}, s)L(χ_{d₂}, s), D = d₁d₂. Rows: D = −15: ζ·L(χ₋₁₅) (pole), L(χ₋₃)L(χ₅); D = −43:
ζ·L(χ₋₄₃) (pole) only; D = −120: ζ·L(χ₋₁₂₀) (pole), L(χ₋₃)L(χ₄₀), L(χ₅)L(χ₋₂₄), L(χ₈)L(χ₋₁₅); D = −163: ζ·L(χ₋₁₆₃) (pole)
only. 8 rows, 4 with poles. Check: (1/w)Σ_Q χ(Q) r_Q(n) over the reduced forms equals the product's coefficients for
n ≤ 1500, all 8 rows. Dokchitser, Γ_ℂ(s), conductor |D|, ε = +1: residuals 3.8e−18 to 2.8e−17 for the 8 rows; each
L(χ_d), d ∈ {−3, 5, 8, −15, −24, 40, −120, −43, −163}, alone: ≤ 6.2e−15 (53 bits), ≤ 1.9e−56 (192 bits). Zeros in (0, 40]:
13, 16, 19, 23, 26, 29, 36, 30, 38 respectively (L(χ₋₁₆₃): γ₁ = 0.2029013375; L(χ₋₄₃): 0.8364007744).

**Explicit formula** (Gaussian h(t) = e^{−t²/2σ²}, σ = 0.25, 0.5, 1; comb with Λ to n = 20000; zero side = 2Σ_{0<γ≤40} ĥ(γ)
+ central zeros): all 13 objects agree to **max |diff| = 1.8e−15** (target 1e−8). Window form vs zero sum (N = 463, thesis
span): max|W − Σ_γ ĝĝ|/max|W| = 6e−5 to 1.8e−3 (tail max ĝ(40) = 8.4e−3); min eigenvalues agree (e.g. f6_s1 3.928e−4 vs
3.920e−4, CM−163 2.218e−3 vs 2.212e−3). Every added full form is PSD on both spans at all three N (cosine-span minima down
to −1.9e−13 = 0 at machine precision).

## Step 2. The CM rows on the Brandt module (`pent_brandt.sage p`, logs `pent_brandt_<p>.log`)

At p = 5003 the census D = −15, −43, −163 are **split** ((D/5003) = +1): their CM points are ordinary, no supersingular
cells, no Brandt row. Only D = −120 is inert at 5003. So the pairings were computed at 5003 (D = −120), at 5039 (the first
prime > 5003 with all four D inert), and at 20021, 50021 (D = −15, −43 inert; −120, −163 split).

| p | D | cells (units) | C = S(1) | rows matched | S_χ(n) = C·a_χ(n) exact for n < | p/|D| | cross pairings |
|---|---|---|---|---|---|---|---|
| 5003 | −120 | 303, 306, 392, 393 (2,2,2,2) | 8 | all 4 genus rows | 42 | 41.7 | 0 for n < 42 |
| 5039 | −15 | 117, 118 (2,2) | 4 | ζL(χ₋₁₅), L(χ₋₃)L(χ₅) | 336 | 335.9 | 0 for n < 336 |
| 5039 | −43 | 207 (2) | 2 | ζL(χ₋₄₃) | 120 | 117.2 | — |
| 5039 | −120 | 35, 206, 211, 394 | 8 | all 4 | 42 | 42.0 | 0 for n < 42 |
| 5039 | −163 | 212 (2) | 2 | ζL(χ₋₁₆₃) | 34 | 30.9 | — |
| 20021 | −15 / −43 | 2 cells / 1 cell | 4 / 2 | as above | 1335 / 466 | 1334.7 / 465.6 | 0 for n < 1335 |
| 50021 | −15 / −43 | 2 cells / 1 cell | 4 / 2 | as above | 3335 / 1164 | 3334.7 / 1163.3 | 0 for n < 3335 |

The window identity holds as **S_χ(n) = h·|O_D^×|·a_χ(n) = 2h·a_χ(n)** (C = 8, 4, 2 for h = 4, 2, 1; the D = −108 rows had
C = 6 = 3·2), exact up to the first integer ≥ p/|D| (one level slightly beyond: D = −163 at 5039, exact to 33 > 30.9). Each
cell carries one oriented embedding pair (2m/u = 2), total 2h(1 − (D/p))/2 = 2h as Eichler's count requires. The Weil forms
below use the L-function coefficients directly (on the N = 46 window the D = −120 and −163 Brandt rows are not exact:
p/|D| = 41.7, 30.9 < 46).

## Step 3. The joint forms (`pentagonal_weil.py`, log `pentagonal_weil.log`; tables `tables.md`)

Configurations: base (3 rows, 1 pole); + (a) (5 rows, 1 pole); + (b) (4 rows, 2 poles); + (c) (11 rows, 5 poles);
+ (a)+(b)+(c) (14 rows, 6 poles); and + (c) per discriminant (`tables.md`). Base numbers reproduce `../joint_weil` exactly
(Joint NearB +5.182e−3, −0.1827, −0.4501 thesis; 2NearB_η −0.0205, −0.387, −0.359).

**Full forms.** W_joint min (thesis): base 2.19, 0.515, 0.105; +(a) 7.92, 5.79, 5.78; +(b) 2.21, 0.524, 0.108; +(c) 15.2,
13.2, 11.9; union 20.6, 16.4, 15.6 (cosine: same to ≤ 1 %, base 2.16, 0.504, 8.3e−3). All PSD, as the explicit formula with
zeros on the line requires.

**Split B at τ₀ = 6.2898 (collapsed), joint near block: min eigenvalue [# negative] / pole multiple needed (actual 1; inf =
negative on M₀^⊥):**

| config | thesis N = 46 | N = 185 | N = 463 | cosine N = 46 | N = 185 | N = 463 |
|---|---|---|---|---|---|---|
| base | +5.2e−3 [0] / 0.95 | −0.183 [1] / 1.03 | −0.450 [1] / inf | −4.3e−8 [1] / 1.04 | −0.203 [2] / inf | −0.688 [2] / inf |
| + (a) golden pair | **+0.0182** [0] / 0.27 | **+3.39** [0] / 0.42 | **+2.85** [0] / 0.50 | −3.6e−16 [0] / 0.38 | −3.6e−9 [0] / 0.49 | −4.1e−5 [1] / inf |
| + (b) ζ_{ℚ(√5)} | +5.3e−4 [0] / 0.98 | −0.294 [1] / 1.03 | −0.496 [1] / inf | −3.1e−4 [2] / inf | −0.396 [2] / inf | −0.974 [2] / inf |
| + (c) CM rows | **+0.0485** [0] / 0.74 | **+8.96** [0] / 0.87 | **+11.31** [0] / 0.90 | −2.6e−13 [0] / 0.75 | −1.9e−7 [1] / 1.08 | −3.0e−5 [1] / inf |
| + (a)+(b)+(c) | **+0.0606** [0] / 0.67 | **+11.55** [0] / 0.80 | **+15.53** [0] / 0.85 | −2.0e−13 [0] / 0.67 | −1.7e−7 [1] / 1.05 | −1.8e−5 [1] / inf |

(Eigenvalue tolerance 3e−8·max(1, #rows/3); values between it and −1e−8 are noise-level. The cosine-span residuals are
stable under doubling both quadratures to all printed digits, `pent_diag.py`, log `pent_diag.log`.)

**The pole-free blocks (split B): λ_min of Σ NearB over the rows without a pole [#neg]; total pole Ptot on that block's
lowest direction; λ_min after adding Ptot:**

| config | basis | N = 46 | N = 185 | N = 463 |
|---|---|---|---|---|
| base (η, η̄) | thesis | −0.0205 [1]; 0.033; −0.0204 | −0.387 [2]; 1.55; −0.351 | −0.359 [1]; 1.12; −0.340 |
| + (a) (η, η̄, f, f^σ) | thesis | −2.96e−3 [1]; 0.004; −1.23e−3 | **+0.138**; 0.48; +0.317 | **+0.0306**; 0.81; +0.296 |
| + (b) (pole-free part = base) | thesis | as base; Ptot 0.067 → −0.0204 | as base; 3.09 → −0.3505 | as base; 2.25 → −0.3397 |
| + (c) (η, η̄, 4 genus rows) | thesis | −0.0108 [1]; 8.96; +0.0169 | **+6.6e−3**; 55.4; +2.18 | **+1.9e−3**; 62.3; +0.672 |
| union (η, η̄, f, f^σ, 4 genus rows) | thesis | **+0.0204**; 0.021; +0.0228 | **+2.85**; 0.007; +2.85 | **+1.38**; 3.86; +1.65 |
| base | cosine | −0.031 [2]; 0.15; −0.031 | −0.402 [3]; 1.52; −0.366 | −0.360 [4]; 1.06; −0.344 |
| + (a) | cosine | −6.8e−3 [1]; 0.006; −4.3e−3 | −0.0286 [1]; 0.33; −1.5e−9 | −9.3e−3 [1]; 0.79; −2.0e−4 |
| + (c) | cosine | −0.0168 [1]; 11.7; 0 | −1.6e−5 [1]; 0.26; −7e−12 | −0.0124 [1]; 35.1; −5.4e−3 |
| union | cosine | −4.9e−8 [0]; 0.000; 0 | −2.4e−9 [0]; 0.000; 0 | −2.8e−3 [1]; 0.16; −2.0e−16 |

Total pole mass available (sup over the span, Ptot = #poles × 2M₀ᵀN⁻¹M₀; thesis): base 9.72, 17.38, 25.52; +(b) 19.4,
34.8, 51.0; +(c) 48.6, 86.9, 127.6; union 58.3, 104.3, 153.1. The added pole-free rows alone (Σ NearB of f, f^σ and/or the
4 genus rows), thesis: (a) +3.1e−3, +0.143, +0.0166; (c) −1.1e−3 [1], +6.3e−3, +1.2e−3; union +0.0183, +2.63, +1.19.

**Reference: the η rows' near deficit against the total pole.** λ_min(2NearB_η) = −0.0205, −0.387, −0.359 (thesis),
−0.031, −0.402, −0.360 (cosine). Adding the total pole of any configuration (1, 2, 5 or 6 poles) gives −0.0204, −0.350/−0.351,
−0.340 (thesis), −0.031, −0.365, −0.344 (cosine): **no multiple of the pole pays it, at any N, either span** (negative on
M₀^⊥: −0.0204, −0.350, −0.340 thesis; −0.031, −0.365, −0.344 cosine; `../joint_weil/joint_weil.json`). The total pole's
Rayleigh quotient on η's lowest direction: one pole 0.033, 1.55, 1.12; union (6 poles) 0.20, 9.27, 6.75.

**Who pays, on the base deficit directions** (split B, thesis; v_base = lowest direction of the base joint NearB, v_η = of
2NearB_η; entries Σ_added v^T NearB_r v with the pole part in brackets; full table in `tables.md`):

| N | base on v_base / one pole | 2NearB_η on v_η / one pole | + (a): v_base, v_η | + (b): v_base, v_η | + (c): v_base, v_η |
|---|---|---|---|---|---|
| 46 | +5.2e−3 / 0.035 | −0.0205 / 0.033 | +0.031 [0], +0.089 [0] | +0.002 [0.035], +0.026 [0.033] | +0.074 [0.139], +0.975 [0.134] |
| 185 | −0.183 / 8.90 | −0.387 / 1.55 | +6.81 [0], +3.78 [0] | −0.107 [8.90], −0.143 [1.55] | +13.17 [35.59], +14.55 [6.18] |
| 463 | −0.450 / 2.61 | −0.359 / 1.12 | +4.12 [0], +3.35 [0] | −0.033 [2.61], −0.100 [1.12] | +14.52 [10.45], +13.78 [4.50] |

(a) contributes with no pole at all; (b) contributes a negative total on both directions (its pole, 8.90 at N = 185, is
outweighed by its own comb near τ = 0); (c)'s total is positive but smaller than its pole part on v_base (its trivial rows'
combs eat most of their poles), and on v_η its comb-and-kernel part is positive (+8.4, +9.3 net of poles at N = 185, 463).

**Split A at τ₀ (hpay: near = pole + near kernel − whole comb), joint near min [#neg] / multiple:** thesis: base −1.33 [1]
inf, −0.626 [1] inf, −0.429 [1] inf; +(a) −0.759 [1] inf, **+3.00** 0.43, **+2.97** 0.50; +(b) −2.66 [1] inf, −0.383 [1] 1.31,
−2.7e−3 [1] 1.0001; +(c) −4.63 [1] inf, **+11.1** 0.86, **+11.7** 0.90; union −4.91 [1] inf, **+14.5** 0.79, **+15.6** 0.84.
Cosine: every configuration, every N, 5–6 negative directions, unpayable (base −4.2, −6.6, −7.9; union −15.0, −20.1, −25.1).

**The cosine-span residuals** (`pent_diag.py`): the lowest direction of the joint near block at N = 463 carries a near-band
mass fraction (1/π)∫₀^{τ₀}ĝ_v² of only 2.4e−4 (+a), 1.2e−5 (+c), 5.9e−6 (union) (base: 0.62); the deficits −4.1e−5, −3.0e−5,
−1.8e−5 are −0.17, −2.5, −3.0 times that near mass. At N = 185 (+c, union): near fraction 8.9e−8, 5.8e−8, deficit −1.9e−7,
−1.7e−7. So the remaining negative directions are far-band functions whose small near-band leakage meets a negative
multiplier; normalized to their near content they are O(1) negative.

**Basis-free multiplier profile on [0, τ₀]** (m = Σ_rows (k_r − 2D_r)): joint min always at τ = 0 (where the poles act):
base −37.2, −56.9, −88.0; union −145.9, −303.8, −487.2. Negative set in even window cells L|{m < 0}|/2π: base 1.28, 1.68, 2.03;
+(a) 0.71, 1.39, 1.46; +(b) 1.45, 1.74, 2.38; +(c) 0.67, 1.26, 1.90; union 0.68, 1.25, 1.89. Pole-free rows only: base 0.93,
1.94, 2.36; +(a) 0.53, 1.53, 1.78; +(c) 0.59, 0.80, 0.76; union 0.44, 0.58, 0.55 (min m_PF −7.4, −6.4, −9.7).

Per discriminant (thesis, split B joint near): D = −15: +0.0136, +0.239, +0.0519; −43: +0.0113, +0.754, −0.485 [1] (inf);
−120: +0.0238, +1.23, +0.368; −163: +0.0167, +2.31, +2.18 (`tables.md`).

## Step 4. Reading (numbers only)

**(b) the icosian photon line does not pay, at any N, on either span, in either split, and makes the joint near block
worse**: split B joint near −0.183 → −0.294 (N = 185), −0.450 → −0.496 (N = 463) thesis; −0.688 → −0.974 cosine; it adds a
second copy of the same rank-one pole (Rayleigh on the η deficit direction 1.55, 1.12, equal to the trivial row's) and a
comb whose near part exceeds its pole on the base deficit direction (net −0.107, −0.033). Its pole-free part is empty, so
the η deficit is untouched (−0.387, −0.359 → with 2 poles −0.3505, −0.3397).

**(a) the golden pair pays the joint near block on the thesis span at every N** (split B +0.0182, +3.39, +2.85 against base
+0.0052, −0.183, −0.450; with only 0.27–0.50 of the one pole needed), and in split A at N = 185, 463 (+3.00, +2.97); its
pole-free sum with the η rows is positive at N = 185, 463 (+0.138, +0.031) with **no pole**: it pays the η deficit by its
own near block (+3.78, +3.35 on η's lowest direction), not by a pole (it has none). On the cosine span it reduces the split-B
joint deficit from −0.203, −0.688 to −3.6e−9 (≈ 0), −4.1e−5 at N = 185, 463, the last negative on M₀^⊥ (unpayable by any
pole), and split A stays unpayable (−10.1, −10.1). Trend: thesis margin +0.018 → +3.39 → +2.85; cosine residual 0 → 0 → −4e−5.

**(c) the golden-census CM rows pay the joint near block on the thesis span at every N** (+0.0485, +8.96, +11.31; split A
+11.1, +11.7 at N = 185, 463), with 5 poles; the pole-free part (η rows + 4 genus rows) is positive at N = 185, 463 by
+6.6e−3, +1.9e−3 only, so most of the margin comes from the four trivial-character rows (pole minus own comb) and from the
genus rows' near blocks (+8.4, +9.3 net on η's direction). Per D: −43 alone fails at N = 463 (−0.485, unpayable); −163 alone
pays (+2.31, +2.18). On the cosine span: −2.6e−13 (0), −1.9e−7 (not paid: it would need 1.08 × the total pole present), −3.0e−5 (unpayable by any multiple).
Trend: thesis margin growing (+0.05 → +9.0 → +11.3); cosine residual 0 → −2e−7 → −3e−5.

**The union pays on the thesis span at every N** (split B +0.0606, +11.55, +15.53; split A +14.5, +15.6 at N = 185, 463;
pole-free block alone +0.0204, +2.85, +1.38), and on the cosine span reduces the split-B joint deficit from −0.688 to −1.8e−5
at N = 463 (paid at N = 46; at N = 185 −1.7e−7, not paid: it would need 1.05 × the Ptot present; unpayable by any multiple at N = 463); split A on the cosine span
is unpayable everywhere (−15.0, −20.1, −25.1, 5–6 negative directions). **The η rows' own near deficit is paid by no number
of poles in any configuration** (−0.0205, −0.351, −0.340 with 6 poles, thesis); wherever a joint block is paid, the payer is
the added rows' pole-free near blocks (and, for (c), the trivial-character rows' pole surplus on M₀), never the trivial
row's pole reaching the η direction. The negative multiplier set of the joint form shrinks from 2.03 to 1.89 cells at
N = 463 (pole-free: 2.36 → 0.55); one rank-one pole covers at most one.

Caveats: L ≤ 6.14; zeros below height 40 decide every number; the thesis span (6 low-frequency functions, cond 1e7) has no
direction of the kind that carries the cosine-span residuals, so "paid on the thesis span" is a statement about 6 functions;
the cosine residuals are tiny in absolute terms only because their directions barely touch the near band (O(1) negative
relative to their near mass); split A is unpayable on the cosine span for every configuration; (a) enters through the shift
L(f, s + ½), whose kernel 2Re ψ(1 + iτ) + log(167/4π²) is positive on all of [0, ∞) (k_f(0) = +0.288 vs k₁₀₈(0) = −2.92) — a
large part of its contribution is that shifted archimedean term, not arithmetic of the Brandt levels; (c)'s rows are the
L-function coefficients, which equal the Brandt CM rows only for n < p/|D| (checked: 2h·a_χ(n) exact to the first integer
≥ p/|D| at 5003, 5039, 20021, 50021), and at p = 5003 three of the four census D are split, so they have no CM row there at
all; the census discriminants give products of Dirichlet L-functions (genus characters), not weight-1 cusp forms, and their
trivial characters carry four more copies of the same rank-one pole (counted in Ptot).
