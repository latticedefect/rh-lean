# The joint Weil window form over the Brandt row family, D = −108 (2026-10-24)

Question (Tom, 2026-10-24): the η rows' Weil form has no pole term; the trivial row has one. Does the trivial row's pole
pay the η rows' near-band deficit in the joint form W_0 + W_η + W_η̄ over the row family?

Scripts and rerun commands: `README.md`. Every number below names its script; full tables are in `tables.md`
(`joint_tables.py` from `joint_weil.json`).

**Caveats, binding on every table.** Windows are short: L = log N = 3.83, 5.22, 6.14 (the thesis's ζ pencil goes to
L = 12). Every form here is fixed by the zeros of L(η), ζ, L(χ₋₃) below height ≈ 40 plus explicit local-factor zeros,
where GRH is verified numerically; nothing here is information about high zeros. Eigenvalues are generalized
(against the L² Gram), i.e. Rayleigh quotients W(g)/‖g‖² inside a finite span; negative-eigenvalue counts and the size
of near-band deficits grow with the span (6-dim "thesis" span vs 16-dim "cosine" span below). The answer also depends
on how the near band is cut (split A vs B, and τ₀ = 6.2898 vs the row kernel's own root 0.678); all four are reported.

## Conventions (`joint_weil.py` docstring)

Thesis normalization (archimedean_payment_cluster.md §1; script 162): window length L = log N, g even with support in
[−L/2, L/2], so A_g = g ⋆ g̃ has support |t| < L and **the comb sees exactly n < N**, where the Brandt rows are exact.
W_r(g_i ⋆ g̃_j) = Pole_r + Arch_r − Comb_r with Pole = 2M₀(g_i)M₀(g_j) (trivial row only), Arch = (1/π)∫₀^∞ ĝ_iĝ_j k_r,
Comb = 2Σ_{n<N} Λ_r(n) n^{−1/2} A_ij(log n). Taper β as in 162 (δ = min(L/4, ¼), exp-smooth step); unit L² norms.
Bases: "thesis" = {R = cosh(w/2)β, Q = cos(τ_c w)β with τ_c = 0.9π/L, S = w sinh(w/2)β, Gaussians of width L/4, L/8,
L/16 times β} (M = 6, cond(L² Gram) ≈ 1e7); "cosine" = {cos(2πkw/L)β, k = 0..15} (M = 16, cond 11–47).

Band splits at τ_s: **B (the collapsed form W = 2M₀² + (1/π)∫ĝĝ m, m = k − 2D, D(τ) = Σ_{n<N} Λ(n)n^{−1/2}cos(τ log n))**:
NearB = Pole + (1/π)∫₀^{τ_s} ĝĝ m, FarB = (1/π)∫_{τ_s}^∞ ĝĝ m. **A (the thesis payment split, `hpay`)**: NearA = Pole +
(1/π)∫₀^{τ_s} ĝĝ k − Comb, FarA = Kfar = (1/π)∫_{τ_s}^∞ ĝĝ k.

**Lean note (not edited).** `WeilWindow.WindowPositive a a' k N` takes g supported in |u| < log N and evaluates
`weilOf … (conv g g)`; conv g g is supported in |u| < 2 log N, so its comb reaches n < N², beyond the Brandt window.
`brandt_primeTerm_window` applies to the function fed to the comb, so at level p the Brandt-exact window for g is
|u| < (log N)/2, the thesis's L/2. (`L_ne_zero_of_windows` is unaffected: it only needs some N per g.)

## Step 1. Von Mangoldt coefficients of the rows (`lambda_rows.sage p`, logs `lambda_<p>.log`, exact in ℚ·log q)

a_r(n) = G_r(n)/6 (G read from `rows_<p>.npz`, exact integers), Λ_r = (a_r·log) ⋆ a_r^{−1} computed for n ≤ 3N.

| p | N | Λ_η row = Λ of L(η) = ζ_{ℚ(∛2)}/ζ (direct, prime splitting in ℚ(∛2)) | Λ_η̄ row = Λ_η row | Λ_0 row = Λ_{ζ_K} + Λ_P + Λ_R | first n with Λ_row ≠ direct | first n with Λ_row off prime powers |
|---|---|---|---|---|---|---|
| 5003 | 46 | exact, all n ≤ 46 | exact | exact, all n ≤ 46 | 47 (all three rows) | 48 |
| 20021 | 185 | exact, all n ≤ 185 | exact | exact, all n ≤ 185 | 186 | 186 |
| 50021 | 463 | exact, all n ≤ 463 | exact | exact, all n ≤ 463 | 464 | 464 |

(P = 1 + 2·4^{−s}, R = 1 − 3^{−s} + 3·9^{−s}; Λ_P(4^j) = (−1)^{j−1}2^{j}·log 4, Λ_R from −R′/R = log 3·u(6u−1)/(1−u+3u²),
u = 3^{−s}.) Sample exact values (all levels): Λ_η(7) = Λ_η(13) = −log p, Λ_η(31) = Λ_η(43) = 2 log p, Λ_η(2^k) = Λ_η(3^k) = 0;
Λ_0(4) = 6 log 2, Λ_0(16) = −6 log 2, Λ_0(9) = 6 log 3, Λ_0(27) = 9 log 3.
**Cell trace.** c(n) = Σ_r G_r(n)/18 (= the CM-cell trace of M(n), normalized): Λ_c is not supported on prime powers
(first at n = 28: Λ_c(28) = 4 log 2 + 2 log 7; Λ_c(36) = 4 log 2 + 4 log 3) and Λ_c ≠ (Λ_0 + 2Λ_η)/3 from n = 4 on.
So the sum of the three rows' Weil forms is **not** 3× the cell-trace Brandt form: it is the Weil form of the product
Z_0·L(η)² = ζ_H·P·R with H = ℚ(ω, ∛2) the ring class field of conductor 6 (ζ_H = ζ_K L(η) L(η̄)); the cell-trace
form is the Weil form of the non-Euler sum (Z_0 + 2L(η))/3. Measured below: 3W_c − W_joint is indefinite.

## Step 2. The L-functions, the kernels, the explicit formula (`lfun_zeros.sage 40`, `joint_weil.py`)

* L(η) = L(f, s), f ∈ S_1(Γ₀(108), χ₋₃): Sage `CuspForms(χ₋₃, 1)` has dimension 1, f = q − q⁷ − q¹³ − q¹⁹ + q²⁵ + …,
  equal to a_η for n < 400; the eta product η(6z)η(18z) = a_η for n ≤ 6000; a_η (multiplicative) = ζ_{ℚ(∛2)}/ζ for n ≤ 6000.
  (LMFDB 108.1.d.a, from memory, not fetched.)
* Dokchitser functional-equation residual, L(η), Γ-factor Γ_ℂ(s) (gammaV [0,1]), ε = +1: conductor 108: **1.6e−17**;
  36: 0.22; 27: 0.25; 216: 0.23. Trivial row Z_0 = ζ_K·P·R, same Γ-factor, simple pole at s = 1: conductor 108: **3.6e−17**;
  3: 3.6e−5; 36: 1.2e−3. So **both rows have conductor 108 and Γ_ℂ(s)**: P carries conductor 4, R conductor 9
  (P(1−s) = 2^{2s−1}P(s), R(1−s) = 3^{2s−1}R(s)), ζ_K conductor 3.
* Kernel, from Λ(s) = 108^{s/2}Γ_ℂ(s)L(s) = Λ(1−s) and the explicit formula Σ_γ ĥ(γ) = [pole] + (1/2π)∫ĥ(r)K(r)dr
  − Σ_n Λ(n)n^{−1/2}(h(log n) + h(−log n)): in the thesis's normalization (1/π)∫₀^∞ ĝ²k,
  **k_108(τ) = 2 Re ψ(½ + iτ) + log(108/4π²)** for both rows (= ζ's k + L(χ₋₃)'s kernel + log 36; duplication formula).
  k_108(0) = −2.920643, unique root **τ₀_108 = 0.678039807103**, k_108(τ₀ = 6.2898) = +4.682131.
  Computed in real space: (1/2π)∫ĥ(r)Re ψ(a + ir)dr = h(0)ψ(a) + ∫₀^∞ (h(0) − h(t)) e^{−at}/(1 − e^{−t}) dt.
* Zeros (Dokchitser at 192 bits, Hardy Z sign changes + 45 bisections; Im Λ/|Λ| on the line ≤ 2.3e−56): L(η) has
  **41 zeros in (0, 40]**, γ₁…γ₆ = 2.8216141092, 4.5401211545, 6.1434937428, 7.2065523007, 8.6453822615, 9.7643632908
  (prolate_gate127/zeros_108.json to its 2 decimals); Λ_η(½) = 2.46279, L(η, ½) = 0.540202 (no central zero).
  L(χ₋₃): 13 zeros (γ₁ = 8.0397371557); ζ: 6; P: γ = (2k+1)π/log 4 (9 below 40); R: γ = (2πk ± arctan√11)/log 3 (14).
* **Explicit-formula cross-check** (`joint_weil.py`, Gaussian h(t) = e^{−t²/2σ²}, comb with direct Λ to n = 1389):

| σ | L(η): Σ_γ ĥ(γ) | L(η): arch − comb | diff | Z_0: Σ_γ ĥ(γ) (ζ, L(χ₋₃), P, R zeros) | Z_0: pole + arch − comb | diff | Z_0 with conductor 3 only |
|---|---|---|---|---|---|---|---|
| 0.25 | 2.513792439654 | 2.513792439654 | 0.0 | 3.776935566760 | 3.776935566760 | 4e−16 | off by log 36 = 3.584 |
| 0.5 | 1.143604819778 | 1.143604819778 | 2e−15 | 3.638177968472 | 3.638177968472 | 2e−15 | off by 3.584 |
| 1.0 | 0.093772959901 | 0.093772959908 | −7e−12 | 2.933232011022 | 2.933232011071 | −5e−11 | off by 3.584 |

  (the 1e−11 residuals at σ = 1 are the comb truncation at n = 1389.) On the window basis, W_η equals the zero sum
  Σ_{|γ|≤40} ĝ_iĝ_j to 4.0e−4, 3.8e−4, 4.4e−4 relative (tail: max|ĝ(40)| = 5e−3…8e−3), min eigenvalue 3.92e−4 vs 3.94e−4,
  1.281e−6 vs 1.288e−6, 2.107e−7 vs 2.121e−7. **The η window form is Σ_γ ĝ(γ)², zeros on the line: PSD.**
* **ζ gate** (`joint_weil.py gate`): our ζ form (same code, kernel Re ψ(¼ + iτ/2) − log π) on 162's 3-span reproduces
  162's W Gram to max|ΔW|/max|W| = 8.6e−7, 5.7e−6, 3.2e−6, 8.7e−6, 3.7e−6 at L = 0.7, 2, 3, 4.6, 7; min eigenvalue
  1.329450e−6 vs 1.328535e−6 (L = 2), 3.500e−9 vs 3.489e−9 (L = 7) (162 integrates ĝ² k by trapezoid to τ = 3000; ours is
  the exact real-space ψ representation). Quadrature convergence (N = 463, NW 4001→8001, Gauss–Legendre 600→1200):
  max|ΔW| = 3.1e−13, max|ΔKnear| = 4.3e−13.

## Step 3–4. The forms, per row and joint (`joint_weil.py`; tables `tables.md`)

Full forms and the pole (min generalized eigenvalue; "pole" = sup over the span of 2M₀(g)²/‖g‖² = 2M₀ᵀN⁻¹M₀;
over all window g it is 4 sinh(L/2) = 13.3, 27.1, 42.9):

| p | N | basis | W_η min | W_0 min | W_joint = W_0 + 2W_η min | W_c (cell trace) min | 3W_c − W_joint (#+, #−) | pole |
|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | thesis | +3.94e−4 | +0.846 | +2.194 | +1.549 | (3, 3) | 9.72 |
| 20021 | 185 | thesis | +1.29e−6 | +4.40e−3 | +0.515 | +3.65e−3 | (3, 3) | 17.38 |
| 50021 | 463 | thesis | +2.12e−7 | +1.86e−4 | +0.105 | +2.98e−4 | (3, 3) | 25.52 |
| 5003 | 46 | cosine | +3.01e−4 | +0.528 | +2.161 | +1.357 | (7, 6) | 9.87 |
| 20021 | 185 | cosine | +5.8e−10 | +1.42e−5 | +0.504 | +1.62e−4 | (9, 7) | 17.56 |
| 50021 | 463 | cosine | −3e−14 (= 0) | +4.6e−10 | +8.33e−3 | +7.5e−10 | (8, 8) | 25.71 |

W_η̄ − W_η = 0 exactly (the rows are equal). Every full form is PSD on every span at every level (the cosine-span W_η
minimum at N = 463 is zero to machine precision, cond 11). The individual pieces are indefinite: Arch_108 has one
negative direction (−0.74, −1.27, −1.52, thesis), Comb_η has signature (3, 3).

**The near band at τ₀ = 6.2898, split B (the collapsed form). min eigenvalue [# negative]:**

| p | N | basis | NearB_η | 2NearB_η | Pole_0 + 2NearB_η | pole on η's lowest direction 2(M₀·v)² | NearB_0 (own pole in) | Joint NearB = NearB_0 + 2NearB_η | Joint NearB w/o pole | pole multiple needed for joint (actual = 1) | pole-blind joint min (M₀^⊥) |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | thesis | −1.02e−2 [1] | −2.05e−2 | −2.04e−2 [1] | 0.033 | −0.431 [1] | **+5.2e−3 [0]** | −7.83 [1] | 0.946 | +8.1e−3 |
| 20021 | 185 | thesis | −0.193 [2] | −0.387 | −0.351 [1] | 1.55 | −0.639 [2] | **−0.183 [1]** | −16.77 [1] | 1.026 | +0.309 |
| 50021 | 463 | thesis | −0.180 [1] | −0.359 | −0.340 [1] | 1.12 | −0.248 [1] | **−0.450 [1]** | −24.15 [2] | ∞ | −0.385 |
| 5003 | 46 | cosine | −1.56e−2 [2] | −3.13e−2 | −3.06e−2 [1] | 0.154 | −0.440 [2] | **−4.3e−8 [1]** | −8.04 [1] | 1.038 | −1.2e−8 |
| 20021 | 185 | cosine | −0.201 [3] | −0.402 | −0.365 [2] | 1.52 | −0.746 [4] | **−0.203 [2]** | −16.91 [3] | ∞ | −2.2e−2 |
| 50021 | 463 | cosine | −0.180 [4] | −0.360 | −0.344 [3] | 1.06 | −0.785 [4] | **−0.688 [2]** | −24.38 [3] | ∞ | −0.661 |

("pole multiple needed" = least c with (Joint NearB − Pole_0) + c·Pole_0 PSD; ∞ = the joint near block is negative on
the M₀-orthogonal complement, which no multiple of a rank-one pole can reach. NearB_0 alone needs ∞ at every level and
basis: the trivial row does not pay its own split-B near band either.)

**Split A at τ₀ (the thesis's hpay: near = pole + near kernel − whole comb):** NearA_η = −0.646 [2], −0.846 [1], −0.375 [1]
(thesis), −1.66 [7], −3.59 [6], −3.73 [6] (cosine); Joint NearA = −1.333 [1], −0.626 [1], −0.429 [1] (thesis),
−4.20 [6], −6.55 [6], −7.93 [6] (cosine); pole multiple needed: ∞ at every level and basis (pole-blind min −1.31,
−0.19, −0.28 thesis; −4.20, −6.50, −7.92 cosine).

**At the row kernel's own root τ₀_108 = 0.678** (near band = where k_108 < 0): NearB_η = −0.563 [1], −0.038 [2], −0.231 [1]
(thesis); Pole_0 + 2NearB_η = −3.8e−5 [1], −0.066 [1], −2.3e−4 [1]; Joint NearB = −3.67 [1], −4.56 [2], −3.47 [2];
Joint NearA = −5.99 [3], −9.76 [3], −8.23 [3]; pole multiple needed ∞ for every joint near block, every level, both bases
(cosine span: the split-B blocks agree to 2 %, the split-A deficits are up to 40 % larger; `tables.md`).

**Far band only.** Kernel far band at τ₀ (Kfar = FarA, ≥ 0 since k_108 > 0 there): min 3.5e−6, 3.7e−9, 9.8e−12 (thesis),
1.0e−8, 3.1e−12, ≈ 0 (cosine): on the lowest window directions the far band supplies nothing, and less as N grows.
FarB_η (collapsed, comb included) min 3.9e−6, 4.3e−9, 4.9e−12 (thesis), −3.3e−2 [1] at N = 463 (cosine); Joint FarB ≥ 0 to
noise. At τ₀_108: Kfar min 0.357, 0.156, 0.090 (thesis), 0.349, 0.153, 0.089 (cosine), falling about as N^{−0.6};
Joint FarB min 5.52, 2.12, 0.82 (thesis).

**Basis-free multiplier profile on [0, τ₀]** (m = k_108 − 2D_r, 20001 points): min m_η = −3.86 (τ = 1.63), −5.08 (5.28),
−4.66 (5.32), |{m_η < 0}| = 1.52, 2.34, 2.41; m_joint = m_0 + 2m_η: min −37.2, −56.9, −88.0, all at τ = 0 (the
region the pole pays: 2M₀² ≈ ĝ(±i/2)²), |{m_joint < 0}| = 2.10, 2.03, 2.08, i.e. L·|{m_joint<0}|/2π = 1.28, 1.68, 2.03
even window cells in the joint negative set. A rank-one pole can cover at most one of them.

## Step 5. Reading (numbers only)

The trivial row's pole does not pay the η rows' near-band deficit. On η's most negative near direction (split B, τ₀) the
pole's Rayleigh quotient is 0.03, 1.5, 1.1 against its maximum 9.7, 17.4, 25.5, and adding the pole moves
λ_min(2NearB_η) only from −0.0205 to −0.0204, −0.387 to −0.351, −0.359 to −0.340 (thesis span; cosine span −0.031 → −0.031,
−0.402 → −0.365, −0.360 → −0.344): the pole is almost orthogonal to the η deficit, and the deficit (−0.010 → −0.19 → −0.18)
does not shrink as the pole grows (1.43√N, 1.28√N, 1.19√N). In the joint form W_0 + W_η + W_η̄ (= the Weil form of ζ_H·P·R, one simple
pole, not 3× the cell-trace form), the near block at the thesis's τ₀ in the collapsed split is paid only at N = 46
(thesis span +5.2e−3 with 5 % pole surplus; cosine span −4.3e−8, short by 3.8 %), is short by 2.6 % of the pole at N = 185
on the thesis span (−0.18) and unpayable on the cosine span (−0.20, two negative directions), and is unpayable by any
multiple of the pole at N = 463 on both spans (−0.45, −0.69; negative on M₀^⊥). Where it is paid (N = 46) the
roles are the reverse of the question: the pole pays the joint block's M₀ direction (the trivial row's own comb near
τ = 0; without the pole the block is −7.8), and the η rows' near blocks cover the trivial row's M₀^⊥ deficit (NearB_0
alone is unpayable by any pole multiple at every N).
In the thesis's hpay split, and with the near band at the row kernel's own root, no joint near block is payable at any N
(1–9 negative directions). Trend: the joint near deficit grows with N (+5e−3 → −0.18 → −0.45 thesis; 0 → −0.20 → −0.69
cosine) as the number of negative cells L·|{m_joint<0}|/2π passes 1 → 2, while the full joint form stays positive
(2.19, 0.52, 0.11; min W_η 3.9e−4, 1.3e−6, 2.1e−7) only through the far band, whose kernel part on the lowest directions
is 3.5e−6, 3.7e−9, 9.8e−12. This is the thesis's ζ situation ("NO band split with separately-nonneg pieces can close ∀g")
at degree 6: one pole, a multi-cell negative near band. Caveats: L ≤ 6.14; zeros below height 40 decide every number;
6- and 16-dimensional spans (more functions give more negative near directions); the answer at N = 46 depends on the
basis and on the split.
