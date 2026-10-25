# gram_dual: the Gram candidate with the dual orbit at frequency log(m/N₀) (2026-10-24)

Hypothesis tested (brief): in `../pontryagin_index` F the Gram candidate v_g = Σ_{n<N} A_g(log n) n^{−1/2} B(n)P failed to
reproduce Q_η, and in `../level_explicit` E the dual orbit at frequency log n vanished on windows. Corrected candidate:
v_g = Σ_{2≤n<N} A_g(log n) n^{−1/2} B(n)P + σ Σ_{N₀≤m≤N₀e^R} A_g(log(m/N₀)) (m/N₀)^{−1/2} B(m) W P, R = (log N)/2.

Every number below is in `gram_dual.json` / `gram_dual.log` and in `tables.md` (all variants, all targets).
Cached data only: no Brandt module was built and no zeros were computed.

## Data available, and what it limits

* `../brandt_rows/rows_<p>.npz`: G[r,s](k) = ⟨P_r~, B(k)P_s~⟩ = P_r* M(k) P_s for k ≤ NMAX = **7560 (p = 5003), 34275 (p = 20021)**;
  S(n) = G[1,1](n) and D(n) = `D_f<f>_r1`(n) (f = 0, 2), same range (these are also what `../forward_zeros` reads via
  `fz_common.load`). `../brandt_rows/data_<p>.json`: M(k) on the 3×3 CM block for k ≤ NMAX, full θ-columns M(k)_{a,b} at the
  CM cells only for k ≤ 60.
* `../pontryagin_index/pencil_level_<p>.npz` holds the **orbit Gram matrices** E, Pen₂, Pen₃ over n, m = 1..N−1 for photon,
  P₀~, P_η~, and σ′(n) — **not** T₂, T₃, the weights u, the CM cells or the vectors B(n)P (contrary to the brief; those were
  in memory in `pencil_level.sage` and not saved). So every entry beyond n, m < N has to come from G via the Hecke algebra:
  * ⟨B(m)P_a~, B(n)P_b~⟩ = Σ_{d|(m,n)} d·G[a,b](mn/d²);  Pen_q(x, y) = ⟨x, (4q − B(q)²)y⟩ = 3q⟨x, y⟩ − ⟨x, B(q²)y⟩.
  * Checked against the cached orbit Grams: max |E_Hecke − E_cached| = 7e−15 / 1.4e−14 (P_η), 0 (P₀); Pen₂, Pen₃ on every
    entry with q²mn ≤ NMAX: ≤ 8.5e−14 (P_η), 0 (P₀) (p = 5003 / 20021; `checks_<p>` in `tables.md`).
* Consequences for the brief's ranges (dual m ≤ N₀e^R = 318 at 5003, 2529 at 20021):
  * **bil (polarized) form**: needs G(k) at k ≤ q²m: available over the whole brief range at both levels, all three metrics.
  * **lit (Gram of v_g)**: the cross block needs G at (N−1)·m, the dual block at m·m′. At 5003 the Eichler Gram is computable
    only for **m ≤ 86** (frequency log(86/47) = 0.60 of L/2 = 1.91); at 20021 **not at all** (186² = 34596 > 34275).
    **Pen_q Grams with any dual part are not computable at either level** (they need G at q²·(N−1)·N₀ = 8460 / 136 896 for q = 2).
    The photon is the exception: B(m)1 = σ′(m)1, so its Gram is computable at every m.
* A_g's support: the lit weights use A_ii (autocorrelation of g_i, as F), whose support is |t| < L = log N, not L/2. The brief's
  cut m ≤ N₀e^{L/2} therefore truncates the dual sum at t = L/2. Reported as "brief"; the whole support m < N₀N is
  reported as "full" (cut by the cache where noted: bil Pen₂ m ≤ 1890 / 8568, Pen₃ m ≤ 840 / 3808, E at 20021 m ≤ 34275 of 34409).

## Conventions

* Window side: `../pontryagin_index/pontryagin_windows.py` and `../joint_weil/joint_weil.py` imported (NW = 4001, GL 600), as
  `pencil_compare.py`: spans "thesis" (M = 6) and "cosine" (M = 16), L = log N, N = 46, 185. Targets: Q_η = Arch₁₀₈ − Comb_η,
  Q_Z₀ = Arch₁₀₈ − Comb_Z₀ (pole-free), pieces Arch₁₀₈, −Comb_η, −Comb_Z₀, −Pole = −2M₀M₀ᵀ.
* Brandt side: P_r~ = diag(u)P_r on the D = −108 CM cells, ⟨x, y⟩ = x* diag(u)⁻¹ y, Pen_q(x, y) = ⟨x, (4q − B(q)²)y⟩ (as F).
* **W = B(p).** M(p) on the CM block = 2·(permutation fixing x₀) at 5003, 2·(permutation fixing x₂) at 20021; |G[1,2](p)| = ⟨P,P⟩ = 6,
  so by Cauchy–Schwarz equality **W P_η~ = phase·P_η̄~ exactly**, phase = G[2,1](p)/6 = **1 (p = 5003), ω = e^{2πi/3} (p = 20021)**.
  W P₀~ = P₀~, W·1 = 1. And ⟨P_η~, B(m)W P_η~⟩ = phase·G[1,2](m) = **D(m)** of level_explicit (max dev 0, 1.4e−14);
  G[1,2](m) = 0 for m ≤ N, first nonzero at N₀ = 47, 186.
* Candidates (one vector per basis function, weights w_i(n) = A_ii(log n) n^{−1/2}, n = 2..N−1 as in F; dual weights
  A_ii(f(m)) e^{−f(m)/2}, f(m) = log(m/N₀)):
  * **lit**: G_ij = Re⟨v_i, v_j⟩ (Eichler) or Re Pen_q(v_i, v_j) = G_DD + σ(G_DY + G_YD) + σ²G_YY.
  * **bil**: X_ij = Σ_n A_ij(log n) n^{−1/2} c(n) + σ Σ_m A_ij(f(m)) e^{−f(m)/2} c′(m), c(n) = X(P, B(n)P), c′(m) = Re X(P, B(m)WP)
    (for P_η, Eichler: c = S(n), c′ = D(m)).
  * Variants: Y = B(m)P_η̄ instead of B(m)WP_η (identical at 5003, phase ω at 20021); f = log(m/N); dual weight (m/N₀)^{−3/2}
    (see E); controls f = log m (wrong frequency) and random unit phases on each dual term (seed 20261024).
* Comparison as `pencil_compare.compare`: L²-orthonormal coordinates, best scalar c, d = ‖Q~ − cX~‖_F/‖Q~‖_F. σ = +1, −1;
  "best σ*" = minimum of d over real σ; "free" = least squares on the separate pieces (bil: a·X_dir + b·X_dual, which equals the
  best-σ fit; lit: a·G_DD + b·(G_DY + G_YD) + c·G_YY). Inertia (n₊, n₀, n₋): generalized eigenvalues against the L² Gram,
  tol 1e−9·max|λ|. "Mirror cos": |⟨f_low, m⟩|/(‖f_low‖‖m_proj‖) for the lowest generalized eigenvector, m = cosh(w/2) on the window.

## A + B. P_η: inertias and distances to Q_η (κ = 0), Arch₁₀₈, −Comb_η

Main candidate (Y = WP_η, f = log(m/N₀), brief range) per metric; the last three columns are the wrong-frequency control
(= F), the random-phase control, and the full-support range.

| span, p | candidate | inertia σ=+1 / −1 | d Q_eta σ=+1 / −1 | d Q_eta best σ* (σ*) | d Q_eta free | d Arch108 best | d -Comb_eta best | control log m: d Q_eta | control random phases: d Q_eta best | full range: d Q_eta best |
|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | bil E (m 47–318) | (3,0,3) / (3,0,3) | 1.000 / 1.000 | 0.993 (0.0042) | 0.993 | 0.985 | 0.223 | 0.995 | 0.993 | 0.994 (m ≤ 2161) |
| thesis 5003 | bil Pen2 (m 47–318) | (3,0,3) / (3,0,3) | 1.000 / 1.000 | 0.995 (0.0084) | 0.995 | 0.987 | 0.559 | 0.998 | 0.922 | 0.994 (m ≤ 1890) |
| thesis 5003 | bil Pen3 (m 47–318) | (3,0,3) / (3,0,3) | 1.000 / 1.000 | 0.992 (0.0051) | 0.992 | 0.991 | 0.523 | 0.994 | 0.828 | 0.989 (m ≤ 840) |
| thesis 5003 | lit E (m 47–86) | (6,0,0) / (6,0,0) | 0.822 / 0.822 | 0.821 (0.021) | 0.814 | 0.828 | 0.999 | 0.821 | 0.821 | 0.821 (m ≤ 86) |
| thesis 5003 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 8460 > NMAX = 7560) | | | | | | | | 0.821 | – | – |
| thesis 5003 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 19035 > NMAX = 7560) | | | | | | | | 0.821 | – | – |
| thesis 20021 | bil E (m 186–2529) | (3,0,3) / (3,0,3) | 0.996 / 0.997 | 0.879 (0.0012) | 0.879 | 0.977 | 0.282 | 0.902 | 0.832 | 0.901 (m ≤ 34275) |
| thesis 20021 | bil Pen2 (m 186–2529) | (3,0,3) / (3,0,3) | 0.994 / 0.995 | 0.880 (0.0021) | 0.880 | 0.978 | 0.467 | 0.935 | 0.818 | 0.912 (m ≤ 8568) |
| thesis 20021 | bil Pen3 (m 186–2529) | (3,0,3) / (3,0,3) | 0.996 / 0.996 | 0.897 (0.0018) | 0.897 | 0.976 | 0.538 | 0.923 | 0.593 | 0.900 (m ≤ 3808) |
| thesis 20021 | lit E | not computable from cache (dual block needs G(m m') with m, m' >= 186: 34596 > NMAX = 34275) | | | | | | | | 0.774 | – | – |
| thesis 20021 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 136896 > NMAX = 34275) | | | | | | | | 0.774 | – | – |
| thesis 20021 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 308016 > NMAX = 34275) | | | | | | | | 0.774 | – | – |
| cosine 5003 | bil E (m 47–318) | (8,0,8) / (9,0,7) | 0.999 / 0.999 | 0.986 (0.0053) | 0.986 | 0.998 | 0.224 | 0.988 | 0.969 | 0.986 (m ≤ 2161) |
| cosine 5003 | bil Pen2 (m 47–318) | (8,0,8) / (9,0,7) | 0.999 / 1.000 | 0.994 (0.01) | 0.994 | 0.997 | 0.629 | 0.996 | 0.980 | 0.994 (m ≤ 1890) |
| cosine 5003 | bil Pen3 (m 47–318) | (9,0,7) / (8,0,8) | 1.000 / 1.000 | 0.991 (0.0054) | 0.991 | 0.999 | 0.568 | 0.992 | 0.991 | 0.990 (m ≤ 840) |
| cosine 5003 | lit E (m 47–86) | (16,0,0) / (16,0,0) | 0.870 / 0.870 | 0.815 (0.17) | 0.813 | 0.820 | 0.997 | 0.936 | 0.818 | 0.815 (m ≤ 86) |
| cosine 5003 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 8460 > NMAX = 7560) | | | | | | | | 0.940 | – | – |
| cosine 5003 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 19035 > NMAX = 7560) | | | | | | | | 0.939 | – | – |
| cosine 20021 | bil E (m 186–2529) | (10,0,6) / (6,0,10) | 1.000 / 1.000 | 0.958 (0.0011) | 0.958 | 0.995 | 0.295 | 0.960 | 0.956 | 0.960 (m ≤ 34275) |
| cosine 20021 | bil Pen2 (m 186–2529) | (9,0,7) / (7,0,9) | 0.999 / 0.999 | 0.964 (0.002) | 0.964 | 0.996 | 0.564 | 0.970 | 0.969 | 0.968 (m ≤ 8568) |
| cosine 20021 | bil Pen3 (m 186–2529) | (9,0,7) / (7,0,9) | 1.000 / 1.000 | 0.970 (0.0014) | 0.970 | 0.995 | 0.499 | 0.972 | 0.970 | 0.970 (m ≤ 3808) |
| cosine 20021 | lit E | not computable from cache (dual block needs G(m m') with m, m' >= 186: 34596 > NMAX = 34275) | | | | | | | | 0.893 | – | – |
| cosine 20021 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 136896 > NMAX = 34275) | | | | | | | | 0.895 | – | – |
| cosine 20021 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 308016 > NMAX = 34275) | | | | | | | | 0.895 | – | – |

Size of the dual piece (Frobenius ratio ‖dual‖/‖direct‖ in L²-orthonormal coordinates; bil: X_dual/X_dir, lit: G_YY/G_DD):
P_η bil 95–129 (5003 thesis), 61–76 (5003 cosine), 270–347 (20021 thesis), 201–225 (20021 cosine); P_η lit E 48 / 51 (5003).
So at σ = ±1 the candidate is the dual piece, and d ≈ 1. (P₀ bil 14–487, photon bil 469–2990, photon lit 2e6–6e8.)

Variants (d vs Q_η, σ = +1 / −1, best σ*), bil, all spans and metrics in `tables.md`:
* Y = B(m)P_η̄ instead of B(m)WP_η: identical at 5003 (phase 1); at 20021 (phase ω) σ = ±1: 0.994–1.000, best 0.879 / 0.880 / 0.897
  (thesis E / Pen₂ / Pen₃), 0.958 / 0.964 / 0.970 (cosine), equal to the WP_η values to three digits.
* f = log(m/N) instead of log(m/N₀): σ = ±1: 0.994–1.000; best within 0.002 of the log(m/N₀) values (e.g. thesis 20021 E 0.878 vs 0.879).
  lit E at 5003 (m = 46..86): 0.822 / 0.822, best 0.821 (thesis); 0.864 / 0.865, best 0.812 (cosine). At 20021 lit E with
  f = log(m/N) is computable only for the single term m = 185 (= N, A(0)): 0.776 / 0.973 (thesis / cosine), best 0.774 / 0.867.
* dual weight (m/N₀)^{−3/2}: σ = ±1: 0.994–1.000 (bil), 0.822 / 0.885 (lit E 5003 thesis / cosine); best 0.991–0.997 (5003), 0.901–0.926
  (thesis 20021), 0.960–0.972 (cosine 20021).

Inertias (A): the lit Grams with a dual part are positive (Eichler Gram of vectors: (6,0,0), (16,0,0) at 5003), as F's P_η
Grams; Pen-lit with a dual part: not computable. The bil forms are indefinite: (3,0,3), (4,0,2), (2,0,4) on the thesis span,
(6..11, 0, 10..5) on the cosine span, at every σ tested; Q_η is (6,0,0) / (16,0,0).

**Verdict A + B.** No reproduction of Q_η. With σ = ±1 the distance is 0.994–1.000 (bil, both levels, both spans, three metrics)
and 0.822 / 0.870 (lit Eichler, 5003, m ≤ 86). The best real σ* is 1e−3 … 2e−2 (bil), which scales the dual piece to
σ*·‖X_dual‖/‖X_dir‖ = 0.25–0.86 of the direct piece, and gives d = 0.986–0.995 (5003), 0.879–0.970 (20021): 0.002–0.055 below the
wrong-frequency control (= F) at the same span and metric. The free two-scalar fits give the same d. The best-fit matrix c·X keeps
the bil inertia ((2–3, 0, 3–4) thesis, (7–9, 0, 7–9) cosine; Q_η is positive definite). Against the pieces: best d vs Arch₁₀₈
0.976–0.999; vs −Comb_η 0.22–0.63, within 0.01–0.04 of the control's (the direct S-comb alone, F). The random-phase control reaches
d = 0.593–0.993 (best σ), as close as or closer than the true dual coefficients in 11 of the 12 bil cases (the exception: cosine
20021 Pen₂, 0.964 vs 0.969). Lit Eichler, 5003: best 0.821 (thesis, = control), 0.815 (cosine, control 0.936, random phases 0.818).

## C. P₀~ and the photon, target Q_Z₀ (κ = 1)

**P₀~**

| span, p | candidate | inertia σ=+1 / −1 | d Q_Z0 σ=+1 / −1 | d Q_Z0 best σ* (σ*) | d Q_Z0 free | d -Comb_Z0 best | d -Pole best | control log m: d Q_Z0 | control random phases: d Q_Z0 best | full range: d Q_Z0 best |
|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | bil E (m 47–318) | (3,0,3) / (3,0,3) | 0.874 / 0.878 | 0.743 (0.0015) | 0.743 | 0.326 | 0.469 | 0.745 | 0.742 | 0.707 (m ≤ 2161) |
| thesis 5003 | bil Pen2 (m 47–318) | (3,0,3) / (3,0,3) | 0.915 / 0.889 | 0.682 (-0.013) | 0.682 | 0.160 | 0.685 | 0.699 | 0.679 | 0.699 (m ≤ 1890) |
| thesis 5003 | bil Pen3 (m 47–318) | (3,0,3) / (3,0,3) | 0.819 / 0.813 | 0.750 (-0.0086) | 0.750 | 0.543 | 0.705 | 0.767 | 0.687 | 0.755 (m ≤ 840) |
| thesis 5003 | lit E (m 47–86) | (5,1,0) / (5,1,0) | 0.952 / 0.952 | 0.951 (0.0086) | 0.944 | 0.994 | 1.000 | 0.951 | 0.951 | 0.951 (m ≤ 86) |
| thesis 5003 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 8460 > NMAX = 7560) | | | | | | | | 0.951 | – | – |
| thesis 5003 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 19035 > NMAX = 7560) | | | | | | | | 0.951 | – | – |
| thesis 20021 | bil E (m 186–2529) | (3,0,3) / (3,0,3) | 0.711 / 0.713 | 0.444 (0.00079) | 0.444 | 0.212 | 0.294 | 0.493 | 0.493 | 0.434 (m ≤ 34275) |
| thesis 20021 | bil Pen2 (m 186–2529) | (3,0,3) / (3,0,3) | 0.811 / 0.807 | 0.421 (-0.0006) | 0.421 | 0.151 | 0.439 | 0.430 | 0.419 | 0.430 (m ≤ 8568) |
| thesis 20021 | bil Pen3 (m 186–2529) | (3,0,3) / (3,0,3) | 0.738 / 0.736 | 0.480 (-0.001) | 0.480 | 0.370 | 0.428 | 0.537 | 0.524 | 0.535 (m ≤ 3808) |
| thesis 20021 | lit E | not computable from cache (dual block needs G(m m') with m, m' >= 186: 34596 > NMAX = 34275) | | | | | | | | 0.984 | – | – |
| thesis 20021 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 136896 > NMAX = 34275) | | | | | | | | 0.984 | – | – |
| thesis 20021 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 308016 > NMAX = 34275) | | | | | | | | 0.984 | – | – |
| cosine 5003 | bil E (m 47–318) | (9,0,7) / (7,0,9) | 0.969 / 0.973 | 0.862 (0.0014) | 0.862 | 0.496 | 0.599 | 0.863 | 0.859 | 0.859 (m ≤ 2161) |
| cosine 5003 | bil Pen2 (m 47–318) | (9,0,7) / (6,0,10) | 0.976 / 0.955 | 0.802 (-0.024) | 0.802 | 0.205 | 0.849 | 0.822 | 0.779 | 0.822 (m ≤ 1890) |
| cosine 5003 | bil Pen3 (m 47–318) | (8,0,8) / (8,0,8) | 0.983 / 0.977 | 0.876 (-0.0055) | 0.876 | 0.624 | 0.800 | 0.879 | 0.868 | 0.879 (m ≤ 840) |
| cosine 5003 | lit E (m 47–86) | (16,0,0) / (16,0,0) | 1.000 / 1.000 | 0.964 (-0.026) | 0.883 | 0.963 | 0.851 | 0.982 | 0.908 | 0.964 (m ≤ 86) |
| cosine 5003 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 8460 > NMAX = 7560) | | | | | | | | 0.977 | – | – |
| cosine 5003 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 19035 > NMAX = 7560) | | | | | | | | 0.974 | – | – |
| cosine 20021 | bil E (m 186–2529) | (8,0,8) / (8,0,8) | 0.895 / 0.896 | 0.758 (0.00082) | 0.758 | 0.493 | 0.534 | 0.775 | 0.734 | 0.767 (m ≤ 34275) |
| cosine 20021 | bil Pen2 (m 186–2529) | (8,0,8) / (8,0,8) | 0.924 / 0.921 | 0.678 (-0.00043) | 0.678 | 0.321 | 0.665 | 0.680 | 0.678 | 0.678 (m ≤ 8568) |
| cosine 20021 | bil Pen3 (m 186–2529) | (8,0,8) / (8,0,8) | 0.887 / 0.886 | 0.762 (-0.0021) | 0.762 | 0.557 | 0.697 | 0.814 | 0.735 | 0.808 (m ≤ 3808) |
| cosine 20021 | lit E | not computable from cache (dual block needs G(m m') with m, m' >= 186: 34596 > NMAX = 34275) | | | | | | | | 0.998 | – | – |
| cosine 20021 | lit Pen2 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 136896 > NMAX = 34275) | | | | | | | | 0.993 | – | – |
| cosine 20021 | lit Pen3 | not computable from cache (Pen_q lit with a dual part needs G(k) at k = q^2 (N-1) N0 = 308016 > NMAX = 34275) | | | | | | | | 0.986 | – | – |

**photon**

| span, p | candidate | inertia σ=+1 / −1 | d Q_Z0 σ=+1 / −1 | d Q_Z0 best σ* (σ*) | d Q_Z0 free | d -Comb_Z0 best | d -Pole best | control log m: d Q_Z0 | control random phases: d Q_Z0 best | full range: d Q_Z0 best |
|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | bil E (m 47–318) | (3,0,3) / (3,0,3) | 0.855 / 0.856 | 0.835 (0.0047) | 0.835 | 0.656 | 0.370 | 0.937 | 0.881 | 0.907 (m ≤ 2161) |
| thesis 5003 | bil Pen2 (m 47–318) | (3,0,3) / (3,0,3) | 0.855 / 0.856 | 0.835 (0.0047) | 0.835 | 0.656 | 0.370 | 0.937 | 0.935 | 0.907 (m ≤ 2161) |
| thesis 5003 | bil Pen3 (m 47–318) | (3,0,3) / (3,0,3) | 0.855 / 0.856 | 0.835 (0.0047) | 0.835 | 0.656 | 0.370 | 0.937 | 0.863 | 0.907 (m ≤ 2161) |
| thesis 5003 | lit E (m 47–318) | (1,5,0) / (1,5,0) | 0.951 / 0.951 | 0.946 (-0.0007) | 0.921 | 0.991 | 0.994 | 0.951 | 0.950 | 0.951 (m ≤ 2161) |
| thesis 5003 | lit Pen2 (m 47–318) | (0,5,1) / (0,5,1) | 0.951 / 0.951 | 0.946 (-0.0007) | 0.921 | 0.991 | 0.994 | 0.951 | 0.950 | 0.951 (m ≤ 2161) |
| thesis 5003 | lit Pen3 (m 47–318) | (0,5,1) / (0,5,1) | 0.951 / 0.951 | 0.946 (-0.0007) | 0.921 | 0.991 | 0.994 | 0.951 | 0.949 | 0.951 (m ≤ 2161) |
| thesis 20021 | bil E (m 186–2529) | (3,0,3) / (3,0,3) | 0.720 / 0.720 | 0.615 (0.00056) | 0.615 | 0.493 | 0.461 | 0.879 | 0.669 | 0.667 (m ≤ 34409) |
| thesis 20021 | bil Pen2 (m 186–2529) | (3,0,3) / (3,0,3) | 0.720 / 0.720 | 0.615 (0.00056) | 0.615 | 0.493 | 0.461 | 0.879 | 0.865 | 0.667 (m ≤ 34409) |
| thesis 20021 | bil Pen3 (m 186–2529) | (3,0,3) / (3,0,3) | 0.720 / 0.720 | 0.615 (0.00056) | 0.615 | 0.493 | 0.461 | 0.879 | 0.604 | 0.667 (m ≤ 34409) |
| thesis 20021 | lit E (m 186–2529) | (1,5,0) / (1,5,0) | 0.984 / 0.984 | 0.984 (-1e-05) | 0.983 | 0.992 | 0.974 | 0.984 | 0.984 | 0.984 (m ≤ 34409) |
| thesis 20021 | lit Pen2 (m 186–2529) | (0,5,1) / (0,5,1) | 0.984 / 0.984 | 0.984 (-1e-05) | 0.983 | 0.992 | 0.974 | 0.984 | 0.984 | 0.984 (m ≤ 34409) |
| thesis 20021 | lit Pen3 (m 186–2529) | (0,5,1) / (0,5,1) | 0.984 / 0.984 | 0.984 (-1e-05) | 0.983 | 0.992 | 0.974 | 0.984 | 0.982 | 0.984 (m ≤ 34409) |
| cosine 5003 | bil E (m 47–318) | (8,0,8) / (8,0,8) | 0.969 / 0.969 | 0.962 (0.0036) | 0.962 | 0.884 | 0.398 | 0.982 | 0.981 | 0.978 (m ≤ 2161) |
| cosine 5003 | bil Pen2 (m 47–318) | (8,0,8) / (8,0,8) | 0.969 / 0.969 | 0.962 (0.0036) | 0.962 | 0.884 | 0.398 | 0.982 | 0.981 | 0.978 (m ≤ 2161) |
| cosine 5003 | bil Pen3 (m 47–318) | (8,0,8) / (8,0,8) | 0.969 / 0.969 | 0.962 (0.0036) | 0.962 | 0.884 | 0.398 | 0.982 | 0.973 | 0.978 (m ≤ 2161) |
| cosine 5003 | lit E (m 47–318) | (1,15,0) / (1,15,0) | 0.995 / 0.995 | 0.979 (-0.0012) | 0.962 | 0.936 | 0.629 | 0.992 | 0.949 | 0.991 (m ≤ 2161) |
| cosine 5003 | lit Pen2 (m 47–318) | (0,15,1) / (0,15,1) | 0.995 / 0.995 | 0.979 (-0.0012) | 0.962 | 0.936 | 0.629 | 0.992 | 0.981 | 0.991 (m ≤ 2161) |
| cosine 5003 | lit Pen3 (m 47–318) | (0,15,1) / (0,15,1) | 0.995 / 0.995 | 0.979 (-0.0012) | 0.962 | 0.936 | 0.629 | 0.992 | 0.979 | 0.991 (m ≤ 2161) |
| cosine 20021 | bil E (m 186–2529) | (8,0,8) / (8,0,8) | 0.896 / 0.896 | 0.865 (0.00059) | 0.865 | 0.736 | 0.484 | 0.956 | 0.953 | 0.939 (m ≤ 34409) |
| cosine 20021 | bil Pen2 (m 186–2529) | (8,0,8) / (8,0,8) | 0.896 / 0.896 | 0.865 (0.00059) | 0.865 | 0.736 | 0.484 | 0.956 | 0.929 | 0.939 (m ≤ 34409) |
| cosine 20021 | bil Pen3 (m 186–2529) | (8,0,8) / (8,0,8) | 0.896 / 0.896 | 0.865 (0.00059) | 0.865 | 0.736 | 0.484 | 0.956 | 0.927 | 0.939 (m ≤ 34409) |
| cosine 20021 | lit E (m 186–2529) | (1,15,0) / (1,15,0) | 1.000 / 1.000 | 0.944 (4e-05) | 0.926 | 0.882 | 0.714 | 0.960 | 0.953 | 0.957 (m ≤ 34409) |
| cosine 20021 | lit Pen2 (m 186–2529) | (0,15,1) / (0,15,1) | 1.000 / 1.000 | 0.944 (4e-05) | 0.926 | 0.882 | 0.714 | 0.960 | 0.957 | 0.957 (m ≤ 34409) |
| cosine 20021 | lit Pen3 (m 186–2529) | (0,15,1) / (0,15,1) | 1.000 / 1.000 | 0.944 (4e-05) | 0.926 | 0.882 | 0.714 | 0.960 | 0.960 | 0.957 (m ≤ 34409) |

**Mirror-mode overlap of the lowest generalized eigenvector** (σ = +1 / σ = −1; control = wrong frequency, no dual part):

| span, p | photon lit Pen₂ (n₋ = 1) | photon lit Pen₂ control | P₀ bil Pen₂ | P₀ bil Pen₂ control | photon bil E | photon bil E control | P₀ bil E | P₀ bil E control |
|---|---|---|---|---|---|---|---|---|
| thesis 5003 | 0.080 / 0.080 | 0.074 | 0.950 / 0.207 | 0.004 | 0.208 / 0.976 | 0.461 | 0.212 / 0.974 | 0.014 |
| thesis 20021 | 0.063 / 0.063 | 0.025 | 0.962 / 0.256 | 0.004 | 0.273 / 0.959 | 0.533 | 0.276 / 0.958 | 0.073 |
| cosine 5003 | 0.472 / 0.471 | 0.822 | 0.946 / 0.209 | 0.016 | 0.212 / 0.975 | 0.038 | 0.216 / 0.973 | 0.002 |
| cosine 20021 | 0.566 / 0.565 | 0.778 | 0.960 / 0.259 | 0.002 | 0.276 / 0.958 | 0.052 | 0.278 / 0.957 | 0.001 |

(Pen₃ as Pen₂ to ±0.03; photon Pen_q = (4q − (q+1)²)·Eichler, so photon Pen and photon E swap the sign of σ. Full range: P₀ bil
Pen₂ σ = +1 0.839 / 0.947 / 0.842 / 0.947.) The bil forms keep 3 (thesis) / 7–10 (cosine) negative directions at every σ.

Best-fit matrices c·X(σ*) for Q_Z₀ (`best Q_Z0` in `gram_dual.json`): photon bil (all three metrics give the same matrix up to sign):
inertia (3,0,3) thesis / (8,0,8) cosine, lowest-eigenvector mirror cos 0.993 / 0.980 / 0.991 / 0.980 (thesis 5003 / thesis 20021 /
cosine 5003 / cosine 20021), against 0.881 / 0.844 / 0.880 / 0.844 for the control, at d = 0.835 / 0.615 / 0.962 / 0.865 (control
0.937 / 0.879 / 0.982 / 0.956), σ*·‖X_dual‖/‖X_dir‖ = 1.7–2.3. P₀ bil: mirror cos 0.807–0.998 with the dual, 0.480–0.999 for the
control (the direct P₀ comb already has it), d 0.42–0.88 vs control 0.43–0.88. Photon lit: the fitted rank-one Gram is (1, M−1, 0)
in thesis 5003 / 20021 and cosine 5003 (no negative direction; its "lowest eigenvector" is a null vector) and (0, 15, 1) in cosine
20021 with mirror cos 0.835 (control 0.778), d 0.944 (control 0.960).

**Verdict C.** The lit (Gram) photon form is rank one at every σ and range (Eichler (1, M−1, 0), Pen (0, M−1, 1)): its single
negative direction in the pencil metric is the photon line, present without the dual; adding the dual changes its mirror overlap
from 0.074 / 0.025 / 0.822 / 0.778 to 0.080 / 0.063 / 0.472 / 0.566, and d vs Q_Z₀ from 0.951 / 0.984 / 0.992 / 0.960 to best
0.946 / 0.984 / 0.979 / 0.944. The P₀ lit Eichler Gram (5003, m ≤ 86) is positive semidefinite, (5,1,0) / (16,0,0); Pen-lit P₀ with
a dual part is not computable. In the bil (polarized) forms the dual orbit at log(m/N₀) carries a direction close to the mirror mode:
for the photon the best-fit lowest eigenvector has mirror cos 0.98–0.99 (control 0.84–0.88), and with the sign that makes the dual
photon part negative the lowest eigenvector has cos 0.946–0.977 for P₀ (control 0.001–0.073). It comes with 3 (thesis) / 7–10
(cosine) negative directions, not one; d vs Q_Z₀ at σ = ±1 is 0.71–1.00, at the best σ 0.42–0.98 (photon bil: 0.02–0.26 below the
control; P₀: 0.00–0.06 below), and d vs −Pole after the best scalar is 0.29–0.85.

## D. Controls

* **Wrong frequency log m.** A_g(log m) = 0 for m ≥ N₀ > N, the dual part is identically zero, and every number reproduces
  `../pontryagin_index` F to the printed digits: P_η lit Pen₂ vs Q_η 0.821 / 0.774 (thesis 5003 / 20021), 0.940 / 0.895 (cosine);
  P_η bil Pen₂ vs Q_η 0.998 / 0.935, vs −Comb_η 0.614 / 0.556 (thesis); P₀ lit Pen₂ vs Q_Z₀ 0.951 / 0.984; P₀ bil Pen₂ vs Q_Z₀
  0.699 / 0.430, vs −Comb_Z₀ 0.161 / 0.153; photon lit Pen₂ vs Q_Z₀ 0.951 / 0.984 (thesis), 0.992 / 0.960 (cosine). (F's
  distances for these candidates are 0.43–1.00, not uniformly 0.95–1.00.)
* **Random phases** on each dual term (one draw, seed 20261024; column "random phases"): best d for bil P_η 0.593–0.993, bil P₀
  0.419–0.876, bil photon 0.604–0.981. For P_η and P₀ the true dual is closer than the random one by at most 0.05 (P₀ thesis 20021 E:
  0.444 vs 0.493) and the random one is closer by up to 0.30 (P_η thesis 20021 Pen₃: 0.593 vs 0.897). For the photon (whose dual
  coefficients σ′(m)·mass are all positive, so random phases scramble their signs) the true dual is closer by 0.01–0.25 in 11 of 12
  cases (thesis 20021 Pen₂: 0.615 vs 0.865), the random one by 0.011 in one (thesis 20021 Pen₃: 0.604 vs 0.615).

## E. Why the dual side enters at log(m/N₀), and what d would mean

`../level_explicit` B: Λ_S(s) = X^sΓ(s)P_S(s) = +Λ_D(2 − s), so the residue theorem on a strip gives
Σ_ρ H(ρ) = A_S + A_D − comb_S − comb_D, with comb_D coming from the left line, where Λ_S′/Λ_S(s) = −Λ_D′/Λ_D(2 − s). D(m) = 0
for m ≤ N, so the dual Dirichlet series starts at N₀:

  P_D(w) = Σ_{m≥N₀} D(m) m^{−w} = D(N₀) N₀^{−w} (1 + R(w)),  R(w) = Σ_{m>N₀} (D(m)/D(N₀)) (m/N₀)^{−w},

  −P_D′/P_D(w) = log N₀ − R′(w)/(1 + R(w)) = log N₀ + Σ_λ c̃_D(λ) e^{−λw},

with λ in the additive semigroup generated by {log(m/N₀) : m > N₀} (from log(1 + R) = Σ_k (−1)^{k+1}R^k/k; to first order
c̃_D(log(m/N₀)) = log(m/N₀)·D(m)/D(N₀)). Substituting w = 2 − s and moving the line to Re s = c, each e^{−λw} becomes
e^{−λ(2−c)}·(1/2π)∫h(τ)e^{iλτ}dτ = e^{−λ(2−c)} ĥ(λ)/2π. So

  comb_D = log N₀·ĥ(0)/2π + (1/2π) Σ_λ c̃_D(λ) e^{−λ(2−c)} ĥ(λ).

For a window test function (h = |ĝ|², ĥ ∝ A_g, the autocorrelation that F's comb samples at log n) the dual side is sampled at
**A_g(λ), λ = log(m/N₀) and sums of such**, never at log m: the constant log N₀ is the conductor shift (p → p/N₀ ≈ 108,
level_explicit C) and the rest lives on 0 < λ < L, i.e. N₀ < m < N₀N (the brief's cut m ≤ N₀e^{L/2} keeps λ < L/2). This is why
the level_explicit E orbit at log m vanished. Two bookkeeping points the candidate does not follow exactly: (i) the explicit formula
weights the dual by e^{−λ(2−c)}, (m/N₀)^{−3/2} at L(η)'s centre c = ½ (or (m/N₀)^{−1} at the level's centre 1, with n^{−1} on the direct
side); the brief's (m/N₀)^{−1/2} matches F's direct n^{−1/2}; both −1/2 and −3/2 were run (B). (ii) The explicit formula carries the
log-derivative coefficients c̃_D on the semigroup; the orbit candidate carries B(m)WP_η, whose polarized coefficient is
⟨P_η, B(m)WP_η⟩ = D(m) itself, just as F's direct part carries S(n) = G_η(n) and not Λ_η(n).

What the distance would mean. **d near 0**: the window form would be (up to scale) a pencil-metric Gram of level vectors; the
pencil space is Π₁ (inertia (H − 1, 0, 1), photon negative, cusp space positive by Eichler/Deligne, `../pontryagin_index` E), so
any such Gram has at most one negative square: κ ≤ 1 for Q_Z₀ and κ = 0 for Q_η (P_η lies in the cusp space) would follow from the
level. **d near 1**: the dual orbit at the shifted frequency is not the archimedean carrier in Gram form either; the archimedean
term and the mirror copy of the comb that level_explicit C finds in comb_D^rem are not reproduced by a Gram (or a polarized
form) of the Hecke orbit of WP.

## Verdict

The corrected candidate does not reproduce Q_η or Q_Z₀. At σ = ±1 the dual part is 14–3000 times the direct part in Frobenius norm
and d = 0.99–1.00 (P_η, bil), 0.82 / 0.87 (P_η lit Eichler, 5003, m ≤ 86), 0.71–1.00 (P₀ and photon vs Q_Z₀). At the best real σ
the distances are 0.88–0.995 (P_η bil), 0.815–0.821 (P_η lit Eichler, 5003), 0.42–0.88 (P₀ bil), 0.62–0.96 (photon bil), 0.94–0.98
(photon lit), against 0.90–0.998 / 0.82–0.94 / 0.43–0.88 / 0.88–0.98 / 0.95–0.99 for the wrong-frequency control (= pontryagin_index
F); for P_η and P₀ the random-phase dual comes within 0.05 of the true one or closer. The dual orbit at log(m/N₀) produces, in the polarized form, a
lowest eigenvector with mirror cos 0.95–0.99, together with 3–10 negative directions and at d ≥ 0.29 from −Pole; in the Gram form
(photon) it adds no negative direction. The Gram version proper (lit) with a dual part is computable from the cache only for the
Eichler metric at p = 5003 with m ≤ 86, and for the photon; the Pen₂/Pen₃ Grams with a dual part and everything at p = 20021 need
G(k) beyond NMAX, i.e. a rebuild of the Brandt θ-data (not done, per the brief).

## F. Log-derivative weights (`gram_dual_logderiv.py`, coordinator's follow-up)

Bilinear forms X = Dir + σ·Dual with the explicit formula's weights instead of the raw orbit coefficients:
* **Direct:** c_S(n) n^{−1/2} A_ij(log n), 2 ≤ n < N, c_S = Dirichlet log-derivative coefficients of a(n) = X(P, B(n)P). For P_η,
  Eichler, c_S = Λ_η on n < N (max dev 8.9e−16 / 1.2e−15), so Dir = ½Comb_η exactly (d vs −Comb_η = 0.000). P₀, Eichler: Dir = ½Comb_Z₀
  exactly. Pen_q: the log-derivative of the series Pen_q(P, B(n)P) (a(1) = 36, 54 for P_η).
* **Dual:** c̃(λ) e^{−3λ/2} A_ij(λ), with −P_d′/P_d(w) = log m₀ + Σ_λ c̃(λ)e^{−λw}, P_d(w) = Σ_m d(m) m^{−w}, d(m) = Re X(P, B(m)WP),
  m₀ = first m with d(m) ≠ 0, and c̃ = λ·log(1 + R) = λ Σ_k (−1)^{k+1}R^k/k on the semigroup of the log(m/m₀). The constant log m₀ is left
  out (it is a multiple of the L² Gram: the conductor shift of level_explicit). Weight e^{−3λ/2} = (m/m₀)^{−3/2} (centre ½).
  * P₀ (W P₀ = P₀) and the photon (W1 = 1): d = a, m₀ = 1, so c̃ is the ordinary Dirichlet log-derivative on log m: **exact**.
  * P_η: m₀ = 47 / 186 (Eichler), 12 / 47 (Pen₂), 6 / 24 (Pen₃) at p = 5003 / 20021 (the Pen series start below N₀ because B(q²) shifts
    D(q²m)). **c̃ on the semigroup is not computable exactly from the cache in the budget**: λ ranges over k-fold products of the
    ratios m/m₀ with k up to L/log(1 + 1/m₀) ≈ 180 (5003, E) / 970 (20021, E). Run instead: **k1** = the one-factor term
    c̃₁(m) = log(m/m₀) d(m)/d(m₀) at λ = log(m/m₀) (exact); **k≤2** = orders 1–2 with R binned on a λ-grid, h = 1e−3; **all orders**,
    binned, h = 2e−3 and 1e−3 as a check. The k≤2 dual is 1.3–140 times the k1 dual in norm, and the order-k sums grow to
    Σ|order k| = 7e4 (Pen₃ 5003), 2e11 (Pen₂ 5003), 6e72 (E 5003), 2e28 / 2e81 (Pen₃ / Pen₂ 20021), and overflow float64 (E 20021,
    ≥ 1e301), so the expansion in k is not convergent. The all-orders binned result agrees between the two grids only for Pen₃ at
    5003 (relative difference 0.0018 thesis / 0.025 cosine); elsewhere the difference is 0.41–12, or overflow: those rows are
    not computable, and are listed only with their h-check. Dual ranges cut by the cache at 20021: E m ≤ 34275 of 34410, Pen₂ m ≤ 8568
    of 8695, Pen₃ m ≤ 3808 of 4440.

**P_η**, targets Q_η, Arch₁₀₈, −Comb_η

| span, p | metric, dual | m₀ | ‖dual‖/‖dir‖ | inertia σ=+1 / −1 | d Q_eta σ=+1 / −1 | d Q_eta best (σ*) | d Q_eta free | d Q_eta direct only | d Arch108 best | d -Comb_eta best | mirror cos σ=+1 / −1 | best-fit c·X: inertia, mirror cos |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | E, k1 | 47 | 25.6 | (3,0,3) / (3,0,3) | 0.990 / 0.992 | 0.978 (0.0405) | 0.978 | 0.992 | 0.976 | 0.000 | 0.355 / 0.923 | (2,0,4), 0.174 |
| thesis 5003 | E, k<=2 binned | 47 | 819 | (3,0,3) / (3,0,3) | 0.999 / 0.999 | 0.982 (-0.000917) | 0.982 | 0.992 | 0.980 | 0.000 | 0.987 / 0.141 | (2,0,4), 0.341 |
| thesis 5003 | E, all orders binned h=0.001 [h-check rel diff 1.01] | 47 | 7.86e+55 | (3,0,3) / (3,0,3) | 0.966 / 0.966 | 0.966 (-7.94) | 0.966 | 0.992 | 0.901 | 0.000 | 0.396 / 0.244 | (3,0,3), 0.396 |
| thesis 5003 | Pen2, k1 | 12 | 22.9 | (3,0,3) / (3,0,3) | 0.992 / 0.992 | 0.992 (0.129) | 0.992 | 0.995 | 0.985 | 0.392 | 0.980 / 0.142 | (3,0,3), 0.065 |
| thesis 5003 | Pen2, k<=2 binned | 12 | 123 | (3,0,3) / (3,0,3) | 0.996 / 0.996 | 0.994 (-0.0047) | 0.994 | 0.995 | 0.989 | 0.363 | 0.086 / 0.835 | (3,0,3), 0.070 |
| thesis 5003 | Pen2, all orders binned h=0.001 [h-check rel diff 0.419] | 12 | 4.83e+05 | (3,0,3) / (3,0,3) | 0.797 / 0.797 | 0.793 (-1.55e-05) | 0.793 | 0.995 | 0.777 | 0.391 | 0.119 / 0.356 | (4,0,2), 0.980 |
| thesis 5003 | Pen3, k1 | 6 | 11.9 | (3,0,3) / (3,0,3) | 0.985 / 0.986 | 0.984 (0.187) | 0.984 | 0.991 | 0.983 | 0.419 | 0.812 / 0.254 | (3,0,3), 0.126 |
| thesis 5003 | Pen3, k<=2 binned | 6 | 16 | (3,0,3) / (3,0,3) | 0.997 / 0.995 | 0.950 (-0.059) | 0.950 | 0.991 | 0.957 | 0.423 | 0.658 / 0.411 | (3,0,3), 0.048 |
| thesis 5003 | Pen3, all orders binned h=0.001 [h-check rel diff 0.00175] | 6 | 7.55 | (3,0,3) / (3,0,3) | 0.998 / 0.999 | 0.982 (-0.0993) | 0.982 | 0.991 | 0.990 | 0.369 | 0.684 / 0.197 | (3,0,3), 0.104 |
| thesis 20021 | E, k1 (dual cut at m = 34275 of 34410) | 186 | 62.2 | (3,0,3) / (3,0,3) | 0.983 / 0.986 | 0.858 (0.0064) | 0.858 | 0.879 | 0.971 | 0.000 | 0.011 / 0.815 | (3,0,3), 0.098 |
| thesis 20021 | E, k<=2 binned (dual cut at m = 34275 of 34410) | 186 | 8.63e+03 | (3,0,3) / (3,0,3) | 0.994 / 0.994 | 0.861 (-4.14e-05) | 0.861 | 0.879 | 0.975 | 0.000 | 0.904 / 0.367 | (3,0,3), 0.107 |
| thesis 20021 | E, all orders binned h=0.001 [h-check rel diff overflow] (dual cut at m = 34275 of 34410) | 186 | inf | (2,2,2) / (2,2,2) | 1.000 / 1.000 | 0.879 (0) | 0.953 | 0.879 | 0.995 | 0.000 | 0.474 / 0.483 | (3,0,3), 0.093 |
| thesis 20021 | Pen2, k1 (dual cut at m = 8568 of 8695) | 47 | 84.7 | (2,0,4) / (4,0,2) | 0.997 / 0.998 | 0.888 (-0.00338) | 0.888 | 0.898 | 0.989 | 0.211 | 0.951 / 0.273 | (3,0,3), 0.056 |
| thesis 20021 | Pen2, k<=2 binned (dual cut at m = 8568 of 8695) | 47 | 4.09e+03 | (3,0,3) / (3,0,3) | 0.996 / 0.996 | 0.884 (8.43e-05) | 0.884 | 0.898 | 0.979 | 0.230 | 0.552 / 0.487 | (3,0,3), 0.011 |
| thesis 20021 | Pen2, all orders binned h=0.001 [h-check rel diff 8.21] (dual cut at m = 8568 of 8695) | 47 | 1.27e+64 | (1,1,4) / (4,1,1) | 0.988 / 0.988 | 0.898 (0) | 0.988 | 0.898 | 0.921 | 0.232 | 0.280 / 0.403 | (3,0,3), 0.064 |
| thesis 20021 | Pen3, k1 (dual cut at m = 3808 of 4440) | 24 | 41.5 | (3,0,3) / (3,0,3) | 0.999 / 1.000 | 0.865 (-0.00739) | 0.865 | 0.879 | 0.992 | 0.246 | 0.954 / 0.080 | (3,0,3), 0.052 |
| thesis 20021 | Pen3, k<=2 binned (dual cut at m = 3808 of 4440) | 24 | 844 | (3,0,3) / (3,0,3) | 0.985 / 0.985 | 0.867 (0.000362) | 0.867 | 0.879 | 0.984 | 0.269 | 0.052 / 0.873 | (3,0,3), 0.240 |
| thesis 20021 | Pen3, all orders binned h=0.001 [h-check rel diff 1.41] (dual cut at m = 3808 of 4440) | 24 | 7.29e+15 | (3,1,2) / (2,1,3) | 0.826 / 0.826 | 0.826 (0.122) | 0.826 | 0.879 | 0.798 | 0.269 | 0.448 / 0.206 | (3,1,2), 0.448 |
| cosine 5003 | E, k1 | 47 | 15.6 | (7,0,9) / (9,0,7) | 0.994 / 0.996 | 0.981 (0.0426) | 0.981 | 0.987 | 0.993 | 0.000 | 0.359 / 0.920 | (7,0,9), 0.077 |
| cosine 5003 | E, k<=2 binned | 47 | 496 | (8,0,8) / (9,0,7) | 1.000 / 1.000 | 0.985 (-0.000858) | 0.985 | 0.987 | 0.997 | 0.000 | 0.985 / 0.151 | (7,0,9), 0.234 |
| cosine 5003 | E, all orders binned h=0.001 [h-check rel diff 0.999] | 47 | 2.27e+56 | (6,3,7) / (7,3,6) | 0.966 / 0.966 | 0.966 (-794) | 0.966 | 0.987 | 0.960 | 0.000 | 0.062 / 0.178 | (6,3,7), 0.062 |
| cosine 5003 | Pen2, k1 | 12 | 15 | (8,0,8) / (8,0,8) | 1.000 / 1.000 | 0.993 (-0.0124) | 0.993 | 0.993 | 0.998 | 0.428 | 0.982 / 0.129 | (8,0,8), 0.232 |
| cosine 5003 | Pen2, k<=2 binned | 12 | 79.9 | (8,0,8) / (8,0,8) | 1.000 / 1.000 | 0.993 (0.00108) | 0.993 | 0.993 | 0.998 | 0.427 | 0.066 / 0.836 | (8,0,8), 0.189 |
| cosine 5003 | Pen2, all orders binned h=0.001 [h-check rel diff 0.446] | 12 | 4.08e+06 | (10,0,6) / (7,0,9) | 0.960 / 0.960 | 0.953 (5.89e-07) | 0.953 | 0.993 | 0.959 | 0.428 | 0.155 / 0.154 | (8,0,8), 0.175 |
| cosine 5003 | Pen3, k1 | 6 | 8.07 | (8,0,8) / (8,0,8) | 0.997 / 0.999 | 0.990 (0.0202) | 0.990 | 0.991 | 0.999 | 0.480 | 0.819 / 0.248 | (8,0,8), 0.085 |
| cosine 5003 | Pen3, k<=2 binned | 6 | 11.5 | (8,0,8) / (8,0,8) | 1.000 / 0.999 | 0.985 (-0.0553) | 0.985 | 0.991 | 0.995 | 0.488 | 0.635 / 0.432 | (8,0,8), 0.014 |
| cosine 5003 | Pen3, all orders binned h=0.001 [h-check rel diff 0.0246] | 6 | 6.67 | (8,0,8) / (8,0,8) | 0.998 / 1.000 | 0.990 (-0.0283) | 0.990 | 0.991 | 1.000 | 0.486 | 0.470 / 0.207 | (8,0,8), 0.105 |
| cosine 20021 | E, k1 (dual cut at m = 34275 of 34410) | 186 | 43.2 | (7,0,9) / (9,0,7) | 0.995 / 0.996 | 0.947 (0.0078) | 0.947 | 0.953 | 0.992 | 0.000 | 0.002 / 0.813 | (8,0,8), 0.098 |
| cosine 20021 | E, k<=2 binned (dual cut at m = 34275 of 34410) | 186 | 5.81e+03 | (7,0,9) / (9,0,7) | 0.998 / 0.998 | 0.950 (-3.75e-05) | 0.950 | 0.953 | 0.995 | 0.000 | 0.903 / 0.369 | (8,0,8), 0.091 |
| cosine 20021 | E, all orders binned h=0.001 [h-check rel diff overflow] (dual cut at m = 34275 of 34410) | 186 | inf | (3,10,3) / (3,10,3) | 1.000 / 1.000 | 0.953 (0) | 0.982 | 0.953 | 0.998 | 0.000 | 0.479 / 0.482 | (8,0,8), 0.092 |
| cosine 20021 | Pen2, k1 (dual cut at m = 8568 of 8695) | 47 | 61.3 | (8,0,8) / (8,0,8) | 0.999 / 1.000 | 0.953 (-0.00303) | 0.953 | 0.955 | 0.998 | 0.277 | 0.951 / 0.278 | (9,0,7), 0.071 |
| cosine 20021 | Pen2, k<=2 binned (dual cut at m = 8568 of 8695) | 47 | 2.95e+03 | (8,0,8) / (8,0,8) | 0.999 / 0.999 | 0.952 (7.99e-05) | 0.952 | 0.955 | 0.996 | 0.286 | 0.560 / 0.474 | (9,0,7), 0.009 |
| cosine 20021 | Pen2, all orders binned h=0.001 [h-check rel diff 12.4] (dual cut at m = 8568 of 8695) | 47 | 2.56e+64 | (5,5,6) / (6,5,5) | 0.952 / 0.952 | 0.952 (-25.1) | 0.952 | 0.955 | 0.964 | 0.286 | 0.031 / 0.270 | (5,5,6), 0.031 |
| cosine 20021 | Pen3, k1 (dual cut at m = 3808 of 4440) | 24 | 31.2 | (8,0,8) / (8,0,8) | 1.000 / 1.000 | 0.959 (-0.00726) | 0.959 | 0.961 | 0.997 | 0.331 | 0.954 / 0.087 | (8,0,8), 0.036 |
| cosine 20021 | Pen3, k<=2 binned (dual cut at m = 3808 of 4440) | 24 | 629 | (8,0,8) / (8,0,8) | 0.996 / 0.996 | 0.959 (0.000408) | 0.959 | 0.961 | 0.994 | 0.351 | 0.065 / 0.872 | (8,0,8), 0.082 |
| cosine 20021 | Pen3, all orders binned h=0.001 [h-check rel diff 0.81] (dual cut at m = 3808 of 4440) | 24 | 7.77e+15 | (6,5,5) / (5,5,6) | 0.954 / 0.954 | 0.954 (-6.1e-11) | 0.954 | 0.961 | 0.941 | 0.351 | 0.086 / 0.119 | (7,1,8), 0.086 |

**P₀~** (W P₀ = P₀: dual series = direct series, exact), targets Q_Z₀, −Comb_Z₀, −Pole

| span, p | metric, dual | m₀ | ‖dual‖/‖dir‖ | inertia σ=+1 / −1 | d Q_Z0 σ=+1 / −1 | d Q_Z0 best (σ*) | d Q_Z0 free | d Q_Z0 direct only | d -Comb_Z0 best | d -Pole best | mirror cos σ=+1 / −1 | best-fit c·X: inertia, mirror cos |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | E, exact | 1 | 0.171 | (4,0,2) / (4,0,2) | 0.682 / 0.696 | 0.681 (2.07) | 0.681 | 0.686 | 0.000 | 0.635 | 0.001 / 0.007 | (2,0,4), 0.985 |
| thesis 5003 | Pen2, exact | 1 | 0.146 | (4,0,2) / (3,0,3) | 0.703 / 0.722 | 0.690 (9.99) | 0.690 | 0.710 | 0.306 | 0.766 | 0.039 / 0.029 | (2,0,4), 0.986 |
| thesis 5003 | Pen3, exact | 1 | 0.212 | (4,0,2) / (3,0,3) | 0.693 / 0.662 | 0.649 (-2.08) | 0.649 | 0.679 | 0.365 | 0.719 | 0.096 / 0.073 | (3,0,3), 0.988 |
| thesis 20021 | E, exact | 1 | 0.115 | (3,0,3) / (3,0,3) | 0.435 / 0.453 | 0.435 (1.11) | 0.435 | 0.439 | 0.000 | 0.375 | 0.031 / 0.036 | (3,0,3), 0.997 |
| thesis 20021 | Pen2, exact | 1 | 0.106 | (3,0,3) / (3,0,3) | 0.532 / 0.543 | 0.531 (1.8) | 0.531 | 0.535 | 0.400 | 0.644 | 0.137 / 0.114 | (3,0,3), 0.986 |
| thesis 20021 | Pen3, exact | 1 | 0.126 | (4,0,2) / (4,0,2) | 0.569 / 0.586 | 0.569 (1.31) | 0.569 | 0.573 | 0.525 | 0.652 | 0.179 / 0.165 | (2,0,4), 0.979 |
| cosine 5003 | E, exact | 1 | 0.171 | (10,0,6) / (10,0,6) | 0.809 / 0.817 | 0.808 (2.06) | 0.808 | 0.811 | 0.000 | 0.878 | 0.012 / 0.012 | (6,0,10), 0.970 |
| cosine 5003 | Pen2, exact | 1 | 0.134 | (9,0,7) / (9,0,7) | 0.828 / 0.844 | 0.810 (20.1) | 0.810 | 0.834 | 0.207 | 0.920 | 0.025 / 0.027 | (6,0,10), 0.964 |
| cosine 5003 | Pen3, exact | 1 | 0.183 | (10,0,6) / (9,0,7) | 0.836 / 0.843 | 0.836 (1.35) | 0.836 | 0.838 | 0.410 | 0.951 | 0.020 / 0.026 | (6,0,10), 0.009 |
| cosine 20021 | E, exact | 1 | 0.127 | (8,0,8) / (8,0,8) | 0.652 / 0.652 | 0.649 (-0.0872) | 0.649 | 0.649 | 0.000 | 0.712 | 0.016 / 0.013 | (8,0,8), 0.996 |
| cosine 20021 | Pen2, exact | 1 | 0.101 | (8,0,8) / (8,0,8) | 0.677 / 0.690 | 0.674 (3.03) | 0.674 | 0.682 | 0.330 | 0.847 | 0.043 / 0.042 | (7,0,9), 0.984 |
| cosine 20021 | Pen3, exact | 1 | 0.144 | (9,0,7) / (8,0,8) | 0.725 / 0.722 | 0.720 (-0.384) | 0.720 | 0.721 | 0.475 | 0.869 | 0.036 / 0.122 | (7,0,9), 0.979 |

**photon** (W1 = 1, exact; Pen_q = const·Eichler, so the three metrics give the same rows: E shown), targets Q_Z₀, −Comb_Z₀, −Pole

| span, p | metric, dual | m₀ | ‖dual‖/‖dir‖ | inertia σ=+1 / −1 | d Q_Z0 σ=+1 / −1 | d Q_Z0 best (σ*) | d Q_Z0 free | d Q_Z0 direct only | d -Comb_Z0 best | d -Pole best | mirror cos σ=+1 / −1 | best-fit c·X: inertia, mirror cos |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| thesis 5003 | E, exact | 1 | 0.0896 | (2,0,4) / (3,0,3) | 0.904 / 0.928 | 0.770 (-38.6) | 0.770 | 0.915 | 0.609 | 0.247 | 0.072 / 0.122 | (3,0,3), 0.998 |
| thesis 20021 | E, exact | 1 | 0.0238 | (2,0,4) / (2,0,4) | 0.861 / 0.876 | 0.380 (-158) | 0.380 | 0.868 | 0.339 | 0.162 | 0.070 / 0.197 | (5,0,1), 0.995 |
| cosine 5003 | E, exact | 1 | 0.0954 | (10,0,6) / (10,0,6) | 0.976 / 0.984 | 0.931 (-30.4) | 0.931 | 0.980 | 0.858 | 0.640 | 0.020 / 0.029 | (7,0,9), 0.994 |
| cosine 20021 | E, exact | 1 | 0.0244 | (11,0,5) / (10,0,6) | 0.945 / 0.950 | 0.879 (-1e+03) | 0.879 | 0.948 | 0.759 | 0.373 | 0.044 / 0.052 | (5,0,11), 1.000 |


**Reading of F** (numbers only):
* P_η vs Q_η. k1: σ = ±1 0.983–1.000; best 0.858–0.993, which is 0.000–0.021 below the direct part alone (0.879–0.995); best-fit
  mirror cos 0.04–0.23. k≤2: σ = ±1 0.985–1.000; best 0.861–0.994 (0.000–0.041 below direct-only). The one all-orders case that passes
  the h-check (Pen₃, 5003): σ = ±1 0.998–1.000, best 0.982 (thesis) / 0.990 (cosine), against direct-only 0.991 / 0.991; inertia
  (3,0,3) / (8,0,8); best-fit mirror cos 0.104 / 0.105. Best d vs Arch₁₀₈ 0.957–0.999 for every k1 / k≤2 / Pen₃-all-orders row.
* P₀ vs Q_Z₀ (exact): the dual part is 0.10–0.21 of the direct part; best d 0.435–0.836, 0.000–0.030 below direct-only
  (0.439–0.838); inertia of the best fit (2–3, 0, 3–4) thesis, (6–8, 0, 8–10) cosine; best-fit mirror cos 0.96–0.997 (cosine 5003
  Pen₃: 0.009); d vs −Pole 0.375–0.951.
* Photon vs Q_Z₀ (exact; identical for E, Pen₂, Pen₃): best σ* = −39 / −158 / −30 / −1000 (thesis 5003 / thesis 20021 / cosine 5003 /
  cosine 20021); d = 0.770 / 0.380 / 0.931 / 0.879 against direct-only 0.915 / 0.868 / 0.980 / 0.948; best-fit inertia (3,0,3) /
  (5,0,1) / (7,0,9) / (5,0,11); best-fit mirror cos 0.998 / 0.995 / 0.994 / 1.000; d vs −Pole 0.247 / 0.162 / 0.640 / 0.373, vs −Comb_Z₀
  0.609 / 0.339 / 0.858 / 0.759. Here the direct coefficients are Λ(n)(1 + n) (log-derivative of ζ(s)ζ(s−1)) and the dual's are
  Λ(m)(1 + m) m^{−3/2}. The single case with κ = 1 in the best fit, and the lowest d of section F, is thesis 20021 (0.380).

**Verdict F.** With the log-derivative weights, the P_η forms do not reproduce Q_η wherever c̃_D is computable (k1, k≤2, Pen₃ 5003 to all
orders): best d ≥ 0.858, within 0.041 of the direct part alone (½Comb_η for Eichler). The exact dual c̃_D on the full semigroup is not computable from the
cache for E and Pen₂ at either level, or for Pen₃ at 20021 (non-convergent order expansion, binned sums unstable or overflowing). P₀:
d 0.43–0.84, the dual changes d by ≤ 0.03. Photon: the exact dual improves d vs Q_Z₀ by 0.05–0.49 over the direct part alone
(best 0.380 at thesis 20021, with inertia (5,0,1) and mirror cos 0.995); on the other three spans/levels it stays at 0.77–0.93.

## Scripts and runtimes (M5 Pro)

```
cd /Users/tomblackburn/Developer/new-physics && . research_tools/env.sh
cd openai-math/research/sage_2026-10-24/gram_dual
python3 gram_dual.py > gram_dual.log      # 31 s: checks, all candidates, both levels, both spans -> gram_dual.json
python3 gd_tables.py > tables.md          # < 1 s
python3 gram_dual_logderiv.py > gram_dual_logderiv.log   # 36 s, section F -> gram_dual_logderiv.json
python3 gd_tables_logderiv.py > tables_logderiv.md       # < 1 s
```
* `gram_dual.py`: imports `../pontryagin_index/pontryagin_windows.py`, `pencil_compare.py`, `../joint_weil/joint_weil.py`; reads
  `../pontryagin_index/pencil_level_<p>.npz`, `../brandt_rows/rows_<p>.npz`, `../brandt_rows/data_<p>.json` (read-only).
* `gd_tables.py`: every variant and target in `tables.md`; `compact()` produces the tables in this file.
