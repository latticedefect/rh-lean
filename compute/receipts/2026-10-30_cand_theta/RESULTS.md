VERDICT: NEG — none of the E8-theta, Brandt-vector or random-PD Grams is a definite double of Weil's window form at x = 2.99, 7.39, 20.09: every best-scalar residual is 0.86 – 0.99 (registered NEG line 0.3, POS line 0.01), and no candidate is meaningfully closer to `W_x` than a trace-matched random positive matrix (farther at 2.99, at the edge of its range at 7.39, inside it at 20.09).

# cand_theta — RESULTS

Registered in `proposal.md` (commit a99780f) before any computation. Data: `data/cand_theta.json` (every number below), `data/brandt_{167,1009}.json`.

## Harness check (T0: the same zero test on W's own ground state)
Basis J = 14, window Gram = I to 2.9e−13, W symmetric to 2e−16. `λ_min(W) = 1.5e−7 (x=2.99); 2.5e−15 (7.39), −4.2e−15 (20.09)` (the last two are the float floor: W has 3 and 5 eigenvalues below 1e−10·λ_max at J = 14, the same
numerically-null directions as the earlier ground_state receipts). Ground-state Fourier zeros of W: distance to (γ₁, γ₂, γ₃) = (1.2e−4, 9.5e−3, 7.1e−2) at 2.99; (6.5e−7, 3.4e−6, 1.5e−6) at 7.39; (1.2e−6, 6.4e−6, 4.6e−6) at 20.09.
So all three levels resolve γ₁ and γ₂ (the registered "within 0.1" test is applicable at every level), and the harness reproduces the earlier receipts.

## Best-scalar residual `r = ‖W − sG‖_F/‖W‖_F` (s > 0 in every case, so `r₊ = r`: no wrong-sign rescue)
| candidate | x = 2.99 | x = 7.39 | x = 20.09 | rank(G) at the 3 levels |
|---|---|---|---|---|
| T1-B  E8 theta, prime-matched weights | 0.9853 | 0.9501 | 0.9558 | 1, 5, 12 |
| T1-A  E8 theta, shell-count weights | 0.9672 | 0.8964 | 0.8915 | 2, 7, 14 |
| T2  Brandt q = 167 (primary e) | 0.9731 | 0.9307 | 0.9175 | 2, 7, 12 |
| T2  Brandt q = 1009 (primary e) | 0.9652 | 0.9169 | 0.9189 | 2, 7, 14 |
| T2 variants, 6 other `e`, q = 167 | 0.966 – 0.974 | 0.909 – 0.943 | 0.907 – 0.945 | |
| T2 variants, 6 other `e`, q = 1009 | 0.965 – 0.966 | 0.910 – 0.931 | 0.865 – 0.907 | |
| T3  random PD, trace(W), 20 seeds: median (min – max) | 0.793 (0.778 – 0.836) | 0.862 (0.821 – 0.904) | 0.932 (0.882 – 0.959) | 14 |
| plain `s_n = log n` sampling (degeneracy check), T1-B / T1-A / T2-167 / T2-1009 | 1.000 / 0.980 / 0.980 / 0.980 | 0.985 / 0.974 / 0.990 / 0.973 | 0.981 / 0.983 / 0.991 / 0.993 | 0 – 4 |
(`n = 1` has Λ = 0, so T1-B at x = 2.99 has one non-zero weight, n = 2, and G has rank 1; with `s_n = log n` it has none, `G = 0`.)

## Inertia
`G` is PSD by construction (smallest eigenvalue at the float floor, `|λ| ≤ 7e−13`, wherever it is rank-deficient). Nullities at the three levels: T1-B 13, 9, 2; T1-A 12, 7, 0; T2-167 12, 7, 2; T2-1009 12, 7, 0. Only T1-A and T2-1009 at x = 20.09 are full rank (`λ_min(G) = 0.030` and `3.7e−5`).
`W − sG` is indefinite in every case: inertia (+,0,−) = (13,0,1), (9,0,5), (5,0,9) for T1-B; (12,0,2), (8,0,6), (4,0,10) for T1-A; (12,0,2), (8,0,6), (5,0,9) for T2-167; (12,0,2), (8,0,6), (5,0,9) for T2-1009. The best scalar leaves a residual of both signs.

## Ground state: Fourier zeros against γ₁ = 14.1347, γ₂ = 21.0220, γ₃ = 25.0109
Distance from the nearest zero of the lowest eigenvector of G to γ₁ / γ₂ / γ₃:
* T1-B: 3.73 / 1.81 / 0.37 (2.99); 3.49 / 1.56 / 2.43 (7.39); 8.10 / 1.22 / 0.99 (20.09). All three levels have nullity ≥ 2, so the vector is an arbitrary null vector.
* T1-A: 6.27 / 0.28 / 0.94 (2.99); **0.0997** / 1.29 / 1.96 (7.39); 5.06 / 1.78 / 1.67 (20.09). The 0.0997 at 7.39 is a coincidence of a 7-dimensional null space (T2-1009 variant `rand 0` lands 0.002 from γ₁ at the same level, same cause; its distance to γ₂ was not recorded for variants). At 20.09, where G is non-degenerate, the lowest zeros are 9.08, 22.8, 26.7.
* T2-167 (primary e): 2.00 / 0.32 / 3.67 (2.99); 0.82 / 0.83 / 1.83 (7.39); 5.04 / 1.89 / 1.81 (20.09).
* T2-1009 (primary e): 3.25 / 3.64 / 7.63 (2.99); 1.38 / 2.51 / 2.93 (7.39); 5.06 / 1.82 / 1.81 (20.09, non-degenerate).
* T3 (20 seeds): median distance to γ₁ 3.47, 1.21, 1.14 and to γ₂ 2.64, 1.84, 0.98; seeds within 0.1 of γ₁: 1, 1, 0; within 1: 4, 7, 7 (of 20).
No candidate has a zero within 0.1 of both γ₁ and γ₂ at any level. A nullity above 1 (all but two of the 12 non-control cases) means the zero test is not even well-posed for G: two linear constraints (zeros at γ₁, γ₂) can be met inside a null space of dimension 7 or 12.

## Verdicts (registered rule)
* T1 E8 theta (both weightings): **NEG** (r ≥ 0.89 > 0.3 at every level; no zero within 1 of γ₁ at 2.99 or 20.09, and the single hit at 7.39 is an accident of a degenerate null space).
* T2 Brandt vectors, q = 167 and q = 1009: **NEG** (r ≥ 0.91 on the primary e, ≥ 0.86 on every variant; worse of the two q is NEG).
* T3 control: fails as required (r 0.78 – 0.96, median γ₁ distance 1.1 – 3.5), with chance zero-hits at 1 of 20 seeds within 0.1 at two levels.
A stronger reading of the same table: at 2.99 every T1 and T2 residual is larger than the whole trace-matched random control range (control 0.778 – 0.836; candidates ≥ 0.965); at 7.39 all but T1-A (0.896) exceed the control maximum 0.904 (control 0.821 – 0.904; candidates ≥ 0.908 except T1-A). At 20.09 the candidates (0.86 – 0.95) sit inside the control's range (0.88 – 0.96), slightly below its median 0.93, and only two T2-1009 variants (0.865, 0.878) are below the control minimum 0.882. The candidates carry no more signal toward `W_x` than a positive matrix of the right trace.

## Obstructions (one sentence each)
* T1: a sampled E8 form `Σ u_n² Φ(s_n)Φ(s_n)ᵀ` has rank at most the number of shells `n ≤ x` (1 for the prime-matched weights at x = 2.99), is a positive square on every prime, and has no archimedean `log τ` kernel, while `W_x` is a full-rank continuum form whose prime half `−2Σ Λ(n)n^{−1/2}(g*g)(log n)` is signed and bilinear — magnitude-matching ζ's prime weights (derivation in `proposal.md`) cannot supply the sign, the convolution structure or the rank.
* T2: the Gram of `Σ c_g(n) T_n e` has rank at most `min(#n ≤ x, cusp dim, J)` (≤ 2 at x = 2.99, ≤ 7 at 7.39) and is the Hecke-algebra's positive form on a single cusp vector, with no archimedean factor and no sign for the prime side, so it explains at most `1 − r² ≈ 5–25%` of `‖W‖_F²` and its ground state is a null vector with no relation to the ζ zeros; the bounded size of the level (167 versus 1009, 15 versus 84 classes) makes no difference (r within 0.01 of each other).
* T3: positive definiteness at the right trace is the only property the control has, and it gives r ≈ 0.8 – 0.95, which is the number the candidates have to beat.

## Notes
* The proposal said 1009 has 85 classes; Sage gives h = 84 (cusp dimension 83); q = 167 has h = 15 (cusp 14). Self-adjointness was asserted in the run (`M T_n = T_nᵀ M` with `M = diag(1/w_i)`, columns), as was `T_n η = σ₁(n) η` for the photon vector.
* The Eichler metric uses Sage's `monodromy_weights` as `|O_i^×|/2`; the column convention is the one verified by the assertion.
* Not run (out of the registered scope): signed (indefinite-metric) doubles, a double with a Krein/negative sector (the sign of the prime half is the open piece), or Gram fits at levels above 20.09.
