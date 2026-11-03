# u167_wick — proposal (registered 2026-11-02, before any computation)

Tom: the bridge map U at level 167 is defined by his crystallography. Light along [111] = the photon H = the Eichler mass
vector of the 15 maximal-order classes of the quaternion algebra ramified at {167, ∞}; Miller planes = the 15 class
directions e_i; magic angle = angle(e_i, H), its complement is the cusp part (the mass gap); Wick rotation = the sign flip
that makes the Lorentzian form Euclidean on the photon-free part: `Weil(g) = −B(Ug, Ug)` on photon-free windows
(`HodgeRealisation.weil_eq`; `CascadeBridge.U_weil`, `U_orth`, `U_T`).
`cand_theta` (2026-10-30) tested only POSITIVE doubles `‖Vg‖²` and says Krein doubles were not run. This run does not
repeat it; it reuses its W-harness (`compute/sage/cand_theta/cand_theta.py::harness`, basis Φ_j = (1−u²)⁴P^{(8,8)}_{2j}(u)).

## Repo normalisation (read from Definitions/Def_RH_Thesis_WeilForm.lean, Def_RH_NaturalHodge.lean)
* `IsWindow x g`: smooth, even, supported in |w| ≤ ½ log x. `poleMoment g = ∫ g(w)e^{−w/2}dw`.
* `weilForm x g = 2·M0² + (1/π)∫₀^∞ ĝ(τ)² k(τ)dτ − 2Σ_{n≤x} Λ(n)n^{−1/2} A_g(log n)`, ĝ = ∫g cos(τw), A_g(t) = ∫g(w)g(w+t)dw,
  k = Re ψ(¼+iτ/2) − log π. Equivalent single weight: `W(g,h) = 2M0(g)M0(h) + (1/π)∫₀^∞ ĝ ĥ ω_x`, ω_x = k − 2ΣΛ n^{−1/2}cos(τ log n).
* `heckeW p g = √p (g(w+log p) + g(w−log p))`: acts on ĝ(τ) by `√p·2cos(τ log p)`; photon (pole) at τ = ±i/2 gives p+1.
* Which input: `U : (ℝ→ℝ) →ₗ N`, linear, so U must be built from g itself (samples/translates/transform), NOT from g⋆g̃. The
  autocorrelation A_g (bilinear) can only appear through B(Ug,Ug). All candidates below use g.
* Level-167 model in the repo: V = ℝ¹⁵, B = J − (3D − B₂D) (D = diag Eichler weights w ∈ {1,2,3}), H = mass vector (sum 83), T₂ = B₂ᵀ.

## What is computed
1. **Data (Sage `BrandtModule(167)`)**: h, Eichler weights w_i, mass vector, Brandt matrices B(n) n ≤ 60 (exact), Brandt metric
   M (the one making every B(n) self-adjoint, found by test), Eisenstein/cusp splitting, charpoly check against
   (x − 3)·(Hecke polynomial of T₂ on S₂(Γ₀(167))), and the repo's `B = J − (3D − B₂D)` rebuilt and compared (class order matched by isomorphism).
2. **Magic angle**: cos²∠(e_i, H) in the Brandt metric for each of the 15 classes; compare to 1/3, 1/15, 1/(w_i·Σ1/w_j) = 6/(83 w_i).
   Also the Lorentzian cos² B_L(e_i,H)²/(|B_L(e_i,e_i)|·B_L(H,H)) for the two B_L below.
3. **Hecke intertwining (decisive for U_T)**: eigenvectors f of the cusp part, eigenvalues a_f(p), p = 2,3,5,7,11,13. For each f find
   τ ∈ ℂ (|Re τ| ≤ 80, |Im τ| ≤ 3, global grid + local polish) minimising
   `ρ_f(τ) = sqrt( mean_p |cos(τ log p) − a_f(p)/(2√p)|² )`. Photon: expect ρ = 0 at τ = ±i/2. Control: 2000 fake "Sato–Tate"
   eigenvalue vectors (cosθ_p with density (2/π)sin²θ, independent in p) through the same search; report the percentile of each f.
   Also ρ_f at the nearest zero γ_j (list `fold_test/zeros_zeta.json`): U diagonal in τ with W's spectral measure needs τ_f ∈ {γ_j}.
4. **Wick test** on photon-free windows (the subspace M0·c = 0 of span Φ_0..Φ_{J−1}, J ∈ {6, 10, 14}; levels x = 2.99, 7.39, 20.09):
   Lorentzian forms (state exactly), with P_H the M-orthogonal projection on the photon and P_c = 1 − P_H:
   * `B_L^Br(u,v) = ⟨P_H u, P_H v⟩_M − ⟨P_c u, P_c v⟩_M` (Brandt metric, cusp part flipped negative);
   * `B_L^rep` = the repo's `B = J − (3D − B₂D)` in the matched class order (Lorentzian by `BH_hodge`).
   Target `W_S ≈ s·(−B_L(UΦ_a, UΦ_b))_S`. Candidates (parameter-free except the overall scalar s):
   * **K0 baseline** (harness check): cand_theta T2, `U g = Σ_{n≤x} n^{−1/2} g(½ log n) B(n) e`, e = photon-orthogonal projection of
     class vector e_0, to confirm that with the photon part aligned (below) the Wick form is cand_theta's positive Gram on S
     (expected: identical, because on photon-free windows −B_L = +‖cusp‖²; so the Wick sign cannot change the verdict of any U with `orth`).
   * **K1 aligned light**: same cusp part, photon coefficient set to `κ·M0(g)` (pole moment lands on the photon), κ chosen so ĝ(i/2) matches
     (κ² = 1/B_L(Ĥ,Ĥ)·1); on S identical to K0 by construction (reported to show it).
   * **K2 unaligned light (genuine Krein)**: raw theta vector incl. its own photon component `Σ n^{−1/2} σ^{(167)}(n) g(½ log n)` (not the pole moment),
     for e = each of the 15 class vectors e_i (so 15 candidates) and for the mass-weighted e = Σ m_i e_i; Gram `−B_L` indefinite.
   * **K3 spectral, Hecke-forced frequencies**: `U g = Σ_f c_f ĝ(τ_f) f` with τ_f the best simultaneous Hecke frequency of step 3 (real part if |Im| small),
     c_f² = ⟨e_i,f⟩²_M averaged over classes i (canonical) — and the ORACLE version with c_f² ≥ 0 free (NNLS, 14 weights) at fixed τ_f.
     Control for the oracle: 14 random τ (uniform in [0, 30]) NNLS, 200 draws.
   * **K4 Hecke-translate variant** (the U_T test proper, at levels where it fits): seed g₀ = (1−u²)⁴ bump, radius r, photon-free; windows
     `g_n = T_n^W g₀` (T_{p^k} by the Hecke recursion on heckeW, multiplicative), n ≤ N_max with log N_max + r ≤ ½ log x; forced `U g_n = B(n) e`.
     Compare the exact Weil Gram `W(g_n,g_m)` (Fourier, using ĝ_n = λ_n ĝ₀) with `−B_L(B(n)e, B(m)e)` = `Σ_f c_f² a_f(n)a_f(m)` (canonical e = each class; and oracle NNLS
     14 weights). Levels x = 20.09 (n ≤ 4), e^7 = 1096.6 (n ≤ ~25). Control: fake-Sato–Tate eigenvalue sets through the same NNLS, 200 draws.
   Measures per candidate/level: s = ⟨W_S,G_S⟩/⟨G_S,G_S⟩, r = ‖W_S − sG_S‖_F/‖W_S‖_F, r₊ (s clamped ≥ 0), inertia of W_S, G_S, W_S − sG_S, generalized eigenvalues of
   (W_S, G_S) on range(G_S) (max/min and spread), controls: random PD (trace-matched) and random indefinite with the candidate's signature
   (X diag(±)Xᵀ, norm matched), 20 seeds each, medians and minima.

## Registered criteria (numeric)
* **Step 3**: POS if all 14 cusp eigenvectors have ρ_f ≤ 0.05 and the best τ_f is within 0.5 of a zero γ_j; NEG if every cusp eigenvector has ρ_f ≥ 0.2
  AND none lies below the 5th percentile of its fake-Sato–Tate distribution; MIXED otherwise.
* **Step 4**: a candidate is POS at a level if r < 0.01 (and the generalized eigenvalues of (W_S, G_S) all lie within ±10% of s); NEG at a level if r > 0.3;
  and it must also be below the 5th percentile of both controls to count as structure. Oracle fits (K3-oracle, K4-oracle) are upper bounds; they count as POS only if r < 0.01
  at all levels AND the same fit with random τ / fake eigenvalues has median r > 0.1 (so that the fit is not just freedom).
* **Overall**: POS only if Step 3 POS and at least one canonical (non-oracle) candidate POS at all three levels. NEG if Step 3 NEG and no candidate (oracle included) is
  POS in the above strict sense and no canonical candidate has r < 0.3 at any level. MIXED otherwise (e.g. Step 3 NEG but a fit with free weights is exact, or r in [0.01, 0.3]).
* A negative is to be written as a one-line LIVE_PROOF §8 entry (by the parent session).

## My expectation (written before the run)
Step 2: cos² = 6/(83 w_i) exactly (0.0723 for w = 1, 0.0361 for w = 2, 0.0241 for w = 3), not 1/3 and not 1/15. Step 3: the photon is exact at τ = ±i/2 (ρ ~ 1e−15);
cusp eigenvectors have ρ_f ≈ 0.3–0.6, at the level of the fake-Sato–Tate control (Hecke eigenvalues are Sato–Tate, cos(τ log p) is a one-parameter family;
six primes cannot be matched). Step 4: K0 = K1 on S (the Wick sign changes nothing once `orth` holds); K2 worse than K0 (the photon leak is negative); K3 at the Hecke-forced τ no better than at random τ;
K4 oracle residual comparable to the fake-eigenvalue oracle. Verdict NEG, with the structural remark that `HodgeRealisation.weil_eq` + `orth` makes the Wick form positive-definite on photon-free windows,
so Weil(g) = −B(Ug,Ug) is the same statement as a positive double ‖P_c Ug‖² = W(g) with an extra intertwining requirement, and the intertwining is where it fails.
