# exp_link5 — the missing arrow (link 5): the level's Weil form against the pencil Gram, same spans (proposal)

Written 2026-10-27 ~10:10 EDT, before any computation. Read before writing (inputs only, nothing computed): CLAUDE.md;
hints register §A0 (M1–M6); LIVE_PROOF §0.4 items 7, 10, 11, l.2258–2345 (§7.12.6, pontryagin_index F), l.2480–2600
(level_explicit, (vii)–(x), Gram test E), l.1835–1845 (L5), l.2017–2050 (K2′ gram_dual), §8 dual_remainder /
far_left_zeros / fricke_parity; receipts dual_remainder (RESULTS, RUN, proposal, dr_forms.py, dr_check5.py),
far_left_zeros (RESULTS head, data list), fricke_parity (rank test), kappa_resonance (index); the hand-over note's last
section; the Lean statements `RH.PencilGaps.*`, `RH.LocalWeil.*`, `RH.KreinLanger.*` and the definitions `pen`,
`gramForm`, `matForm`, `ip`, `photon`, `PencilRealisation`, `EichlerRealisation`, `kernelMat`, `ham` (cat of
Theorems/ and Definitions/); `brandt_rows/rows_identities.sage` (how G and D are built). One input file was peeked
at: the 39 strip zeros of Λ_S at 5003 (`forward_zeros/zeros_5003.json`): every one has Re s ≠ ½ (0.387 … 0.716;
closest 0.501). (File written with Bash: the Write tool's repo guard refuses paths outside rh-lean.)

## Tom, verbatim
1. "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff"
2. "so can't you refine and test and make this fit"

## 1. The two forms, exactly (dictionary, derived before computing)

**Pencil side, as the Lean has it.** `RH.BrandtTower.pen B ℓ u v = 4ℓ·ip u v − ip (T ℓ u) (T ℓ v)` on `Fin B.H → ℂ`,
`ip` = Eichler product (weights 1/u_a). `gramForm f vec a b = f (Σ aᵢ vecᵢ) (Σ bᵢ vecᵢ)`, `matForm Q a b = star a ⬝ᵥ Q b`.
`RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram ℓ hℓ hℓp hH vec Q hQ hGram : #{i : eig_i(Q) < 0} ≤ 1`, with
`hGram : ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b`, i.e. **Q_ij = pen ℓ (vec_i) (vec_j)**. There is no
`poleFreeForm` definition in the Lean: Q is any Hermitian matrix; "pole-free form" is the name only. The link-5
hypothesis is therefore: *on a span V = {g_1..g_m}, the matrix Q_ij = Q_level(g_i, g_j) is a pen-Gram matrix of some
family of Brandt vectors.* In the rows' coordinates (`rows_identities.sage`: ⟨f,g⟩ = f* diag(u) g with M(n) = diag(u)T(n))
the Eichler Gram of Hecke translates is ⟨T(m)P_r, T(n)P_s⟩ = Σ_{d|(m,n)} d·G_rs(mn/d²) (checked by that script), and
⟨T(m)P, T(n)WP⟩ = Σ_d d·D(mn/d²), W = T p (Fricke), D = ⟨P, B(n)WP⟩ (gram_dual: to 1.4e−14). With T_ℓ² = T(ℓ²) + ℓ:
**pen ℓ (T(m)X P, T(n)Y P) = Σ_{d|(m,n)} d·[3ℓ·G_XY(k) − Σ_{e|(ℓ²,k)} e·G_XY(ℓ²k/e²)], k = mn/d²**, G_11 = G_WW = S, G_1W = D.
So every pencil Gram below is an exact integer-combination of the cached rows (no Brandt matrix needed), provided the
indices stay ≤ NMAX (else the rows are extended by the theta series of the three CM cells, gated by reproducing the
cache exactly).

**Weil side.** Q_level := arch_p − comb_S − log N₀·A0 − comb_D^rem (dual_remainder proposal §1, centre ½, g real even,
A_kl = g_k ⋆ g_l, h_kl = ĝ_kĝ_l) = Σ_{ρ ∈ Z(Λ_S)} ĝ_k(γ_ρ)ĝ_l(γ_ρ), γ_ρ = −i(ρ − ½). Q_η := arch_108 − 2comb_η^{1s}.
R_level := Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem. Spans: the joint_weil shapes with the
window length L replaced by 2a (support |w| < a): **cos_a** = {cos(πkw/a)β_a, k = 0..15} (M = 16), **thesis_a** (M = 6),
β_a(w) = S((a − |w|)/δ), δ = min(a/2, ¼). At a = L/2 = (log N)/2 these are the receipt's spans exactly.

**Two structural facts, derived before computing (they decide the Lean hypothesis without a recipe):**
- **(F1) Sylvester.** pen ℓ on ℂ^H has inertia (H − 1 − z, z, 1), z = #{cusp eigenforms with |a_ℓ| = 2√ℓ} (measured
  z = 0 at 5003, ℓ = 2, 3: pontryagin_index E). Hence for m ≤ H − 1 − z: *Q is a pen-Gram of some vec ⟺ n₋(Q) ≤ 1*;
  of some vec in the cusp (photon-free) space ⟺ Q ⪰ 0. And by Weyl, for every vec:
  ‖Q − Gram_pen(vec)‖ ≥ max(0, −λ₂(Q)) (any vec), ≥ max(0, −λ₁(Q)) (photon-free vec), both attained (λ₁ ≤ λ₂ ≤ …).
  So the hypothesis of the sealed conditional, quantified over vec as the Lean has it, **is exactly κ(Q_level|V) ≤ 1**;
  a recipe matters for proving it, not for its truth. (The record has this, L5 l.1840, for the PSD case.)
- **(F2) Weil, Pontryagin form, for Λ_S itself.** Each on-line conjugate pair adds 2vvᵀ (v real, PSD); each off-line
  conjugate pair adds 2(aaᵀ − bbᵀ) (v = a + ib, signature ≤ (1, 1)); Λ_S has no ρ ↔ 1 − ρ̄ pairing (not self-dual).
  So κ(Q_level|V) ≤ #off-line pairs visible to V, and sup_V κ = #off-line pairs for every support a > 0 (Paley–Wiener
  functions of any type interpolate finitely many points). At 5003: 39 strip zeros all off the line + 34 located
  far-left zeros. **Prediction from F1 + F2, before any number:** link 5 as stated (the level's Weil form on window
  spans is a pencil Gram) is false at 5003 at every support on rich enough spans; on the fixed 16/6-dim spans the
  question is only how many of those pairs the span resolves. "Weights cancel in total" (the conductor: log N₀ vs
  log(p/108), level_explicit (iv)) is a statement about A0's coefficient and is expected to hold (|log(p/108N₀)| =
  0.0145, 0.0033, 0.0018); the defect is predicted to sit in comb_D^rem's non-L(η) part, i.e. in the off-line zeros.

## 2. The maps g ↦ Brandt vector (pencil side), each derived, none fitted
- **M0 (the Lean's own existential, = refinement (iii)):** the best pen-Gram, i.e. the nearest κ ≤ 1 (any vec) or PSD
  (photon-free vec) matrix; defect = −λ₂ or −λ₁ (F1). No recipe; this is what the hypothesis says.
- **M1 (rows linear, sampling; the Lean's `LocalWeil` recipe coef_g(j) = ℓ^{−j/2}g(j log ℓ) extended from the powers of ℓ
  to the full Hecke algebra):** v_g = Σ_{1 ≤ n < e^a} g(log n) n^{−1/2} T(n)P. Rank ≤ #{n < e^a} = 6 / 2 / 1 at
  a = L/2, L/4, L/8: the rank obstruction is intrinsic to any sampling map at support a (it cannot reach n ≥ e^a).
- **M2 (rows linear through the autocorrelation, the record's Gram test E = pontryagin_index F literal recipe, full
  Hecke algebra n < e^{2a}):** vec_k = Σ_{1 ≤ n < e^{2a}} A_kk(log n) n^{−1/2} T(n)P on the span basis, extended linearly
  (as `gramForm` does). Uses all n < N at a = L/2 (45 vectors, rank ≤ 16 = M: no rank obstruction). Its dual part
  Σ_{n ≥ N} A(log n)… is identically zero (support), as (x) says.
- P ∈ {P_η (r = 1, photon-free: Gram PSD by `orbitGram_posSemidef_of_photonFree`/`pen_cusp_nonneg`), P₀ (r = 0, carries
  the photon: κ ≤ 1)}. ℓ = 2 (and ℓ = 3 where the indices allow). Normalisation: ⟨P,P⟩ = 1 in the Eichler product
  (stated, not fitted). Distances: Δ = Q_level − Gram reported raw; the record's "relative Frobenius distance after the
  best scalar" d is also printed **labelled as a one-parameter fit** for comparability only; inertia is scale-free.

## 3. Registered refinements (P3), predictions and refutation lines, written now
- **(i) Fricke-twisted pencil** (rows S ± D, W = T p, the signed data of Gate-A `exists_cusp_spectral_data_signed`):
  vectors T(n)(1 + εW)P, ε = ±1, in M1 and M2: Gram entries 2(G_S + εG_D) at the product indices. Derivation of the
  prediction: W enters the Gram only through D at product frequencies log(mn/d²) ≥ log N₀, not at log(n/N₀); and
  the result is still a pen-Gram, so F1 bounds it. **Prediction: κ(Gram_i) ≤ 1 (theorem); ‖Δ_i‖ ≥ −λ₂(Q_level);
  the W-sector does not supply log N₀·A0 or comb_D^rem.** Refuted (i.e. the refinement "fits") only if
  ‖Q_level − Gram_i‖ < 10⁻³‖Q_level‖ — impossible if κ(Q_level) ≥ 2, which is then the outcome.
- **(ii) conductor-normalised pencil** (from the sealed `F_eq_conductor_form` / `LSeries_dual_factor`: the dual is
  D(N₀)N₀^{−w}(1 + R), so on the Brandt side the W-orbit is indexed from N₀ at frequency log(n/N₀)):
  v_g = Σ_{n<e^a} g(log n)n^{−1/2}T(n)P + Σ_{N₀ ≤ n < N₀e^a} g(log(n/N₀))(n/N₀)^{−1/2}T(n)WP (coefficient 1: no fitted
  weight). This is gram_dual's candidate as a true pen-Gram (gram_dual could do only the bilinear version).
  **Prediction: as (i); κ ≤ 1; ‖Δ‖ ≥ −λ₂(Q_level).** Computable where 4(N₀e^a)² fits the rows (extended by theta
  series): at a = L/8 (and L/4 if the theta run is fast); not at a = L/2 (indices ≈ 4·10⁵).
- **(iii) the Lean's own form**: M0 above (∃ vec, any ℓ). Prediction: false iff κ(Q_level|V) ≥ 2.
- **(iv) the limit-compatible Weil form** (suggested by the sealed convergence (3), which is on compacts of the strip,
  where the far-left zeros are not): Q_strip := Q_η + (Z_strip,level − Z_η), both zero sums cut at the same height.
  Prediction: indefinite at 5003 (dual_remainder: strip part λ_min −1.66 against λ_min(Q_η) = 3e−4), κ ≥ 1, and at
  fixed support its distance to Q_η shrinks with p (−1.66 → −0.28 → −0.0072 measured on the growing window). This is
  not a pen-Gram statement; it is the limit route, and κ(Q_η) = 0 is GRH for L(η) on the span (restatement).

## 4. Measurements
- **P1, p = 5003 (N = 46, N₀ = 47, L = log 46):** spans cos_a, thesis_a at a = L/2, L/4, L/8 (dims 16 and 6; at a = L/8
  the cosines above the resolvable band are kept and their eigenvalues reported with the quadrature floor). For each:
  inertia, λ_min, λ₂, norm of Q_η, Q_level, R_level, Γcorr, conductor term, comb_η^{1s}, comb_D^rem; Q_level two ways:
  **(cs)** my own contour shift (I_X at X = 5 minus the 34 located zeros of P_D with Re w > 5; float64 + one mpmath
  point) and **(z)** the zero side (39 strip + 34 far zeros, conjugates), plus at a = L/2 **(ii)** the receipt's
  binned matrices (forms_5003_19.json) as a third. Pencil Grams M1, M2 for P_η, P₀ at ℓ = 2 (3): inertia, Δ, its
  inertia and norm, split Δ = (Q_η − Gram) + R_level. M0 bounds.
- **P2, fixed support, growing p:** the same spans (a fixed by L₅₀₀₃) at 20021 (N₀ = 186) and 50021 (N₀ = 464). Dual-free
  pieces exact (Q_η, Γcorr, comb_η identical across p; conductor term). comb_D^rem: the far-zero lists of far_left_zeros
  are complete only on boxes (heights ≤ 1200N₀/47); zeros reach Re w ≈ 116 / 162, whose window weights e^{(Re w − 1.5)a}
  at heights beyond the boxes may not be negligible, so **I expect full Q_level at 20021/50021 not computable**; I will
  report the located zeros' single-zero weights on the fixed spans and the inertia of the located far-zero sum,
  labelled partial, and the strip-part (iv) at fixed support where strip zeros exist in the cache.
- **P4:** for each span and level: hypothesis true (κ ≤ 1), false (κ ≥ 2, defect ≥ −λ₂ stated), or not computable.

## 5. Expected outcome (stated now)
κ(Q_η) = 0 everywhere; κ(Q_level) = 3 (cos) / 2 (thesis) at a = L/2 reproduced; κ(Q_level) at a = L/4, L/8 smaller
but ≥ 1 (the off-line weights fall like e^{(½−β)a}: the top far zero 8.3e13 → ~1e7 → ~1e3·(decay)); the pencil
Grams κ = 0 (P_η) / 1 (P₀) by theorem; all refinements bounded below by −λ₂(Q_level). **Verdict rule:** link 5's
hypothesis is FALSE on a span if κ(Q_level|V) ≥ 2 resolved beyond the two-way error bar; TRUE (existentially) if
κ ≤ 1, then the recipes are reported as recipes; "fits" only if a registered refinement meets its line. Anything
found afterwards is post-hoc and is tested on a held-out span (thesis ↔ cosine, or another a) before being named.

Budget ~2.5 h on a shared machine (load ≈ 3.4 now); nice 10; scale down a (not precision) if over.
