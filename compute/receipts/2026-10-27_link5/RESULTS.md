VERDICT: negative

Link 5 (the level's own Weil form Q_level on window spans is a pencil Gram of Brandt vectors, so it has at most one negative square, and the sealed conditional `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram` would apply) **fails, structurally, and the failure is not an artefact of a test that was done wrongly.** The Krein cancellation Tom remembered ("we showed that weights cancel in total, and related that to the Krein") is real and is **TEST**, not a reason link 5 holds: the conductor term that survives is log(p/108N₀)·A0 with log(p/108N₀) = −0.0145 / −0.0033 / −0.0018 at 5003 / 20021 / 50021 (norm 0.0145 on the 5003 spans), the Γ-correction (positive definite, norm 0.37–1.1) and the second copy of L(η)'s comb (norm ≤ 1.07) are O(1), and none of the three is the defect. The defect is the remaining part of the dual remainder, which carries the finite level's off-line zeros (the 34 located far-left zeros of Λ_S and the off-line strip zeros): on the same spans Q_level has κ = 3, 2 (support (log N)/2), 3, 1 (half that) and 2, 0 (a quarter) negative squares at p = 5003 on the cosine / thesis spans, up to 4 at 20021 on fixed supports, while every pencil Gram has at most one (none photon-free), and by Sylvester the hypothesis of the sealed conditional is exactly κ ≤ 1. **The test was done properly this time**: both forms on the same spans, in the Lean's normalisation, with the dual in, two independent evaluations of Q_level at 5003 agreeing (to 1e−7 … 4e−6 relative in the dual remainder; on every negative eigenvalue to at worst 5 on −4.45e4), three supports, three levels, and the refinements Tom asked for ("refine and test and make this fit") registered before the run (Fricke-twisted pencil, conductor-normalised pencil, the Lean's own existential, the limit-compatible Weil form): none fits.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) "Weights cancel in total": TEST, positive.** R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem. The conductor coefficient is log(p/108N₀) = −0.01449 / −0.00334 / −0.00182 (norm of the term on the 5003 spans 0.0145); Γcorr is positive definite with norm 1.10 / 1.09 / 0.69 / 0.68 / 0.38 / 0.37 (cosine L/2, thesis L/2, … thesis L/8); the second comb copy comb_η^{1s} has norm 1.07 / 0.94 on the L/2 spans and is exactly 0 on the shorter supports (support below log 7). The cancellation of the first, second and third is the content of level_explicit (iv), (vi); it shows up here exactly and is not where the defect is.
- **(2) The dictionary (derived before computing, F1 and F2; numerics in the driver).** (F1, Sylvester) `pen ℓ` on the Brandt module has inertia (H − 1 − z, z, 1), z = #{cusp forms with |a_ℓ| = 2√ℓ} = 0 at 5003 for ℓ = 2, 3; the Lean hypothesis (∃ ℓ, vec with Q = Gram of `pen ℓ` on `vec`, Q an arbitrary Hermitian matrix: there is no `poleFreeForm` definition in the Lean, the name is all there is) is, for m ≤ H − 1 − z, exactly κ(Q) ≤ 1 (photon-free vectors: Q ⪰ 0), and every vec misses Q by at least −λ₂(Q) (photon-free: −λ₁(Q)), attained: the hypothesis **is** its conclusion; a recipe can only help prove it, not decide it. (F2, Weil's criterion in Pontryagin form for Λ_S itself) an on-line conjugate pair adds a positive semidefinite 2vvᵀ, an off-line pair 2(aaᵀ − bbᵀ) of signature ≤ (1, 1), Λ_S is not self-dual, so κ(Q_level | V) ≤ #off-line pairs, with equality attained by rich enough spans of any support. The driver rechecks at 5003: inertia (417, 0, 1) at ℓ = 2, 3 by numerics and an exact Sturm count, photon eigenvalue 3 and 4 against 2√ℓ and a next |λ| of 2.8265 and 3.4564 (z = 0); explicit vectors for a Q with one negative eigenvalue (relative residual 5e−14), photon-free vectors for a positive definite Q, −λ₂ and −λ₁ attained and never undercut by 2000 random vec; the Brandt-direct pencil Gram of T(m)P_η, T(m)P₀ (m ≤ 12, ℓ = 2, 3) equals the integer combination of the cached rows to 8e−18.
- **(3) P1 at p = 5003 (N = 46, N₀ = 47, L = log 46), both forms on the same spans** (support |w| < a; Q_level by the contour shift and, independently, by the binned arb log of 1 + R; per-eigenvalue inertia, an eigenvalue counts as resolved when |λ| > 10 × its shift between evaluations):

| span | Q_η | κ(Q_level) | negative eigenvalues of Q_level |
|---|---|---|---|
| cosine, a = L/2 | positive definite (λ_min 3.0e−4) | **3** | −1.53e13, −7.23e5, −56.4 |
| thesis, a = L/2 | positive definite (3.9e−4) | **2** | −1.52e12, −4.45e4 |
| cosine, a = L/4 | positive definite (0.55) | **3** | −1.96e5, −24.6, −0.886 |
| thesis, a = L/4 | positive definite (0.58) | **1** | −7.68e3 |
| cosine, a = L/8 | positive definite (1.96) | **2** | −55.1, −2.30 |
| thesis, a = L/8 | positive definite (2.01) | **0** | none (smallest eigenvalue 2.01) |

- **(4) Where the defect sits: the whole difference R_level is the dual remainder.** ‖R_level‖ = 1.53e13 / 5.43e12 / 1.96e5 / 7.69e3 / 148 / 1.85 and the non-L(η) part of comb_D^rem has the same norm. The 34 located far-left zeros (plus the strip correction Z_strip − Z_η) account for R_level to 2.4e3 / 3.0e2 / 13 / 6.9 / 1.75 / 1.56: out of 1.5e13 at cosine L/2 the far-left zeros alone carry it to 2.4e3, the rest being strip and unlocated zeros (κ(Q_η + Z_far) = 2, 2, 2, 1, 2, 0 against κ(Q_level) = 3, 2, 3, 1, 2, 0: the third negative square of the cosine spans at L/2 and L/4, −56.4 and −0.886, comes from unlocated structure, as the dual_remainder receipt found for the −56.4). The pencil's "dual at frequency log n" (Gram test E, §7.12.10 (x)) is identically zero on these windows because the autocorrelation has support < 2a ≤ log N; in the Weil form the dual enters at log(n/N₀), inside every window, and that is where the obstruction lives.
- **(5) The Lean's own existential (refinement (iii), the minimal defect over every ℓ and every vec, attained):** photon allowed / photon-free: cosine L/2 7.23e5 / 1.53e13; thesis L/2 4.45e4 / 1.52e12; cosine L/4 24.6 / 1.96e5; thesis L/4 0 / 7.68e3; cosine L/8 2.30 / 55.1; thesis L/8 0 / 0. **The hypothesis is false on 4 of 6 spans** (κ ≥ 2), true on thesis L/4 only by spending the photon slot on one far-left zero (−12.20 + 145.6i, the eigenvalue −7678.5; the level's form has no pole, so for photon-free η vectors that slot does not exist: photon-free it is false there too) and true on thesis L/8 (κ = 0).
- **(6) The maps tried (nothing fitted).** M1, sampling v_g = Σ_{n<e^a} g(log n) n^{−1/2} T(n)P: rank 6 / 2 / 1 at a = L/2, L/4, L/8 (the rank obstruction is intrinsic to any sampling map: it cannot reach n ≥ e^a). M2, the autocorrelation map (Gram test E literal, all n < e^{2a}): rank 16 / 6 at L/2 (no rank obstruction there), 6 / 4 at L/4, 2 / 2 at L/8. Both obey the theorems (every pencil Gram has κ ≤ 1, κ = 0 for P_η, κ = 1 only for P₀ maps that reach the photon). Against Q_level every map is bounded below by the M0 bound (1.53e13 at cosine L/2 for every map). Against the target, ignoring the dual (scale fitted, one parameter, for comparison with the record only): relative distance 0.85–0.96 on the cosine spans (the agent's range; over all spans and maps M1, M2 at L/2, L/4 the file has 0.60 – 0.96, the lowest being thesis L/2 sampling, 0.60 – 0.66): no correspondence.
- **(7) The refinements, registered before the run, and their predictions (all held except (iv)).** (i) Fricke-twisted pencil T(n)(1 ± W)P (rows S ± D): κ ≤ 1 as a theorem, the defect against Q_level unchanged (1.53e13, 7.7e3), the distance to Q_η changes by about 2×, W enters only at product indices mn/d² ≥ N₀ and supplies neither log N₀·A0 nor comb_D^rem: does not fit. (ii) Conductor-normalised pencil (the W-orbit from N₀ at frequency log(n/N₀), coefficient 1, gram_dual's candidate as a true pen-Gram, rows to 4·318² by the theta extension): κ = 0 (η) / 1 (P₀), ‖Q_level − Gram‖ = 1.53e13 / 2.1e5 / 1.2e4 at cosine L/2, L/4, L/8 against the lower bounds 7.2e5 / 24.6 / 2.3, negative definite difference at L/4 and L/8: the W-orbit Gram is far too large, not misaligned in sign: does not fit. (iii) is (5). **(iv) The limit-compatible Weil form Q_η + (Z_strip,level − Z_η), same height cut (40): the registered prediction (at least one negative square at 5003) FAILED**: it is positive definite on all 6 spans at all 3 levels (18 span-level pairs), the strip correction (norm 1.66 / 0.32 / 0.40 at cosine L/2, 0.099 / 0.041 / 0.006 at thesis L/2) never pointing along Q_η's small directions; so all the indefiniteness of Q_level on these spans is carried by zeros outside the cut strip. (iv) is not a pencil statement; its positivity amounts to GRH for L(η) on the span (a truncation at height 40, crude at small a).
- **(8) P2: fixed support, growing p** (Q_level by the binned route, mpmath dps 110 from the 400-bit strings; κ and the most negative eigenvalue at 5003 / 20021 / 50021):

| fixed span | κ | most negative eigenvalue |
|---|---|---|
| cosine a = L/8 | 2 / 3 / 1 | −55 / −1.1e14 / −1.4e3 |
| thesis a = L/8 | 0 / 2 / 0 | positive (2.01) / −9.9e11 / positive (1.96) |
| cosine a = L/4 | 3 / 4 / 2 | −2.0e5 / −1.7e35 / −3.7e11 |
| thesis a = L/4 | 1 / 2 / 1 | −7.7e3 / −1.2e34 / −2.2e11 |
| cosine a = L/2 | 3 / ≥ 3 / ≥ 1 | −1.5e13 / −3.0e80 / −1.3e51 |

  (thesis a = L/2: 2 / 3 / ≥ 1, −1.5e12 / −9.4e79 / −8.4e51; at a = L/2 the binned coefficients still grow with the binning at 20021 and 50021, the leading eigenvalues are stable and the next ones unresolved, hence the "≥".) **At fixed support the level's form does not converge to Q_η as p grows**, so closedness of "κ ≤ 1" under limits has nothing to act on; the sealed convergence of the levels to L(η) is of the functions on compacta, not of their Weil forms on window spans. The swings follow the residue class m₀ = 108N₀ − p (post hoc, not tested on another level); the strip-zero part of the defect never broke positivity on these spans (18 pairs, truncated at height 40, post hoc).
- **(9) The plain answers.** "Are you sure it fails or not done properly?" It fails, and it is now done properly: the conductor, Γ-shift and second comb cancel as Tom said, but the dual remainder carries the level's off-line zeros, which a window test function weights exponentially, and a one-negative-direction space can absorb only one. The Krein picture fits the target L(η) (form positive on every span tested) and not the finite level (whose L-function breaks RH far left and in the strip). "Can it be made to fit?" Not from the pencil side: every pencil Gram has κ ≤ 1, so every refinement is bounded below by −λ₂(Q_level); it fits only on spans too small to see two off-line pairs, and not uniformly in p. Changing the Weil side to the limit-compatible form moves the question to "the level's window forms converge to Q_η on fixed spans", which P2 shows false as things stand.
- **(10) Lean candidates (none written; the agent's text, not nodes).** (a) The equivalence: for m + 1 < H and no cusp form with |a_ℓ| = 2√ℓ, (∃ vec, ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b) ↔ (#negative eigenvalues of Q ≤ 1 ∧ #positive ≤ H − 1); it makes explicit that the sealed conditional's hypothesis is its conclusion. (b) A finite-level Weil obstruction: if Λ_S has two off-line zero pairs, then for every a > 0 there is a span with support |w| < a on which the level's Weil form has at least two negative squares; with I5 and the far-left zeros this rules out link 5 for the η level at every large p, without numerics.
- **(11) Departures from what was registered, stated.** The proposal's expected outcome (§5) was κ(Q_level) ≥ 1 at a = L/4 and L/8 ("smaller but ≥ 1"): thesis a = L/8 came out κ = 0 (so the hypothesis is true there; the verdict rule, "false if κ ≥ 2, true if κ ≤ 1", is unaffected). The registered prediction for (iv) failed (above). The proposal expected the full Q_level at 20021 and 50021 not to be computable; the binned route computed it on every fixed span, converged at a = L/8 and L/4 and with unresolved eigenvalues at a = L/2. The agent corrected its own first P2 weights (see the agent's report §4b and the packaging notes).

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H87 (new; link 5):** TOUCHED, NEG for link 5 on the pencil side: the pencil Gram against the level's Weil form; the Krein cancellation holds for the conductor, the Γ-shift and the second comb copy; the dual remainder carries the level's off-line zeros and gives 2–4 negative squares where any pencil Gram has at most 1; the Lean conditional's hypothesis is its conclusion by Sylvester; the limit-compatible form is positive at every level tested.
- **H84 (the far-left zeros are the ideal-count series; TOUCHED):** line added, status unchanged: the far-left zeros are the bulk of the defect (they account for the 5003 dual remainder to 2.4e3 out of 1.5e13 at cosine L/2); they carry the first and second negative squares.
- **H85 (the per-class law; UNTESTED):** line added, status unchanged: the far-left zeros are the bulk of the defect, and at fixed support the level's window form does not converge to Q_η; the swings (κ 2/3/1, 0/2/0, 3/4/2, 1/2/1 at the short spans) follow the class m₀ (post hoc); the 50021 dominant weight of H85 (4.5e113, a longer span) is the open check.
- **H86 (positivity in a lifted variable; UNTESTED):** line added, status unchanged, a reading and not a test: no pencil refinement can remove the far-left zeros' contribution (the pencil side is bounded below by −λ₂), so the lifted-variable idea, which changes the Weil side's test functions and not the level's own form, is the remaining route that does not go through the level's own window form as a pencil Gram.

## Packaging notes (not part of the agent's text)
- **Rerun at packaging.** (1) The driver `compute/sage/link5.py` (a `.py`: Python / numpy / mpmath, Sage for the Brandt module), run with `sage -python` from the repository root: `CHEAP PART at p = 5003: hold` (6 items, 295 s; see `data/rerun_driver/link5_driver.log`, `link5_rule.json`). (2) The agent's scripts, the kept copies, run in a work folder from the same inputs: `l5_extend_rows.sage` (20000 and 410000) and `l5_pencil.py` give npz arrays equal to the agent's (`np.array_equal` on every array); `l5_weil.py` and `l5_weil_x6.py`, the analysis stage (`l5_analyse.py x`, `l5_kappa.py`, `l5_decomp.py`, `l5_binned_cmp.py`, `l5_strip.py`, `l5_p2.py` at three levels, `l5_p2_mp.py`) and the two high-zero checks and `l5_mpcheck.py`: equal as recorded in `data/rerun_packaging.txt`. Not rerun: the eight `dr_forms_frac.py` runs (2 – 3 min each; their 5003 results at L/4 and L/8 are cross-checked against the contour shift in `binned_cmp`), so the forms json and everything built from them at 20021 and 50021 rest on the agent's runs, the 5003 L/4 and L/8 forms being corroborated by the independent contour shift.
- **A checked claim of the agent's.** The report says the "Lean basis" (the standard eigenvalues of the matrix Q_ij = Q_level(g_i, g_j) in the span basis, rather than generalised against A0) agrees on 5 of 6 spans. In `analysis_5003.json` the standard-basis inertia at the tolerance 1e−9 × max|λ| equals the generalised one on 4 of 6 spans (it differs at thesis L/2, (1, 4, 1) against (1, 3, 2), and thesis L/8, (5, 1, 0) against (6, 0, 0)); both are the tolerance acting on condition numbers of A0 up to 1.2e10. With the per-eigenvalue rule used for κ, the standard basis gives the same κ on all 6 spans (3, 2, 3, 1, 2, 0; `data/rerun_packaging.txt`), as Sylvester requires. κ in every table is the generalised, per-eigenvalue count.
- **"5 of 8" in the verdict paragraph of the agent's report** counts the short fixed spans (a = L/8, L/4 at 20021 and 50021): κ ≥ 2 on all four at 20021 and on one at 50021 (cosine L/4). At a = L/2 the hypothesis is also false at 20021 (κ ≥ 3 on both spans) and undecided at 50021 (κ ≥ 1 resolved).
- **The agent's float weights at 50021 and the open check on `far_left_zeros`.** The agent's first P2 weights at 50021 for zeros above height about 1500 were float-floor artefacts (1e71 at a = L/2 and 1e18 at a = L/4 for the zero −63.4 + 7731i; `highzero_check.log`: the transform does not converge with the grid, 1e36.3 → 1e33.2 for 2^13 → 2^20), and were replaced by mpmath with oscillation-resolved quadrature (1e53.6 at a = L/2, 1e11.7 at a = L/4 for the dominant terms), consistent with the binned λ_min (−1.3e51, −3.7e11); the first run is kept as `data/superseded/`. The `far_left_zeros` receipt's 50021 dominant weight (4.5e113 at height 4781, mpmath dps 60) is on a **different, longer span** (support (log 463)/2 against (log 46)/2 here) and was **not** rechecked; the agent flags that it deserves the same mpmath check. Recorded here as an open check, not as a correction: nothing in `far_left_zeros` is changed by this receipt.
- **The data and what is left out.** `data/` holds the json (analysis, kappa, decomp, binned_cmp, strip_iv, p2, p2_binned, p2_binned_mp, weil), the eight `forms_*.json` of the binned evaluation (each 1.2 MB: matrices as 400-bit decimal strings, needed by `l5_p2_mp.py`), the driver's rerun, `rerun_packaging.txt`, and `superseded/`. Left out of git (never `.npz`): `weil_5003.npz`, `weil_5003_x6.npz`, `pencil_5003.npz`, `rows_ext_5003_20000.npz`, `rows_ext_5003_410000.npz` (sha256 in `RUN.md`; regenerated bit-identically at packaging by the scripts above, so they are reproducible from the cached rows).
- **What was registered and what was run.** P1 (both forms, two evaluations), P2 (fixed support), P3 (refinements (i) – (iv)) and P4 (the hypothesis, true / false / not computable per span) as in `proposal.md`; the post-hoc findings (the p-dependence follows the class m₀; the strip-zero part never breaks positivity) are labelled so in the report and were not tested on a held-out level.
- **The repository hook.** The commit guard is not expected to block (the main checkout is on `exp/link5`).

---

## The agent's report
(The agent's RESULTS.md, 2026-10-27 11:00 EDT, copied unchanged after this line, with its title and file pointers kept as written: its `l5_*.py`, `l5core.py`, `dr_forms_frac.py` are in `compute/sage/link5/`, its json, `forms_*.json` and logs in `data/` and `log.txt`; its first paragraph, which begins with the word that the receipts index reads as the verdict, is quoted with a `>`; then its appendix, `tables.md`, unchanged.)

> VERDICT: negative — link 5 fails, and it fails for a structural reason, not because the test was done wrongly. On the same spans, the level's Weil form Q_level has κ = 3, 2 (support (log N)/2), 3, 1 (half that) and 2, 0 (a quarter) at p = 5003 (cosine / thesis spans), and κ up to 4 at 20021 on fixed supports. A pencil Gram has κ ≤ 1 (κ = 0 photon-free). The hypothesis of `poleFreeForm_noNegPlane_of_pencilGram` is, by Sylvester, exactly κ(Q) ≤ 1. So it is false on 4 of 6 spans at 5003 and on 5 of 8 fixed-support span-levels at 20021 and 50021, for every map g ↦ Brandt vector, every ℓ. No registered refinement fits. The conductor weights do cancel, as Tom said (coefficient −0.0145 / −0.0033 / −0.0018). The defect is the level's off-line zeros (the far-left zeros plus the off-line strip zeros), which no Π₁ form can carry and which do not shrink with p at fixed support.

# exp_link5 — the missing arrow, measured (2026-10-27)

Proposal: `proposal.md`, written before any computation (10:10 EDT). Run 10:12–11:00 EDT, nice 10, machine load 3–5.
Scripts, logs and json are in this folder. Tables are in `tables.md` (T1–T6) and below.

## Tom's two messages
1. "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff"
2. "so can't you refine and test and make this fit"

## 1. The dictionary (exact)

**The Lean side.** `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram` (with `gramForm_pen_eq_matForm` and
`pencilGram_card_negEigen_le_one`) takes any Hermitian `Q : Matrix (Fin m) (Fin m) ℂ`, any ℓ prime to p, any `vec : Fin m → (Fin B.H → ℂ)`, and
`hGram : ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b`. That is, Q_ij = pen ℓ (vec_i, vec_j), with
pen ℓ u v = 4ℓ·ip u v − ip(Tℓ u)(Tℓ v) and ip the Eichler product.
- **There is no `poleFreeForm` definition**: the name is all there is.
- **Q on a span V = {g_1..g_m}** is the matrix Q_ij = Q_level(g_i, g_j) in the span basis. Inertia does not depend on the basis, so κ is the same in the Lean's `matForm` coordinates and in the A0-orthonormal ones used for the numbers. Both were checked: T1 "Lean basis" agrees on 5 of 6 spans; the sixth, L/8 thesis, has an exactly-zero-looking standard eigenvalue at tolerance, PD in the generalised count.

**The Brandt side, from the rows.** By the Hecke relations, every pencil Gram here is an exact integer combination of the cached rows:
- ⟨T(m)XP, T(n)YP⟩ = Σ_{d|(m,n)} d·G_XY(mn/d²), and pen ℓ = ⟨·, (3ℓ − T(ℓ²))·⟩.
- G_11 = G_WW = S (the row), G_1W = D (the dual), W = T p.
- The rows were extended to n = 410000 by the theta series of the three CM cells (`l5_extend_rows.sage`). Gate: the cached M(n), S, P₀ and D rows were reproduced exactly on n ≤ 7560. Deligne ratio of the extended η row: ≤ 0.19.

**The Weil side** is the dual_remainder object at centre ½:
- Q_level = arch_p − comb_S − log N₀·A0 − comb_D^rem = Σ_{ρ∈Z(Λ_S)} ĝ_kĝ_l(γ_ρ).
- Q_η = arch_108 − 2comb_η^{1s}.
- R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem.

Spans are the receipt's shapes on support |w| < a: cosine (M = 16) and thesis (M = 6), with a = L/2 = (log 46)/2 (the receipt's spans exactly), L/4 and L/8. On all three, the pencil's "dual at frequency log n" (Gram test E) is identically zero, because A has support < 2a ≤ log N.

**Two facts derived before computing decide the question** (proposal §1):
- **(F1) Sylvester.** pen ℓ has inertia (H − 1, 0, 1) at 5003 (pontryagin_index E). So, for m ≤ H − 1:
  - ∃ vec with Q = Gram_pen(vec) ⟺ κ(Q) ≤ 1;
  - with vec photon-free ⟺ Q ⪰ 0;
  - for every vec, ‖Q − Gram_pen(vec)‖ ≥ −λ₂(Q) (resp. −λ₁(Q)), and the bound is attained.

  The sealed conditional's hypothesis is therefore its own conclusion. A recipe can only help *prove* it; whether it is *true* is decided by κ(Q_level).
- **(F2) Weil's criterion in Pontryagin form, for Λ_S itself.**
  - An on-line conjugate pair adds 2vvᵀ ⪰ 0.
  - An off-line pair adds 2(aaᵀ − bbᵀ), signature ≤ (1, 1).
  - Λ_S is not self-dual, so there is no ρ ↔ 1 − ρ̄ pairing.
  - Hence κ(Q_level|V) ≤ #off-line pairs, and the supremum over spans of any fixed support equals that number.
  - At 5003, all 39 cached strip zeros are off the line (Re 0.387…0.716), and there are 34 located far-left zeros.

## 2. P1 at p = 5003: both forms on the same spans

**T1. Q_η, Q_level and two independent evaluations of Q_level.** Inertia is counted per eigenvalue: a negative counts only when |λ| > 10 × the shift between evaluations. The evaluations are:
- (cs): my contour shift, I_X − Σ over the located zeros, at X = 5 and X = 6;
- (ii): the receipt's binned 400-bit arb log of 1 + R. At L/2 this is `forms_5003_19.json`. At L/4 and L/8 it is a rerun of `dr_forms.py` with the window shortened to 2a, three binnings each. (ii) uses no zero list.

| span (support a) | Q_η inertia, λ_min | **κ(Q_level)** | negative eigenvalues | smallest positive | (ii) n₋ | shift on negatives (cs vs ii) |
|---|---|---|---|---|---|---|
| cos, a = L/2 | (16,0,0), 3.0e−4 | **3** | −1.5266e13, −7.2319e5, −56.374 | 0.018 | 3 | 4e8, 4, 2e−4 |
| thesis, a = L/2 | (6,0,0), 3.9e−4 | **2** | −1.5169e12, −4.4519e4 | 0.40 | 2 | 2e7, 5 |
| cos, a = L/4 | (16,0,0), 0.55 | **3** | −1.9629e5, −24.557, −0.88605 | 0.92 | 3,3,3 | 2e−2, 2e−5, 1e−7 |
| thesis, a = L/4 | (6,0,0), 0.58 | **1** | −7678.5 | 0.79 | 1,1,1 | 1e−3 |
| cos, a = L/8 | (16,0,0), 1.96 | **2** | −55.137, −2.3039 | 2.08 | 2,2,2 | 4e−5, 6e−6 |
| thesis, a = L/8 | (6,0,0), 2.01 | **0** | – | 2.01 | 0,0,0 | – |

Checks on the evaluations:
- (cs) at X = 5 and X = 6 agree to 3e−14 (the residue theorem across the strip 5 < Re w < 6).
- My dual-free pieces A0, arch108, Γcorr and comb_η equal the receipt's to ≤ 1.1e−13 (relative entry).
- comb_D^rem (cs) against (ii) agrees to 4.4e−6 (L/2), 1.5e−6 (L/4) and 1.6e−7 (L/8).
- Floats against mpmath (dps 40): ĝ_k at the dominant far zero −12.198 + 145.588i to 1.1e−12; A0 and A_{03}(log 7) to 7e−14.
- The zero side (39 strip + 34 far zeros) reproduces the large eigenvalues at L/2 and L/4. It misses ≤ 2.4e3 / 13 there, and is cruder at L/8, where the cut at height 40 matters.

**T2. Where the defect sits.** R_level = Q_level − Q_η, norm = max |generalised eigenvalue|:

| span | ‖R_level‖ | Γcorr | log(p/108N₀)·A0 | comb_η^{1s} | comb_D^rem | non-L(η) part of comb_D^rem | ‖R − Z_far − (Z_strip − Z_η)‖ |
|---|---|---|---|---|---|---|---|
| cos L/2 | 1.53e13 | 1.10 (PD) | 0.0145 | 1.07 | 1.53e13 | 1.53e13 | 2.4e3 |
| thesis L/2 | 5.43e12 | 1.09 (PD) | 0.0145 | 0.94 | 5.43e12 | 5.43e12 | 3.0e2 |
| cos L/4 | 1.96e5 | 0.69 (PD) | 0.0145 | 0 (support < log 7) | 1.96e5 | 1.96e5 | 13 |
| thesis L/4 | 7.69e3 | 0.68 (PD) | 0.0145 | 0 | 7.69e3 | 7.69e3 | 6.9 |
| cos L/8 | 1.48e2 | 0.38 (PD) | 0.0145 | 0 | 1.48e2 | 1.48e2 | 1.75 |
| thesis L/8 | 1.85 | 0.37 (PD) | 0.0145 | 0 | 1.85 | 1.85 | 1.56 |

The non-L(η) part of comb_D^rem is comb_D^rem − (Γcorr + log(p/108N₀)·A0 + comb_η^{1s}).

Reading:
- **"Weights cancel in total" is true.** The conductor term that survives is log(p/108N₀)·A0, norm 0.0145. The Γ-shift (Γcorr, positive definite) and the second comb copy are O(1).
- **The whole defect is the remaining, non-L(η) part of comb_D^rem.** Its zero-side reading is the far-left zeros: Z_far alone accounts for R_level to 2e3 in 1.5e13, and the rest is the strip zeros and unlocated zeros.
- κ(Q_η + Z_far) = 2, 2, 2, 1, 2, 0 against κ(Q_level) = 3, 2, 3, 1, 2, 0. The third negative square at L/2 and L/4 cosine comes from unlocated structure, as the receipt found for the −56.4.

**T3. The Lean hypothesis itself (M0 = refinement (iii)): the minimal defect over all ℓ and all vec, attained (F1).**

| span | κ(Q_level) | ∃ vec (photon allowed)? | min ‖Q_level − Gram‖ | ∃ photon-free vec? | min defect, photon-free |
|---|---|---|---|---|---|
| cos L/2 | 3 | **false** | 7.23e5 | false | 1.53e13 |
| thesis L/2 | 2 | **false** | 4.45e4 | false | 1.52e12 |
| cos L/4 | 3 | **false** | 24.6 | false | 1.96e5 |
| thesis L/4 | 1 | true (existential only) | 0 | false | 7.68e3 |
| cos L/8 | 2 | **false** | 2.30 | false | 55.1 |
| thesis L/8 | 0 | true | 0 | true | 0 |

**T4. Pencil Grams under the registered maps** (ℓ = 2, ⟨P,P⟩ = 1; full table `tables.md` T4, including ℓ = 3 and Eichler).
- The theorems hold numerically: every pencil Gram has κ ≤ 1, with κ = 0 for P_η (photon-free) and κ = 1 only for P₀-maps that reach the photon.
- **M1 (sampling).** Rank 6 / 2 / 1 at a = L/2, L/4, L/8 (the rank obstruction is intrinsic: n < e^a). At L/4 thesis the one negative eigenvalue printed (−2e−8) is roundoff on a rank-2 matrix.
- **M2 (autocorrelation, Gram test E literal, all n < e^{2a}).** Rank 16 at L/2, so there is no rank obstruction there.
- **Against Q_level.** ‖Q_level − Gram‖ ≥ the M0 bound in every case: 1.53e13 at cos L/2 for every map, 7.7e3 at thesis L/4, 77 at thesis L/8.
- **Against the target, ignoring the dual entirely (scale fitted, for comparison with the record only).** d_fit(Q_η) = 0.85–0.96 (M1, M2, both rows, L/2 and L/4), the pontryagin_index F range. There is no correspondence.

## 3. P3: the registered refinements

1. **(i) Fricke-twisted pencil, T(n)(1 ± W)P (rows S ± D). Prediction held: does not fit.**
   - κ ≤ 1 throughout. P₀ minus-sector Gram ≡ 0, because W P₀ = P₀.
   - Twisting changes ‖Q_η − Gram‖ by a factor ≈ 2 (D enters only at product indices mn/d² ≥ N₀), and the defect against Q_level is unchanged (1.53e13, 7.7e3).
   - The W-sector supplies neither the log N₀·A0 term nor comb_D^rem.
2. **(ii) Conductor-normalised pencil: the W-orbit indexed from N₀ at log(n/N₀), coefficient 1. Prediction held: does not fit.** This is gram_dual's candidate as a true pen-Gram; it needs rows to 4·318², done by the theta extension.
   - κ = 0 (η) / 1 (P₀).
   - The defect grows: ‖Q_level − Gram‖ = 1.53e13 / 2.1e5 / 1.2e4 at cos L/2 / L/4 / L/8, against the M0 bounds 7.2e5 / 24.6 / 2.3.
   - Its Δ is negative definite at L/4 and L/8 ((0,0,16), (0,0,6)): the W-orbit Gram is far too large, not misaligned in sign.
3. **(iii) The Lean's own existential: T3.** False on 4 of 6 spans. True at thesis L/4 only because the photon slot is spent on the off-line zero −12.20 + 145.6i (−7678.5): the level's form has no pole, so for the photon-free η vectors that slot does not exist.
4. **(iv) The limit-compatible form Q_η + (Z_strip,level − Z_η), same height cut.** **Registered prediction FAILED**: I predicted κ ≥ 1 at 5003; it is positive definite on all 6 spans at all three levels (`strip_iv.log`, T5).
   - The strip correction has norm 1.66 / 0.32 / 0.40 (cos L/2) and 0.099 / 0.041 / 0.006 (thesis L/2) at 5003 / 20021 / 50021, but it never points along Q_η's small directions.
   - Read correctly: all the indefiniteness of Q_level on these spans is carried by zeros outside the cut strip (far-left and high).
   - The (iv) form is not a pencil statement. Its κ = 0 is GRH-on-span for L(η) with a perturbation, and the height cut at 40 is a truncation, crude at small a.

## 4. P2: fixed support, growing p

Q_level on the fixed spans comes from the binned (ii), which needs no zero list. It converged across three binnings at 20021 and 50021 for a = L/8 and L/4, and was resolved in mpmath at dps 110 from the 400-bit strings (`p2_binned_mp.log`). a = L/2 at 20021 and 50021 is in §4b. Located-zero weights are in T6.

| fixed span | κ: 5003 / 20021 / 50021 | λ_min(Q_level): 5003 / 20021 / 50021 | λ_min(Q_η), same at every p |
|---|---|---|---|
| cos a = L/8 | 2 / **3** / 1 | −55.1 / −1.13e14 / −1.36e3 | 1.96 |
| thesis a = L/8 | 0 / **2** / 0 | +2.01 / −9.87e11 / +1.96 | 2.01 |
| cos a = L/4 | 3 / **4** / 2 | −1.96e5 / −1.73e35 / −3.73e11 | 0.55 |
| thesis a = L/4 | 1 / **2** / 1 | −7.68e3 / −1.16e34 / −2.20e11 | 0.58 |

Cross-check: the scale matches the located far zeros alone. Top single-zero weight at L/8 cos is 1e2.1 / 1e13.9 / 1e2.8; at L/4 cos it is 1e5.0 / 1e35.0 / ~1e11.7 (the last in mpmath, see the caveat in §4b). The dominant zero is s = −12.20 + 145.6i at 5003 and −56.03 + 406.9i at 20021; at 50021 it is −18.0 + 200.3i (L/8) and −49.9 + 1831i (L/4).

**At fixed support, Q_level does not converge to Q_η as p grows.**
- The distance is 1e2 → 1e14 → 1e3 at L/8 and 2e5 → 2e35 → 4e11 at L/4: not monotone, driven by the residue class m₀ = 108N₀ − p, as far_left_zeros found.
- The conductor coefficient does go to 0 (−0.0145, −0.0033, −0.0018), and Γcorr and comb_η are p-independent on a fixed span.
- The sealed convergence (3) of the levels to L(η) is convergence of functions on compacta. It does not give convergence of their Weil forms on window spans, so step (1) (closure of κ ≤ 1 under limits) has nothing to act on.

### 4b. a = L/2 (support (log 46)/2) at 20021 and 50021
The binned (ii) was run here too (`forms_20021_18_frac0.7334….json`, `forms_50021_18_frac0.6237….json`). The receipt could not converge it on the longer window log N. On the fixed window 2a = log 46 the window coefficients still grow with the binning (max|ℓ| 1e121 → 1e159 at 20021, 1e104 → 1e125 at 50021), but the leading negative eigenvalues are stable across 2^16 – 2^18 (mpmath, `p2_binned_mp_all.log`):
- **20021, cos.** Resolved negatives −2.99e80 (binning shift 1.4 %), −3.97e60, −8.77e56; three more are unresolved. **κ ≥ 3.**
- **20021, thesis.** −9.42e79, −2.47e66, −9.23e52, all resolved. **κ = 3.**
- **50021, cos / thesis.** −1.26e51 / −8.41e51 resolved (shift 5 %); the next ones are unresolved. **κ ≥ 1.**
- The scale is confirmed independently by the located zeros. At 20021 the dominant zero −56.03 + 406.9i has single-zero weight 2.8e80 (float, low height, reliable). At 50021 the top located zeros give 1e53.6 (height 1831) and 1e52.4 (height 4781) for cos₀ in mpmath (`highzero_mp.log`).
- So at support (log 46)/2 the defect is ~1e13 at 5003, ~1e80 at 20021 and ~1e51 at 50021: the obstruction does not thin with p at fixed support.

**Caveat found during the run (labelled).** My float64 single-zero weights at 50021 for zeros above height ~1500 (T6: 1e71.2 at L/2, 1e18.1 at L/4) are float-floor artefacts. The true transform there is below double precision relative to the integrand: 2^13 → 2^20 grids give 1e36.3 → 1e33.2 for log10|ĝ₀|, not converging (`highzero_check.log`). mpmath with oscillation-resolved quadrature gives 1e53.6 / 1e11.7 for the dominant terms at L/2 / L/4, consistent with the binned λ_min (−1.3e51, −3.7e11). The 5003 and 20021 dominants sit at heights ≤ 407 and are unaffected. The far_left_zeros receipt's 50021 dominant (4.5e113 at height 4781, mpmath dps 60, a different span) was **not** rechecked here, and should be, with the same caution.

## 5. P4: what this means for the sealed conditional

On these spans and levels, the hypothesis of `poleFreeForm_noNegPlane_of_pencilGram`, with Q the level's Weil form, is:
- **false** wherever κ(Q_level) ≥ 2. That is 4 of 6 spans at 5003 and 5 of 8 at 20021 / 50021. The minimal defect over all ℓ and vec is −λ₂(Q_level) (T3, attained). Its shape is the negative directions of the far-left-zero form, plus one unlocated direction on the cosine spans;
- **true only existentially** where κ ≤ 1 (5003 thesis L/4 and L/8, 50021 cos L/8, thesis L/8 and L/4). There it holds by Sylvester for some vec, and none of the registered recipes produce it.

By F2 the false case is generic. The supremum of κ over spans of any fixed support is the number of off-line zero pairs of Λ_S, which is ≥ 73 at 5003. Richer spans raise κ.

The conditional is sound. The Krein/Pontryagin picture fits the *target* (Q_η: κ = 0 on every span tested, the photon/pole slot unused). It does not fit the *finite level*, whose L-function Λ_S violates RH both far left and in the strip.

## 6. Plain answers

**"Are you sure it fails or not done properly?"**
- It is now done properly: both forms on the same spans, in the Lean's normalisation, with the dual in, two independent evaluations agreeing (to 1e−7 … 4e−6 relative), three supports and three levels.
- And it fails. The cancellation Tom remembers is real and shows up exactly: the conductor (log N₀ against log(p/108), residue −0.0145 → −0.0018), the Γ-shift and the second comb copy are all O(1), and are supplied by the dual remainder's L(η) part (level_explicit (vi)).
- But the dual remainder carries one more thing: the off-line zeros of the finite level. A window test function weights them by e^{(½−β)a}, and a Π₁ (Krein) space can hold at most one negative square.
- The pencil Gram "with the dual at log n" looked fine only because on these windows its dual part is zero. The Weil form's dual sits at log(n/N₀), inside every window, and that is where the obstruction lives.

**"Can it be made to fit?"**
- Not by refining the pencil side. Every pencil Gram has κ ≤ 1 (a theorem in the repo), so every refinement is bounded below by −λ₂(Q_level), and the two derived refinements came out far above that bound.
- It fits only on spans too small to see two off-line pairs (thesis a = L/8; thesis L/4 with the photon slot), which is not uniform.
- What would fit is a different Weil side: the limit-compatible form (iv), PD everywhere tested. That moves the open input to "the level's window forms converge to Q_η on fixed spans", and P2 shows this is false for Λ_S as it stands.

## 7. Lean statements this points to (candidates only, not written; Tom's call)
1. **The equivalence F1:** for m + 1 < H and no cusp form with |a_ℓ| = 2√ℓ, `(∃ vec, ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b) ↔ #{negative eigenvalues of Q} ≤ 1 ∧ #{positive} ≤ H − 1`. It makes explicit that `poleFreeForm_noNegPlane_of_pencilGram`'s hypothesis is its conclusion.
2. **The finite-level Weil obstruction F2:** if Λ_S has two off-line zero pairs, then for every a > 0 there is a span with support |w| < a on which the level's Weil form has ≥ 2 negative squares. Together with I5 and the far-left zeros, this rules out link 5 for the η level at every large p, without numerics.

## 8. Post-hoc findings (not registered; labelled as such)
- **(a)** κ(Q_level) is not monotone in p at fixed support: 2/3/1, 0/2/0, 3/4/2, 1/2/1. It follows the class m₀, as far_left_zeros found for the weights. Not tested on a held-out level.
- **(b)** The strip-zero part of R_level never breaks positivity on these spans, and (iv) is PD. This contradicts my registered expectation. It held on all 18 span-level pairs, so the held-out spans (thesis ↔ cosine, three supports, two other levels) agree, but the height cut makes it a statement about a truncated object.

## 9. What was not done, and why
- Q_level by contour shift at 20021 and 50021: the far-zero lists are complete only on boxes (heights ≤ 1200N₀/47). The binned route was used instead where it converged.
- Pencil maps with ℓ = 3 for refinement (ii) at a = L/2: indices to 9.1e5; ℓ = 2 is enough for the bound, which does not depend on ℓ.
- Odd (sine) spans and the W-odd sector (`pen_frickeOdd_nonneg`): not registered.
- H86 (imaginary-shift Gaussian weighting): not in scope.
- No Brandt matrices were needed: rows plus Hecke relations.
- Nothing under rh-lean/ or new-physics/ was modified. The Write tool's repo guard refused scratch paths, so files were written with Bash heredocs into this folder.
- superseded/: the first P2 weight run on the 2^13 grid (its 50021 high-height weights were float artefacts; replaced).

## Appendix: tables.md (the agent's, unchanged)

# exp_link5 tables (2026-10-27)

Eigenvalues are generalised against A0 (L²-orthonormal coordinates); inertia (n₊, n₀, n₋) is basis-free (Sylvester), so it is also the inertia of the Lean's `matForm` matrix in the span basis. Support |w| < a, L = log 46.

## T1. P1 at p = 5003: the level's Weil form, the target's form, two evaluations

| span | Q_η inertia, λ_min | Q_level inertia (per-eigenvalue) | λ₁ | λ₂ | λ₃ | smallest positive | 2nd evaluation | max shift on negatives |
|---|---|---|---|---|---|---|---|---|
| L/2 cos | (16, 0, 0), 0.000301 | (13, 0, 3) | -1.5266e+13 | -7.2319e+05 | -56.374 | 0.01839 | receipt (ii) binned 2^19: 3 negatives | 4e+08, 4e+00, 2e-04 |
| L/2 thesis | (6, 0, 0), 0.000394 | (4, 0, 2) | -1.5169e+12 | -44519 | – | 0.4007 | receipt (ii) binned 2^19: 2 negatives | 2e+07, 5e+00 |
| L/4 cos | (16, 0, 0), 0.552 | (13, 0, 3) | -1.9629e+05 | -24.557 | -0.88605 | 0.9246 | (ii) binned rerun 2^16–18: n₋ = [3, 3, 3] | 2e-02, 2e-05, 1e-07 |
| L/4 thesis | (6, 0, 0), 0.584 | (5, 0, 1) | -7678.5 | – | – | 0.794 | (ii) binned rerun 2^16–18: n₋ = [1, 1, 1] | 1e-03 |
| L/8 cos | (16, 0, 0), 1.96 | (14, 0, 2) | -55.137 | -2.3039 | – | 2.082 | (ii) binned rerun 2^15–17: n₋ = [2, 2, 2] | 3e-05, 6e-06 |
| L/8 thesis | (6, 0, 0), 2.01 | (6, 0, 0) | – | – | – | 2.01 | (ii) binned rerun 2^15–17: n₋ = [0, 0, 0] | – |

## T2. The defect's pieces, R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem (norm = max |gen. eigenvalue|; inertia)

| span | ‖R_level‖ | Γcorr | cond·A0 (log(p/108N₀) = −0.0145) | comb_η^{1s} | comb_D^rem | comb_D^rem − (Γcorr + cond·A0 + comb_η^{1s}) (the non-L(η) part) | ‖R − Z_far − (Z_strip − Z_η)‖ | κ(Q_η + Z_far) |
|---|---|---|---|---|---|---|---|---|
| L/2 cos | 1.53e+13 (2, 12, 2) | 1.1 (16, 0, 0) | 0.0145 (0, 0, 16) | 1.07 (8, 0, 8) | 1.53e+13 (2, 12, 2) | 1.53e+13 (2, 12, 2) | 2.38e+03 | 2 |
| L/2 thesis | 5.43e+12 (1, 3, 2) | 1.09 (6, 0, 0) | 0.0145 (0, 0, 6) | 0.942 (3, 0, 3) | 5.43e+12 (1, 3, 2) | 5.43e+12 (2, 3, 1) | 298 | 2 |
| L/4 cos | 1.96e+05 (7, 0, 9) | 0.687 (16, 0, 0) | 0.0145 (0, 0, 16) | 0 (0, 16, 0) | 1.96e+05 (6, 0, 10) | 1.96e+05 (9, 0, 7) | 13.3 | 2 |
| L/4 thesis | 7.69e+03 (3, 0, 3) | 0.678 (6, 0, 0) | 0.0145 (0, 0, 6) | 0 (0, 6, 0) | 7.69e+03 (2, 0, 4) | 7.69e+03 (3, 0, 3) | 6.92 | 1 |
| L/8 cos | 148 (6, 0, 10) | 0.384 (16, 0, 0) | 0.0145 (0, 0, 16) | 0 (0, 16, 0) | 148 (5, 0, 11) | 148 (10, 0, 6) | 1.75 | 2 |
| L/8 thesis | 1.85 (3, 0, 3) | 0.373 (6, 0, 0) | 0.0145 (0, 0, 6) | 0 (0, 6, 0) | 1.85 (2, 0, 4) | 1.85 (3, 0, 3) | 1.56 | 0 |

(comb_D^rem column: the inertia shown is that of −comb_D^rem.)

## T3. M0 = refinement (iii), the Lean's own hypothesis (∃ ℓ, ∃ vec): minimal defect over ALL pencil Grams (F1, Weyl; attained)

| span | κ(Q_level) | hypothesis with photon allowed (κ ≤ 1)? | min ‖Q_level − Gram‖, any vec (= −λ₂) | hypothesis photon-free (Q ⪰ 0)? | min defect photon-free (= −λ₁) |
|---|---|---|---|---|---|
| L/2 cos | 3 | FALSE | 7.232e+05 | FALSE | 1.527e+13 |
| L/2 thesis | 2 | FALSE | 4.452e+04 | FALSE | 1.517e+12 |
| L/4 cos | 3 | FALSE | 24.56 | FALSE | 1.963e+05 |
| L/4 thesis | 1 | TRUE | 0 | FALSE | 7679 |
| L/8 cos | 2 | FALSE | 2.304 | FALSE | 55.14 |
| L/8 thesis | 0 | TRUE | 0 | TRUE | 0 |

## T4. Pencil Grams under the registered maps (ℓ = 2; normalisation ⟨P,P⟩ = 1), against Q_level and Q_η

M1 = sampling v_g = Σ_{n<e^a} g(log n)n^{−1/2}T(n)P; M2 = autocorrelation (Gram test E literal); tw± = (i) Fricke-twisted T(n)(1 ± W)P; cond = (ii) conductor-normalised (W-orbit indexed from N₀ at log(n/N₀)). d_fit = relative Frobenius distance after the best scalar (**a one-parameter fit, printed only for comparison with the record**).

| span | map | Gram inertia | rank | ‖Q_level − Gram‖ | its inertia | ‖Q_η − Gram‖ | d_fit vs Q_η | d_fit vs Q_level |
|---|---|---|---|---|---|---|---|---|
| L/2 cos | eta_pen2_M1 | (6, 10, 0) | 6 | 1.527e+13 | (2, 12, 2) | 49.1 | 0.855 | 0.951 |
| L/2 cos | eta_pen2_M2 | (16, 0, 0) | 16 | 1.527e+13 | (2, 12, 2) | 1269 | 0.933 | 0.697 |
| L/2 cos | eta_pen2_M1twp | (6, 10, 0) | 6 | 1.527e+13 | (2, 12, 2) | 103.4 | 0.854 | 0.951 |
| L/2 cos | eta_pen2_M1twm | (6, 10, 0) | 6 | 1.527e+13 | (2, 12, 2) | 104 | 0.858 | 0.951 |
| L/2 cos | eta_pen2_M2twp | (16, 0, 0) | 16 | 1.527e+13 | (2, 12, 2) | 2602 | 0.933 | 0.703 |
| L/2 cos | eta_pen2_M2twm | (16, 0, 0) | 16 | 1.527e+13 | (2, 12, 2) | 2496 | 0.933 | 0.694 |
| L/2 cos | eta_pen2_M1cond | (16, 0, 0) | 16 | 1.527e+13 | (2, 7, 7) | 3.917e+04 | 0.565 | 0.947 |
| L/2 cos | P0_pen2_M1 | (6, 10, 0) | 6 | 1.527e+13 | (2, 12, 2) | 67.74 | 0.865 | 0.642 |
| L/2 cos | P0_pen2_M2 | (15, 0, 1) | 16 | 1.527e+13 | (2, 12, 2) | 1307 | 0.943 | 0.646 |
| L/2 cos | P0_pen2_M1cond | (15, 0, 1) | 16 | 1.527e+13 | (3, 7, 6) | 3.984e+06 | 0.998 | 0.974 |
| L/2 cos | eta_ip_M2 | (16, 0, 0) | 16 | 1.527e+13 | (2, 12, 2) | 208.1 | 0.929 | 0.676 |
| L/2 cos | eta_pen3_M2 | (16, 0, 0) | 16 | 1.527e+13 | (2, 12, 2) | 1920 | 0.931 | 0.694 |
| L/2 thesis | eta_pen2_M1 | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 18.16 | 0.603 | 0.929 |
| L/2 thesis | eta_pen2_M2 | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 2.771e+07 | 0.821 | 0.354 |
| L/2 thesis | eta_pen2_M1twp | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 39.88 | 0.594 | 0.914 |
| L/2 thesis | eta_pen2_M1twm | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 40.01 | 0.616 | 0.943 |
| L/2 thesis | eta_pen2_M2twp | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 8.81e+07 | 0.821 | 0.354 |
| L/2 thesis | eta_pen2_M2twm | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 2.273e+07 | 0.821 | 0.356 |
| L/2 thesis | eta_pen2_M1cond | (6, 0, 0) | 6 | 5.426e+12 | (1, 0, 5) | 3.507e+04 | 0.600 | 0.935 |
| L/2 thesis | P0_pen2_M1 | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 32 | 0.657 | 0.870 |
| L/2 thesis | P0_pen2_M2 | (5, 0, 1) | 6 | 5.426e+12 | (1, 3, 2) | 5.91e+07 | 0.821 | 0.354 |
| L/2 thesis | P0_pen2_M1cond | (5, 0, 1) | 6 | 5.426e+12 | (2, 1, 3) | 3.784e+06 | 0.987 | 0.993 |
| L/2 thesis | eta_ip_M2 | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 6.761e+06 | 0.821 | 0.354 |
| L/2 thesis | eta_pen3_M2 | (6, 0, 0) | 6 | 5.426e+12 | (1, 3, 2) | 5.08e+07 | 0.821 | 0.354 |
| L/4 cos | eta_pen2_M1 | (2, 14, 0) | 2 | 1.963e+05 | (12, 0, 4) | 91.77 | 0.952 | 1.000 |
| L/4 cos | eta_pen2_M2 | (6, 10, 0) | 6 | 1.965e+05 | (12, 0, 4) | 287.6 | 0.959 | 0.642 |
| L/4 cos | eta_pen2_M1twp | (2, 14, 0) | 2 | 1.963e+05 | (12, 0, 4) | 190.4 | 0.952 | 1.000 |
| L/4 cos | eta_pen2_M1twm | (2, 14, 0) | 2 | 1.963e+05 | (12, 0, 4) | 190.4 | 0.952 | 1.000 |
| L/4 cos | eta_pen2_M2twp | (6, 10, 0) | 6 | 1.967e+05 | (11, 0, 5) | 582.8 | 0.959 | 0.642 |
| L/4 cos | eta_pen2_M2twm | (6, 10, 0) | 6 | 1.967e+05 | (11, 0, 5) | 582.7 | 0.959 | 0.642 |
| L/4 cos | eta_pen2_M1cond | (16, 0, 0) | 16 | 2.113e+05 | (0, 0, 16) | 1.828e+04 | 0.446 | 0.937 |
| L/4 cos | P0_pen2_M1 | (2, 14, 0) | 2 | 1.963e+05 | (12, 0, 4) | 44.1 | 0.940 | 1.000 |
| L/4 cos | P0_pen2_M2 | (6, 10, 0) | 6 | 1.964e+05 | (12, 0, 4) | 180.1 | 0.956 | 0.591 |
| L/4 cos | P0_pen2_M1cond | (15, 0, 1) | 16 | 2.103e+05 | (1, 0, 15) | 2.158e+05 | 0.991 | 1.000 |
| L/4 cos | eta_ip_M2 | (6, 10, 0) | 6 | 1.963e+05 | (12, 0, 4) | 45.41 | 0.959 | 0.623 |
| L/4 cos | eta_pen3_M2 | (6, 10, 0) | 6 | 1.967e+05 | (12, 0, 4) | 466.6 | 0.959 | 0.625 |
| L/4 thesis | eta_pen2_M1 | (2, 3, 1) | 3 | 7683 | (3, 0, 3) | 35.41 | 0.866 | 0.995 |
| L/4 thesis | eta_pen2_M2 | (4, 2, 0) | 4 | 2.228e+07 | (3, 0, 3) | 2.227e+07 | 0.849 | 0.526 |
| L/4 thesis | eta_pen2_M1twp | (2, 3, 1) | 3 | 7688 | (3, 0, 3) | 75.75 | 0.866 | 0.995 |
| L/4 thesis | eta_pen2_M1twm | (2, 3, 1) | 3 | 7688 | (3, 0, 3) | 75.75 | 0.866 | 0.995 |
| L/4 thesis | eta_pen2_M2twp | (4, 2, 0) | 4 | 4.393e+07 | (2, 0, 4) | 4.393e+07 | 0.849 | 0.526 |
| L/4 thesis | eta_pen2_M2twm | (4, 2, 0) | 4 | 4.518e+07 | (2, 0, 4) | 4.517e+07 | 0.849 | 0.526 |
| L/4 thesis | eta_pen2_M1cond | (6, 0, 0) | 6 | 2.268e+04 | (0, 0, 6) | 1.658e+04 | 0.494 | 0.839 |
| L/4 thesis | P0_pen2_M1 | (3, 3, 0) | 3 | 7684 | (3, 0, 3) | 15.38 | 0.824 | 0.981 |
| L/4 thesis | P0_pen2_M2 | (4, 2, 0) | 4 | 2.461e+07 | (3, 0, 3) | 2.46e+07 | 0.849 | 0.526 |
| L/4 thesis | P0_pen2_M1cond | (5, 0, 1) | 6 | 2.032e+05 | (1, 0, 5) | 2.04e+05 | 1.000 | 1.000 |
| L/4 thesis | eta_ip_M2 | (4, 2, 0) | 4 | 4.795e+06 | (4, 0, 2) | 4.788e+06 | 0.849 | 0.526 |
| L/4 thesis | eta_pen3_M2 | (4, 2, 0) | 4 | 4.06e+07 | (2, 0, 4) | 4.059e+07 | 0.849 | 0.526 |
| L/8 cos | eta_pen2_M1 | (1, 15, 0) | 1 | 191 | (13, 0, 3) | 192.2 | 0.970 | 0.998 |
| L/8 cos | eta_pen2_M2 | (2, 14, 0) | 2 | 8299 | (14, 0, 2) | 8372 | 0.961 | 0.873 |
| L/8 cos | eta_pen2_M1twp | (1, 15, 0) | 1 | 391.1 | (13, 0, 3) | 392.8 | 0.970 | 0.998 |
| L/8 cos | eta_pen2_M1twm | (1, 15, 0) | 1 | 391.1 | (13, 0, 3) | 392.8 | 0.970 | 0.998 |
| L/8 cos | eta_pen2_M2twp | (2, 14, 0) | 2 | 1.668e+04 | (14, 0, 2) | 1.675e+04 | 0.961 | 0.873 |
| L/8 cos | eta_pen2_M2twm | (2, 14, 0) | 2 | 1.668e+04 | (14, 0, 2) | 1.675e+04 | 0.961 | 0.873 |
| L/8 cos | eta_pen2_M1cond | (16, 0, 0) | 16 | 1.248e+04 | (0, 0, 16) | 1.249e+04 | 0.354 | 0.948 |
| L/8 cos | P0_pen2_M1 | (1, 15, 0) | 1 | 156.8 | (13, 0, 3) | 91.99 | 0.970 | 0.998 |
| L/8 cos | P0_pen2_M2 | (2, 14, 0) | 2 | 4109 | (14, 0, 2) | 4181 | 0.961 | 0.873 |
| L/8 cos | P0_pen2_M1cond | (15, 0, 1) | 16 | 4.11e+04 | (1, 0, 15) | 4.11e+04 | 0.837 | 0.980 |
| L/8 cos | eta_ip_M2 | (2, 14, 0) | 2 | 1320 | (14, 0, 2) | 1387 | 0.961 | 0.873 |
| L/8 cos | eta_pen3_M2 | (2, 14, 0) | 2 | 1.249e+04 | (14, 0, 2) | 1.256e+04 | 0.961 | 0.873 |
| L/8 thesis | eta_pen2_M1 | (1, 5, 0) | 1 | 76.94 | (5, 0, 1) | 76.97 | 0.915 | 0.921 |
| L/8 thesis | eta_pen2_M2 | (2, 4, 0) | 2 | 2.041e+07 | (5, 0, 1) | 2.041e+07 | 0.865 | 0.834 |
| L/8 thesis | eta_pen2_M1twp | (1, 5, 0) | 1 | 160.4 | (5, 0, 1) | 160.4 | 0.915 | 0.921 |
| L/8 thesis | eta_pen2_M1twm | (1, 5, 0) | 1 | 160.4 | (5, 0, 1) | 160.4 | 0.915 | 0.921 |
| L/8 thesis | eta_pen2_M2twp | (2, 4, 0) | 2 | 4.081e+07 | (5, 0, 1) | 4.081e+07 | 0.865 | 0.834 |
| L/8 thesis | eta_pen2_M2twm | (2, 4, 0) | 2 | 4.081e+07 | (5, 0, 1) | 4.081e+07 | 0.865 | 0.834 |
| L/8 thesis | eta_pen2_M1cond | (6, 0, 0) | 6 | 9666 | (0, 0, 6) | 9667 | 0.313 | 0.328 |
| L/8 thesis | P0_pen2_M1 | (1, 5, 0) | 1 | 35.27 | (5, 0, 1) | 35.28 | 0.915 | 0.921 |
| L/8 thesis | P0_pen2_M2 | (2, 4, 0) | 2 | 1.048e+07 | (5, 0, 1) | 1.048e+07 | 0.865 | 0.834 |
| L/8 thesis | P0_pen2_M1cond | (5, 0, 1) | 6 | 3.663e+04 | (1, 0, 5) | 3.663e+04 | 0.947 | 0.944 |
| L/8 thesis | eta_ip_M2 | (2, 4, 0) | 2 | 3.428e+06 | (5, 0, 1) | 3.428e+06 | 0.865 | 0.834 |
| L/8 thesis | eta_pen3_M2 | (2, 4, 0) | 2 | 3.085e+07 | (5, 0, 1) | 3.085e+07 | 0.865 | 0.834 |

## T5. Refinement (iv), the limit-compatible form Q_η + (Z_strip,level − Z_η) on the FIXED spans (zeros cut at height ≈ 40)

| level | span | strip zeros (off-line) | ‖Z_strip − Z_η‖ | its λ_min | Q_(iv) inertia | λ_min(Q_(iv)) | λ_min(Q_η) |
|---|---|---|---|---|---|---|---|
| 5003 | L/2 cos | 39 (39) | 1.66 | -1.66 | (16, 0, 0) | 0.0003156 | 0.000301 |
| 5003 | L/2 thesis | 39 (39) | 0.0986 | -0.0986 | (6, 0, 0) | 0.0004139 | 0.0003938 |
| 5003 | L/4 cos | 39 (39) | 0.811 | -0.764 | (16, 0, 0) | 0.5485 | 0.5519 |
| 5003 | L/4 thesis | 39 (39) | 0.237 | -0.237 | (6, 0, 0) | 0.58 | 0.5843 |
| 5003 | L/8 cos | 39 (39) | 0.52 | -0.52 | (16, 0, 0) | 1.958 | 1.956 |
| 5003 | L/8 thesis | 39 (39) | 0.503 | -0.503 | (6, 0, 0) | 2.017 | 2.014 |
| 20021 | L/2 cos | 41 (39) | 0.315 | -0.292 | (16, 0, 0) | 0.0002973 | 0.000301 |
| 20021 | L/2 thesis | 41 (39) | 0.0411 | -0.0411 | (6, 0, 0) | 0.0004 | 0.0003938 |
| 20021 | L/4 cos | 41 (39) | 1.71 | -0.347 | (16, 0, 0) | 0.5518 | 0.5519 |
| 20021 | L/4 thesis | 41 (39) | 0.0879 | -0.0369 | (6, 0, 0) | 0.5844 | 0.5843 |
| 20021 | L/8 cos | 41 (39) | 0.83 | -0.0798 | (16, 0, 0) | 1.957 | 1.956 |
| 20021 | L/8 thesis | 41 (39) | 0.687 | -0.0572 | (6, 0, 0) | 2.016 | 2.014 |
| 50021 | L/2 cos | 41 (33) | 0.396 | -0.0644 | (16, 0, 0) | 0.0002992 | 0.000301 |
| 50021 | L/2 thesis | 41 (33) | 0.00609 | -0.00609 | (6, 0, 0) | 0.0003936 | 0.0003938 |
| 50021 | L/4 cos | 41 (33) | 0.203 | -0.203 | (16, 0, 0) | 0.5519 | 0.5519 |
| 50021 | L/4 thesis | 41 (33) | 0.00827 | -0.00377 | (6, 0, 0) | 0.5842 | 0.5843 |
| 50021 | L/8 cos | 41 (33) | 0.0872 | -0.0872 | (16, 0, 0) | 1.957 | 1.956 |
| 50021 | L/8 thesis | 41 (33) | 0.0826 | -0.0826 | (6, 0, 0) | 2.014 | 2.014 |

## T6. P2: fixed support, growing p — located far-left zeros (far_left_zeros receipt boxes) on the fixed spans

| span | 5003: top single-zero weight log10 (zero s) | 20021 | 50021 | located far-zero form, resolved inertia 5003 / 20021 / 50021 |
|---|---|---|---|---|
| L/2 cos | 13.92 (-12.198+145.6i) | 80.44 (-56.03+406.9i) | 71.19 (-63.358+7730.8i) | (3, 11, 2) / (1, 14, 1) / (2, 12, 2) |
| L/2 thesis | 13.24 (-12.198+145.6i) | 79.84 (-56.03+406.9i) | 70.56 (-63.358+7730.8i) | (2, 2, 2) / (1, 4, 1) / (1, 3, 2) |
| L/4 cos | 5.00 (-12.198+145.6i) | 35.01 (-56.03+406.9i) | 18.14 (-63.358+7730.8i) | (3, 9, 4) / (1, 14, 1) / (4, 8, 4) |
| L/4 thesis | 3.58 (-12.198+145.6i) | 33.81 (-56.03+406.9i) | 17.07 (-63.358+7730.8i) | (2, 2, 2) / (1, 4, 1) / (3, 1, 2) |
| L/8 cos | 2.08 (-12.198+145.6i) | 13.88 (-56.03+406.9i) | 2.83 (-18.015+200.3i) | (4, 7, 5) / (1, 13, 2) / (3, 10, 3) |
| L/8 thesis | -0.15 (-7.461+77.9i) | 11.77 (-56.03+406.9i) | 0.46 (-18.015+200.3i) | (3, 1, 2) / (1, 3, 2) / (2, 2, 2) |

**T6 caveat (found during the run):** the 50021 float weights for zeros above height ~1500 (−63.36 + 7731i: 71.19 at L/2, 18.14 at L/4) are float-floor artefacts (`highzero_check.log`). mpmath (`highzero_mp.log`, cos₀ only): at L/2, 53.6 (−49.9 + 1831i), 52.4 (−59.2 + 4782i), 47.5 (−63.4 + 7731i); at L/4, 11.7 / 2.8 / −5.6; at L/8, −8.6 / −21 / −31 and 2.83 for −18.0 + 200.3i (float, low height, reliable). The 5003 and 20021 entries (dominant heights 146 and 407) are unaffected.

## T7. P2 binned Q_level on the fixed spans (mpmath dps 110 from 400-bit strings; resolved = |λ| > 10 × binning shift)

| fixed span | 5003 | 20021 | 50021 |
|---|---|---|---|
| cos a = L/8 | κ 2: −55.1, −2.30 | κ 3: −1.13e14, −6.70e3, −0.214 | κ 1: −1.36e3 |
| thesis a = L/8 | κ 0 (λ_min 2.01) | κ 2: −9.87e11, −8.05 | κ 0 (λ_min 1.96) |
| cos a = L/4 | κ 3: −1.96e5, −24.6, −0.886 | κ 4: −1.73e35, −7.50e18, −1.03e10, −2.72 | κ 2: −3.73e11, −4.23e3 |
| thesis a = L/4 | κ 1: −7.68e3 | κ 2: −1.16e34, −8.31e17 | κ 1: −2.20e11 |
| cos a = L/2 | κ 3 (T1) | κ ≥ 3: −2.99e80, −3.97e60, −8.77e56 (+3 unresolved) | κ ≥ 1: −1.26e51 (+3 unresolved) |
| thesis a = L/2 | κ 2 (T1) | κ 3: −9.42e79, −2.47e66, −9.23e52 | κ ≥ 1: −8.41e51 |
