> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Audit of the negative result `dual_remainder` (2026-10-25), done 2026-10-26

Scope: read-only on rh-lean and new-physics. Files in this folder: `check_D.py` (D's phase, the Lean threshold), `check_forms.py`
(the spectra recomputed independently, ĝ at the far zeros by tanh-sinh), `check_gauss.py` (a far zero checked as a root of 1 + R, and
Gaussian test functions), `check_centre1.py` (the strip-zero form at centre ½ and at the Lean centre 1), `check_R_real.py` (the signs of
D(n)/D(N₀) and 1 + R on the real axis). Each `*.out` file holds what its script printed. Abbreviations: LP = `LIVE_PROOF.md`;
RCPT = `compute/receipts/2026-10-25_dual_remainder/`; LE = `intake/raw/research/sage_2026-10-24/level_explicit/RESULTS.md`;
BB = `intake/raw/brandt_bridge/BrandtBridge/`.

## A. Was the hypothesis tested the hypothesis the map states?

The map's statement (LP:2706–2710, restated at LP:2771–2775): "the dual side's contribution to the η level's own explicit formula is
exactly the conductor shift `log p → log|D|` plus a remainder that stays positive on every window, uniformly in the level."
The proposal's test (RCPT/proposal.md §1, §5): `R_level := Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem ⪰ 0`, with
κ(Q_level) = 0. The windows are the joint_weil spans, support |w| < (log N)/2, N = p//108.

Where the two differ, and why none of the differences matters:
1. **Which object is "the remainder".** The map's remainder is the dual's own non-conductor part, comb_D^rem, which enters the zero
   side as `−comb_D^rem`. The proposal's R_level is that part minus what L(η)'s formula needs: the Γ-shift, the second comb copy and
   the O(108/p) conductor mismatch (LE §C reading 3). This makes no difference to the verdict. On the cosine span comb_D^rem has
   eigenvalues from −4.19e12 to +1.53e13 (RCPT/analyse_5003_19.txt, row "comb_D^rem (ii)"). So neither comb_D^rem nor −comb_D^rem is
   semidefinite, nor is R_level, nor is Q_level. Every reading of "remainder" and every choice of sign fails at the scale of 1e12.
2. **The direction of use.** Suppose the hypothesis held, R_level ⪰ 0. Then Q_level ⪰ Q_η: L(η)'s form would bound the level's form
   from below. That is the wrong direction for deducing GRH from the level. The useful shape is "Q_level ⪰ 0 by a level mechanism and
   R_level ⪯ 0", and it needs Q_level ⪰ 0, which is measured false (κ = 3 cosine, 2 thesis). So the map's sentence was never a
   sufficient connection, and the sentence with the other sign is refuted by the same matrices.
3. **Conductor.** "Exactly the conductor shift" holds only up to log(p/108N₀) = −0.0145 / −0.0033 / −0.0018 (LE dual table). That
   term is O(1) and plays no part in the verdict.
4. **Windows and uniformity.** One level (p = 5003, N = 46) on both spans suffices against "every window, uniformly in the level".

Verdict on A: the test is a faithful rendering of the map's sentence. The map's sentence itself was ill-posed on windows from the
moment the far-left zeros were found (LE (vii), LP:2415). LE §D already says that comb_D^rem on windows "is dominated by the zeros of
Λ_S far left". The proposal's own a priori expectation (proposal.md §5, last paragraph) predicted NEG for exactly this reason.

## B. Do the far-left zeros belong in the window form?

- **They are in the Lean form.** `zerosIn L a b T` is the finite zero set of Λ_S in the rectangle `[a,b] × [−T,T]`
  (BB/LevelExplicit.lean:75–83). `exists_level_explicit_formula` and `…_unconditional` take `a ≤ Aleft L` (BB/LeftEdge.lean:231, 246).
  `Aleft` is a `Classical.choose` of `exists_A_le` (LeftEdge.lean:183–215), and Λ_S ≠ 0 on Re s ≤ Aleft. Every zero of Λ_S therefore
  has Re > Aleft ≥ a, and **zerosIn L a b T contains every zero of height ≤ T**, the far-left ones included. `Qlevel` is the contour
  integral over that rectangle (LevelExplicit.lean:284; sealed definition Definitions/Def_RH_CMStrip_Qlevel.lean:84). So the Lean
  window form includes them, and so does the receipt.
- **Where Aleft sits at p = 5003.** Aleft is non-constructive, because the `W` of `exists_R_lt_one` comes from a `Tendsto`. The
  constructive bound behind it is `norm_R_le` (LeftEdge.lean:110): ‖R(w)‖ ≤ (Σ' Rmaj)(N₀/(N₀+1))^{Re w − 3}. From the D data
  (check_D.out), Σ' Rmaj = 22.06 at 5003 (88.65 at 20021, 110.65 at 50021). The bound is < 1 for Re w > 150 / 840 / 2189. With
  `A = 2 − max W 3` this gives an admissible a ≈ **−148** (−838, −2187). The true zero-free half-plane, from Σ|R|(x) < 1, is
  Re s < −27.5 / −114.5 / −160.0 (check_D.out; LE quotes x ≈ 30 / 120 / 160). The 34 zeros found at Re s ∈ [−18.2, −3.3] lie inside
  every admissible box.
- **The far zeros are genuine.** I recomputed 1 + R from D(n) directly: |1 + R| = 4.9e−15 at w = 9.4614 + 77.914i and 9.1e−15 at
  w = 14.1976 + 145.588i (check_gauss.out). The series converges absolutely there (Re w > 5/2). D lies on a single complex ray
  (max |Im(D(n)/D(N₀))| = 3e−15), so the scripts' `.real` of D is a constant multiple and harmless (check_D.out).
- **Is comb_D^rem the far-zero contribution, as the receipt claims?** Yes on the dominant directions, by the explicit formula.
  Q_level − Z_strip − Z_34far has eigenvalues −1.26e6 … +5.39e8 against ±1.5e13 (check_forms.out; RCPT/analyse_5003_19.txt:37). The
  residual's top eigenvalue, 5.39e8, equals that of (ii) − (cs) (analyse:31), so it is binning error, not missing zeros. The single
  zero −12.20 + 145.6i alone gives the eigenpair −1.5263e13 / +4.19e12 (check_forms.out), against Q_level's −1.5266e13 / +4.19e12.
  Two qualifications. (a) "R_level = −comb_D^rem to 1e−11" (RCPT/RESULTS.md, §4) is a size statement: the O(1) terms are 1e−13 of
  1e13. It is not evidence of an identity. (b) The third negative eigenvalue of Q_level (−56.37, cosine) and the +139 pair do **not**
  come from the 34 zeros: strip + 34 far gives +0.0147 and 35.8 there (analyse "Q_level (i) strip+ext"). They come from zeros left of
  Re w = 5 that are not in any list, most likely in the uncertified band −3 < Re s < −0.99. That is consistent with le_scan's two
  suggested zeros below Im 80 and the 1–2 zero shortfall at T ≥ 30 (LE §A). κ(Q_level) = 3 is robust, because (ii) and (cs) agree on
  −56.374. Its third unit has an unlocated source.
- **Centre.** The receipt's Q_level is centred at ½. The Lean `Qlevel` is centred at **1** (`hPair Φ Ψ s = reflectFn Φ((s−1)/i)·Ψ((s−1)/i)`,
  LevelExplicit.lean:244; Def_RH_CMStrip_Qlevel.lean:63). The receipt does not say so. For the NEG it does not matter: the far zeros
  are in both forms, and centre 1 is worse (D4).

## C. Soundness of the computation

- **Pairing.** The centre-½ form is bilinear, Σ_ρ ĝ_k(γ_ρ)ĝ_l(γ_ρ) with γ_ρ = −i(ρ − ½). The sesquilinear partner is 1 − ρ̄
  (RCPT/proposal.md:35, RESULTS.md:22). That is correct for centre ½, and the LP FIX entry is right for that centre. For the Lean
  centre 1 the partner is 2 − ρ̄ (LevelExplicit.lean:274–275), and Z(Λ_S) is not closed under either reflection.
- **The two evaluation routes.** (ii) is the binned formal log of 1 + R in 400-bit arb at 2^17–2^19 bins. (cs) is a contour shift
  to Re w = 5 minus the 34 located zeros. Their entries agree to 4.4e−6 relative, and all 16 + 6 eigenvalues agree, small ones
  included (−0.04712 vs −0.047095; −56.374 vs −56.374) (analyse:9–31). Binning converges: λ_min steps relative 2.7e−5, then 2.0e−5.
  The Weyl bound, 7.7e8, is large, but the independent (cs) closes that gap for the small eigenvalues.
- **The quarantined bug.** The first runs binned n = N₀ onto the constant term, which computes log(2 + R) instead of log(1 + R). The
  contour check caught it (2.9e11 against 3), and the void runs are used only for their dual-free pieces (RESULTS.md:43;
  quarantined/NOTE.md). The corrected code (`compute/sage/dual_remainder/dr_forms.py`) feeds every number in the verdict.
- **Spans and window match pontryagin_index.** On the cosine span, Q_η reproduces mp_window_46's 60-digit eigenvalues to 4.8e−20
  (analyse:9). The code checks the cosine span only, so I compared the thesis span myself: Q_η λ_min 3.9384e−4 and next 1.8788 match
  pontryagin_index RESULTS.md:67 (+3.938e−4, +1.879). N = 46, L = log 46, support |w| < L/2, δ = ¼, as in the proposal.
- **Reruns (this audit).** (1) An independent generalized eigensolve from forms_5003_19.json (check_forms.py) reproduces every
  spectrum: Q_level (cosine) −1.5266e13, −7.2319e5, −56.374, +0.018695, …; thesis −1.5169e12, −44525, +0.39816, …. (2) ĝ_k at far
  zeros by tanh-sinh agrees with the receipt's trapezoid values to 1e−34 to 1e−35 relative (k = 0, 5, 15 at −7.46 + 77.9i and
  −12.20 + 145.6i). (3) My own implementation of the spans (float64, 2^14 trapezoid) reproduces the strip-zero form's λ_min
  3.09e−4 / 4.123e−4 (check_centre1.out). (4) The centred Gaussian at σ = 1 from the strip list gives 0.0374858, against LE's
  0.037483 (LE:108).
- **Not covered.** N = 185 and 463, whose window coefficients do not converge. The far-zero search is not complete (phase steps
  near π). Neither affects a refutation that needs one level.

Verdict on C: sound. I found no computational error.

## D. The massaged forms

The standard is the κ assessment's (dag/plans/2026-10-25_kappa_to_rh_assessment.md §1): on a span that resolves the zeros it sees, a
positivity statement is equivalent to "the visible zeros are on the line".

1. **Gaussian-type test functions, instead of window-supported ones.**
   - (1a) **Single centred Gaussians,** ĝ = e^{−s²z²/2} (a 1×1 form for each σ). **(i): true where computed, but with no
     consequence.** The zero sides are positive at all three levels (LE §C: 0.037483 / 0.037410 / 0.037410 at σ = 1, positive at σ = ½
     and ¼, and positive at centre 1). At 5003 with the strip + 34 far zeros, the form is positive for σ ∈ [0.35, 7.1], and the far
     zeros contribute ≤ 1.6e−26 (check_gauss.out). This holds because e^{−(γ² − y²)/2σ²} with γ ≥ 77.9 ≫ y. GRH implies the
     statement, and so do much weaker facts (low zeros on the line, zero density). A single off-line pair at height γ₀ is always
     outweighed by the zeros below it, so the statement says nothing about zero location. It can feed neither Weil's criterion nor
     `KappaOne`, both of which need a span that resolves heights.
   - (1b) **Families that resolve heights** (modulated Gaussians, or finite spans of centred Gaussians, which are dense by
     Stone–Weierstrass in z²). **(iii) at finite p:** a modulated Gaussian centred near the far zero, s = 0.5, a = 145.59 + 0.5, gives
     Q = **−6.0e17** at 5003 (check_gauss.out). The off-line weight is e^{s²y²}, y = 12.7. **(ii) in the limit:** for a fixed span,
     Q_level|V → Q_η|V as p → ∞ as long as the far zeros stay out of the span's reach. Positivity over all such spans is Weil's
     criterion, which is GRH for L(η). "Uniformly in p" fails at every level whose far zeros fall inside the span's reach (20021:
     83.0i, 98.8i).
2. **The strip-restricted form** (zeros with 0 < Re s < 1). **(ii).** On the standard spans it is positive definite at 5003: λ_min
   3.09e−4 cosine and 4.12e−4 thesis (analyse:19, 63; reproduced in check_centre1.out). That holds only because the spans do not
   resolve the level's strip zeros, which already sit off the line at Re 0.534 / 0.557 / 0.560 / 0.470 for heights 7–11 (forms json
   `strip`). On a span that resolves them, the form is the pinning statement. The §8 entry and the appended line of the κ assessment
   say "the strip-restricted part is indefinite". That describes the *difference* Z_strip − Z_η (dr_strip), not the strip form,
   which is PD on these spans. The wording should be corrected. Neither object is a mechanism. The form also has no prime-side
   expression with the current Lean: it needs a zero-free vertical line between the strip and the far zeros (`hleft` at some
   a ∈ (−3, 0)), but `LeftEdge` supplies `hleft` only for a ≤ Aleft, and the band −3 < Re s < −0.99 is uncertified.
3. **The front-restricted form** (|Im| below the front). **(ii)** by definition. It is κ assessment §2: below the front the level's
   zeros are L(η)'s to ε_p (forward_zeros: "½ + iγ_η to 1e−7", LP:3125). Positivity there is "L(η)'s zeros below the front are on the
   line and the level's error is below the zero gap".
4. **Pairing by the level's own symmetry, centre 1 (s ↔ 2 − s̄).** **(iii).** This is the Lean `Qlevel`'s own centre. The η level's
   strip zeros sit at Re ≈ ½, displaced by ½ from the centre, and each conjugate pair adds an indefinite 2(aaᵀ − bbᵀ). On the strip
   zeros alone at 5003, the centre-1 form is already indefinite: λ_min −0.668 (cosine), −0.456 (thesis), n₋ = 1 on each
   (check_centre1.out). The far zeros make it worse. A consequence for the sealed Lean: the hypothesis
   `hline : ∀ ρ ∈ zerosIn, ρ.re = 1` of `Qlevel_self_re_nonneg` (BB/LevelExplicit.lean:321; Theorems/Thm_RH_CMStrip_StripLevel_Qlevel_self_re_nonneg.lean)
   is never met by an η level whose box contains a zero, so the theorem is true but has no η instance. Row 44 of §7.14 (LP:2765)
   should say that "the line" there is Re s = 1, the trivial row's line (Pólya), not L(η)'s.
5. **The remainder as a log-derivative identity on the right half-plane, with no window form.** **True, already a theorem or a
   corollary, and without any sign.** The exact identity is `F_eq_conductor_form` / `logDeriv_Lam_left` (LP §7.12.10, §7.12.14). The
   asymptotic reading, 1 + R(2 − s) ≈ c·L(η, 1 − s)/(1 − s) (LE:193), follows from `strip_tendsto` (F → L(η) on Re s > ½) together with
   the conductor form and L(η)'s functional equation, on compact sets of 1 < Re w < 3/2. The "1e−9" of §7.12.10 (vi) was measured
   with Gaussian tests, where the far zeros weigh e^{−700} (LE:102). This form carries no positivity, so it cannot be the missing
   connection.
6. **Positivity of D(n)/D(N₀), or of 1 + R on Re w > 1.**
   - D(n)/D(N₀) ≥ 0: **(iii).** 3566 of the 6987 nonzero D(n) with n ≤ 7560 at 5003 are negative (min −34). The first negative is at
     n = 186 ≈ 4N₀ (742 at 20021, 1856 at 50021), inside the window range n < N₀N (check_R_real.out).
   - 1 + R(x) > 0 on the real axis: true (≥ 1.015 on [3, 200] at 5003), but empty, since the zeros are complex.
   - 1 + R(w) ≠ 0 on Re w > 1: **(iii).** The zeros of 1 + R at w = 2 − ρ are exactly the zeros of Λ_S. With 1 < Re w < 2 they are the
     level's strip zeros, at Re w ≈ 1.44–1.53 (39 / 40 / 41 below height 40). With Re w ∈ [5.3, 20.2] they are the 34 far zeros.
   - What is known. ‖R‖ < 1 only for Re w > 29.5 / 116.5 / 162 (measured) or 150 / 840 / 2189 (Lean's `norm_R_le`). In
     1 < Re w < 3/2 (½ < Re s < 1), Hurwitz with `strip_tendsto` puts the zeros of 1 + R eventually near those of L(η, 2 − w) on
     compact sets, so "no zeros there" is GRH's right half: **(ii).** In 3/2 < Re w < 2 nothing is known: F does not converge there,
     and the level has zeros at Re s = 0.47 < ½.

## E. Verdict

The experiment did not make a mistake. The hypothesis it tested is the map's §7.13/§7.14 sentence, faithfully rendered. Each reading
of "the remainder" and each sign is refuted by the same matrices, because comb_D^rem, R_level and Q_level are all indefinite at the
1e12–1e13 scale. The computation is sound: two independent routes agree, the spans are pontryagin_index's on both spans, the bug was
caught and quarantined, and four of my reruns match. The far-left zeros belong in the form. Lean's `zerosIn` with a ≤ Aleft contains
every zero of Λ_S (admissible a ≈ −148 at 5003; all zeros have Re s > −27.5), and they are verified roots of 1 + R.

The failure lies upstream, in the map. Window test functions have exponential type (log N)/2, so a finite level's window form is
decided by its far-left zeros, which have nothing to do with L(η). That was knowable from LE (vii)/(x) and was predicted in the
proposal. The receipt's added value: the far-zero list grows 1 → 34; the size is quantified; and two statements of record are shown
false on windows: §7.14 row 6's "term by term" and κ assessment §3's "the per-level form on windows **is** L(η)'s Weil form"
(kappa_to_rh_assessment.md:54–55). Both hold only for test functions that kill the far zeros, such as Gaussians.

Corrections the record needs (wording only):
- The receipt and the §8 entry do not say that the Lean `Qlevel` is centred at 1. `Qlevel_self_re_nonneg` has no η instance.
- "The strip-restricted part is indefinite" (§8 entry; κ assessment appended line) refers to the difference Z_strip − Z_η. The
  strip-zero form itself is PD on both spans at 5003.
- "R_level = −comb_D^rem to 1e−11" is a size statement, not an identity.
- The third negative square of Q_level (−56.4) comes from zeros that are not located, most likely in the uncertified band.

Of the massaged forms, (1b), (2), (3) and the 3/2-strip part of (6) are restatements of GRH for L(η), or the pinning. (1b) at finite
p, (4) and the rest of (6) are false for reasons already in the data. (5) is a true identity without a sign. Only one form is (i)
and not refuted:

> **(1a) Centred-Gaussian positivity, uniform in p.** For every σ > 0 and every η level p (D = −108), with ĥ_σ(τ) = e^{−τ²/2σ²} and
> H_σ(s) = e^{(s−½)²/2σ²}: Σ_{ρ ∈ Z(Λ_S)} H_σ(ρ) ≥ 0 (multiplicity, all zeros, far-left included). Equivalently, by LE §B,
> arch_p(σ) − comb_S(σ) − comb_D(σ) ≥ 0, computed from the prime side with no zeros. The cheapest test is the zero-side sum at 20021
> and 50021 for σ ∈ [0.3, 10], using the forward_zeros strip lists and the dual_<p>.json far zeros, with a prime-side cross-check at
> one σ by LE's `le_gauss.py`. This is minutes, all inputs cached. LE §C already gives σ = 1, ½, ¼ positive at all three levels.

It is not worth running as a route. It is a one-parameter family that cannot resolve height, it is implied by much less than GRH,
and it implies nothing about where the zeros are. No form in D is both (i) and strong enough to carry the connection. The
archimedean transfer has to be stated where it is the pinning (strip or front), and there it is a restatement.
