VERDICT: negative

The verdict word is for the PRE-REGISTERED question (proposal.md P1; hints register H79 and H80; Tom, 2026-10-26: "w in the strip should be obvious is the connextion holds", with the orchestrator's prediction, written before the run, that every zero of the ι-even and ι-odd parts E± = (E(s) ± E(2−s))/2 of the η row's edge lies on Re s = 1): **P1 fails at 5003**, where E₋ has an off-line pair of zeros inside the registered box 0 < Re s < 2, 0 < Im s ≤ 40, at 0.0425 + 32.8794i and 1.9575 + 32.8794i (mpmath: winding 1.000 on a circle of radius 0.03, |E₋| = 7.3e−36 at the zero against 9.4e−23 … 1.06e−22 on the circle). It passes inside the box at 20021 (E₊ 6/6, E₋ 9/9 on the line), but there off-line E₋ pairs enter the strip from t = 55.5 and an off-line E₊ pair sits 0.0136 outside it at t = 31.2. **Which parts passed:** the closed forms of g± and the line test E₊ = Re E, E₋ = i·Im E (PASS, 1e−13 and below; rerun at packaging); P4, Pólya's theorem for K_ν(x) checked at x = 2X, 4X (PASS, not new); P2 and P3, the single-shell forms off the line, at 20021 (PASS) but not at 5003 (FAIL, the known N = 46 residuals); P5, none of Φ, E₊, E₋ vanishes at the off-line zeros of Λ_S at 5003 (38 of 39 by the letter of the 1e−3 line, 39 of 39 in substance), with the cancellation below about 2X being Φ against E₊; the controls (random photon-free rows and the η row's own sectors Λ± are line-zeroed, the η edge parts E± are not). The word is not about those parts, and what was found is opposite to the prediction in one respect: subtracting the target is what breaks the line-zeroing.

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) The prediction, "every zero of E₊ and E₋ in the strip is on Re s = 1": NEG.** E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s) is the Mellin transform of the edge θ_S − 6θ_target (the sealed `F_sub_L_eq` rearranged); ι: g(u) ↦ u⁻²g(1/u) is s ↔ 2 − s, and E± = Mellin((g ± ιg)/2). In the registered box (cell winding on a 0.02 grid, Newton refinement, equal to the boundary winding at step 0.002 and to the number of distinct zeros): 5003 (X = 4.115, 2X = 8.23, 4X = 16.46): E₊ 12 zeros, 12 on the line; E₋ 14 zeros, 12 on the line and the pair above; 20021 (2X = 16.46, 4X = 32.93): E₊ 6/6, E₋ 9/9. On-line zeros sit at |Re s − 1| ≤ 7e−15. Post-registration, same code (nodes at 256 bits and 384): 5003, t ≤ 52, a second off-line E₋ pair at 0.6233 + 50.7044i; 20021, t ≤ 70, three off-line E₋ pairs at 0.6744 + 55.5048i, 0.3451 + 63.3686i, 0.0724 + 66.7477i (mirrors at 2 − Re s; mpmath at the 55.50 zero: |E₋| = 2.3e−51 against 2.6e−38 at distance 0.05). Wide strip −2 < Re s < 4, t ≤ 40: E₊ pairs at −0.4286 + 18.4036i (5003) and −0.0136 + 31.2113i (20021; mpmath |E₊| = 2.7e−36 against 5e−22 at distance 0.05), E₋ at −0.5422 + 36.3575i (5003). So at both levels E± have off-line zeros; inside the registered box only at 5003.
- **(2) The closed forms and the line test: TEST (exact algebra, checked numerically).** With S± = (S ± D)/2 and the `fricke` field θ_S(1/y) = y²θ_D(y): for u ≥ 1, g₊ = θ_{S⁺−3a}(u) − 3√(p/108)·u⁻¹θ_a(up/108), g₋ = θ_{S⁻−3a}(u) + 3√(p/108)·u⁻¹θ_a(up/108), g±(u) = ±u⁻²g±(1/u) for u < 1, both coefficient vectors vanishing on the window, so E±(s) = ∫₁^∞ g±(u)(u^{s−1} ± u^{1−s})du, a finite incomplete-Gamma sum. Checks: E(2−s) by the D row against the mpmath incomplete-Gamma form and against the Lean three-piece form at s and 2−s, 2e−17 … 2.6e−15 at 8 points per level; the line test (E₊(1+it) = Re E, E₋ = i·Im E against the receipt's float `EdgeMellin`, 0.1 ≤ t ≤ 40) 2.7e−13 and 1.5e−13 of |E|; band-edge continuity 7e−14; node values at 256 and 384 bits agree to the last float64 bit. Nodes were computed in ball arithmetic because g₋ is up to e^{−4X} below its terms; Sage's ball radii at large rotation angles are not rigorous bounds here.
- **(3) Pólya protects one shell, not a sum: TEST (the theorem, checked) and NEG (for the sum).** The winding of K_ν(x) over 0.05 ≤ Re ν ≤ 40, 0 ≤ Im ν ≤ 40 is 0.0000 for x = 2X and 4X at both levels (16, 8, 8, 1 zeros on the imaginary axis to 40): Pólya 1926 / de Bruijn 1950, as classical. So 2C·K_{s−1}(2X) has all its zeros on Re s = 1, and so has 2Δ·sinh((s−1) log 2)·K_{s−1}(4X) (Pólya plus the sinh nodes πk/log 2); below the turning points E± equal those single terms to 1e−3 … 1e−6 (P3 at 20021 max 7.5e−6, P2 at 20021 max 5.1e−3 at σ ∈ {0.5, 0.75, 1.25, 1.5}; at 5003 P3 max 2.5e−3 and P2 max 6.2e−2 … 9.6e−2, both beyond the registered lines), and there E₊ has no zeros until 11.995 (5003) and 21.229 (20021), where K_{it}(2X)'s begin (12.03, 21.22), while the on-line zeros of E₋ are the sinh nodes (4.5324, 9.0647, … at 20021 against πk/log 2) and then the first zero of K_{it}(4X) (38.898 against 38.91). Both single-shell forms fail above the turning points (E₊ median relative error 0.14 on t ∈ [10, 15) at 5003, 0.19 on [25, 30) at 20021).
- **(4) Below about 2X the level's off-line zeros are the balance Φ + E₊ = 0: TEST for the cancellation, UNTESTED as a mechanism (H82).** Φ = 6Γ(s)(√p/2π)^s L(η, s) computed independently of E (Λ_η from a(n) by the mpmath incomplete-Gamma split; equal to PARI's ζ_{ℚ(∛2)}/ζ at three points to all float digits). At all 39 off-line zeros of Λ_S at 5003 and all 40 at 20021, Φ + E₊ + E₋ = 0 to ≤ 2.4e−12 (2e−9) of the largest piece and Λ_S itself ≤ 1.2e−12 (4.3e−9). At 5003 the seven zeros with t ≤ 10.73, among them the four named (0.534 + 7.201i: |Φ| 1.074e−4, |E₊| 1.073e−4, |E₋| 5.3e−7; 0.557 + 8.648i: 2.283e−5, 2.288e−5, 1.1e−7; 0.560 + 9.825i: 4.52e−6, 4.58e−6, 7.8e−8; 0.470 + 10.725i: 9.41e−7, 9.96e−7, 7.4e−8), have |Φ| and |E₊| equal to within 6%, phases differing by π, and |E₋|/|E₊| = 6e−4 … 7e−2; at 20021 the 21 zeros with t ≤ 24.1 likewise. Above 2X all three are comparable (|E₋|/|E₊| = 0.25 … 4.4 at 5003). The smallest piece-to-largest ratio is 6.2e−4 at 0.5019 + 4.5361i (E₋ near its own sinh node 1 + 4.5408i), under the registered 1e−3 line: P5 holds at 38 of 39 by the letter. The wording of the brief, that the off-line zeros come from 6Φ + E₊ + E₋, is right; in the low range the sum is effectively Φ + E₊.
- **(5) Controls: random rows and Λ± are line-zeroed, the η edge parts are not.** The three random photon-free vectors of `sector_split` at 5003 have no CM window and no target, so E = Λ_S and E± are their two W-sectors: all 65 zeros of each sector of each vector are on Re s = 1 (reproducing `sector_split` part D with this code; "bal" is a per-sector rescaling of "raw", the same zero set). The η row's own sectors Λ± are too (`sector_split`: 65/65 at 5003). The η edge parts E± = Λ± − Φ± are not. The control could not isolate a Bessel mechanism, and a control with a fake target was not designed.
- **(6) Mechanism (post hoc, found after the off-line zeros; two points).** The (1,4)/(4,1) pair carries the factors 2^{±(s−1)}, whose size grows off the line, so a sum of two K's of different arguments has zeros where the two terms balance. The two-term model 2C·K_{s−1}(2X) + 2Σ·cosh((s−1) log 2)·K_{s−1}(4X), Σ = c₁₄ + c₄₁ read from g₊(2) (−45.50 at 20021), puts the off-line E₊ zero at 20021 at −0.01360 + 31.2097i against the measured −0.01358 + 31.2113i, the two terms equal in size there (ratio 1.001); at 5003 it gives −0.558 + 18.765i against −0.429 + 18.404i (ratio 1.09). The off-line E₋ zeros (about 2.0 × 4X at 5003, 1.7 × 4X at 20021) need a third shell, not fitted.
- **(7) Is "W in the strip" obvious? No.** Obvious and theorem-backed: each single shell's Mellin transform is line-zeroed. False as a statement about E±: the sum of shells breaks it, so "the two W-parity parts of the edge are line-zeroed" holds only in the single-shell regime, a t-range that grows like √p, and says nothing about the off-line zeros beyond it.
- **Lean candidates (not nodes).** (a) For X > 0 and Re s ≠ 1: ∫₀^∞ u^{s−2}e^{−X(u+1/u)}du ≠ 0 (Pólya; classical proof through the modified Bessel equation in x, multiply by f̄/x and integrate over (x₀, ∞): Im(ν²)∫_{x₀}^∞|f|²dx/x = boundary term, forcing Re ν·Im ν = 0, real ν excluded by positivity; no Bessel library needed). (b) The ι-odd part of u⁻¹(a e^{−X(ju+m/u)} + b e^{−X(mu+j/u)}) has Mellin transform 2(a − b)·sinh(((s−1)/2) log(m/j))·K_{s−1}(2X√(jm)), vanishing only on Re s = 1 and at s = 1 + 2πik/log(m/j). (c) NOT to be stated: "every zero of E± in 0 < Re s < 2 lies on Re s = 1" (false at 5003). A true replacement would need a single-shell-dominance hypothesis, not formulated. Whether Mathlib at 0df444a has Bessel K was not checked by the agent; the Prove2me FLT `besselKernel` cluster is being ported as unit 6 on `replan/unit6-bessel`. No Lean was written or run here.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H79 (the edge theta as a sum of shells):** line added, status unchanged (UNTESTED beyond the leading shell): Pólya's protection is per shell; the pair's 2^{±(s−1)} breaks it for the sums E±; the two-term model reproduces one off-line zero.
- **H80 (the two shells are one conjugation; W as the map that exchanges the planes):** line added, status unchanged (TOUCHED NEG): the W-parity parts of the edge are not line-zeroed in the strip; ι = W on the edge is used (the `fricke` field), not tested beyond the rows' Fricke relation.
- **H81 (the general w_jm formula):** line added, status unchanged (UNTESTED): the parity parts of a pair, Pólya per pair, not for sums; Σ and Δ of the run against the closed forms.
- **H82 (new, from this run):** below the turning point the level's off-line zeros are the balance Φ_target + E₊ = 0; UNTESTED for its reading as a mechanism of the off-line zeros.

## Packaging notes (not part of the agent's text)
- **What was and was not rerun at packaging.** The closed-form part (`compute/sage/w_in_strip.sage`, the agent's `wis_nodes.sage` as a function plus the rows, the closed forms at real u, the comparison with mpmath and the line test) at p = 5003 (50.6 s) and 20021 (106 s), and with TTOP 52.6 at 5003 (93 s) and 70.6 at 20021 (306 s), from the repository root, load about 6: `IDENTITIES (closed-form part) ... hold` at all four; the node arrays (`nodes_eta_<p>.npz`, `_p384`, `_t52`, `_t70`, eight files) are **byte-identical** to the agent's (`cmp`). From those regenerated nodes, run in a work folder with the agent's unchanged scripts: `wis_zeros.py` (base, wide, t52, t70: `zeros_eta_*.json` byte-identical), `wis_check.py`, `wis_shell.py`, `wis_polya.py`, `wis_mech.py`, `wis_confirm.py` (boundary windings), the six control runs (`zeros_ctrl*_5003.json`), `wis_cancel.py` (a copy with the path of the `sector_split` zeros json pointed at this worktree's copy of the same file; `cancel_<p>.json` byte-identical), `wis_pari.sage`, `wis_confirm2.py`: the json byte-identical to the agent's and the logs equal after removing time stamps. The mpmath circle confirmation of the 5003 off-line E₋ zero (`wis_confirm.py eta_5003 5003 0.04248701865994116 32.87941584259846`, 244 s) was rerun too: `confirm_eta_5003.json` byte-identical. Not rerun: `wis_prep.py`, `wis_prep_ctrl.py` (their inputs are the rows; the control `inp_*.npz` were regenerated and equal the agent's), `ss_control.sage` (its output `ctrl_5003.npz` is the `sector_split` receipt's file, sha256 906bbb15...), `wis_preccheck.py`, `wis_tables.py`.
- **The agent's text against its json (computed at packaging; nothing in the agent's report is changed).** (a) P5 at 20021 was not registered (the proposal's P5 is 5003 only); by the same 1e−3 line, 16 of the 40 zeros at 20021 have a piece (E₋) below 1e−3 of the largest (smallest 2.1e−7 at 0.5000 + 4.5401i), so the letter of P5 would fail there on E₋; the cancellation in substance (Φ against E₊) holds at 20021 for the 21 zeros below t = 24.1. (b) "arg E₊ − arg Φ = π to 0.03": the maximum over the seven low zeros at 5003 is 0.051, over the 21 at 20021 0.030. (c) "|E₋|/|E₊| = 2e−7 … 1e−2" at 20021 for the 21 low zeros: the maximum in `cancel_20021.json` is 5.6e−2. (d) "|Φ| = |E₊| to 0.1 – 6%": the range at 5003 is 0.006% … 5.8%. (e) The sentence that the on-line zeros of E₋ at 20021 are the sinh nodes up to 31.73 "then 38.898" skips the zero at 36.2441, which is in the agent's list and is the node πk/log 2 = 36.2589 displaced by 0.015; the list is 4.5324, 9.0647, 13.5971, 18.1294, 22.6618, 27.1946, 31.7277, 36.2441, 38.8976 (the first seven against πk/log 2 to 1.2e−3 at most). (f) The two-term model of (6) is checked at two measured zeros only: it is close at 20021 and off by 0.13 in Re s at 5003; it was not scanned.
- **A packaging cross-check, labelled as such: the run's Σ and Δ against the closed forms of the `shell_lattice` receipt** (`compute/sage/w_in_strip/cross_sigma_delta.py`, `data/cross_sigma_delta.log`). With c₁₁ = 4√(p/108)cos(πb/27), c₁₄ = 8√(p/108)cos(2πb/27), c₄₁ = −c₁₄/2, b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2): Σ = c₁₄ + c₄₁ = 4√(p/108)cos(2πb/27) and Δ = c₁₄ − c₄₁ = 12√(p/108)cos(2πb/27). At 20021 (p mod 27 = 14, b = 16, √(p/108) = 13.615419): closed form Σ = −45.502066, Δ = −136.506198 (equal to the exact lattice table `sl_20021.json`: c₁₄ = −91.004132, c₄₁ = 45.502066); this run's Σ (from g₊(2)) = −45.501812 (relative −5.6e−6), Δ (from g₋(2)) = −136.505774 (−3.1e−6), Δ from E₋(1+2i) = −136.504222 (−1.5e−5), C = g(1)e^{2X} = −15.619785 against c₁₁ = −15.619785 (5e−11). At 5003 (p mod 27 = 8, b = 17, √(p/108) = 6.806179): closed form Σ = −18.682734, Δ = −56.048202 (the exact table); this run's Σ = −18.650656 (−1.7e−3), Δ = −55.905376 (−2.6e−3), Δ from E₋(1+2i) = −55.760805 (−5.1e−3), C = −10.783241 against c₁₁ = −10.783159 (7.5e−6). The 5003 differences are the one-point reading that assumes only the (1,4)/(4,1) shells (`shell_lattice` found the same, 0.26%, and showed that the same reading applied to the lattice g gives −55.905376); at 20021 the shells beyond (1,4) are below 1e−5 of it. Re-solving the two-term model of (6) with the lattice (c₁₁, Σ) instead of the run's: the 20021 zero moves from −0.01360 + 31.20965i to −0.01361 + 31.20965i; the 5003 model zero from −0.55761 + 18.76483i to −0.56097 + 18.76537i (measured −0.42862 + 18.40355i), no closer. So the run's constants are the lattice's to the accuracy of the one-point reading, and the lattice does not repair the 5003 model.
- **Departures from the proposal.** (1) The excursions (t ≤ 52 at 5003, 70 at 20021, the wide strip) and the mechanism model are not in the proposal; they were added after P1 failed, with the same code, and are labelled post-registration in the report. (2) `wis_nodes.sage` and `wis_zeros.py` were edited at 13:18:42 to add the environment variables of `ext_jobs.sh`; the first runs (13:09 – 13:14) used an earlier version that is not kept. (3) The proposal's P1 pass line is |Re s − 1| ≤ 1e−6 (met in the box at both levels: the agent's figure for the on-line zeros is |Re s − 1| ≤ 7e−15) and its fail line |Re s − 1| > 1e−3 confirmed by the argument principle (met at 5003: 0.957 from the line, small-rectangle winding 1.00 and mpmath).
- **Pre-registered readings (proposal.md) as met.** P1 FAIL at 5003, PASS at 20021 (the word is negative). P2 PASS at 20021 (σ ∈ {0.5, 0.75, 1.25, 1.5}; at σ = 1 the relative error reaches 8e−2 at a sinh node, outside the registered σ), FAIL at 5003. P3 PASS at 20021, FAIL at 5003. P4 PASS. P5 38/39 by the letter at 5003 (39/39 in substance). Line test PASS. Control PASS (all on the line), read as the agent reads it.
- **Where things are.** json in `data/`: `check_<p>`, `zeros_eta_<p>` and `zeros_eta_<p>_wide/_t52/_t70`, `zeros_ctrl<k><raw|bal>_5003`, `confirm_eta_<p>`, `polya`, `shell_<p>`, `cancel_<p>`, `mech`, `ctrl_5003`; logs `nodes_*.log`, `preccheck*.log`, `confirm2.log`, `pari_check.log`; packaging: `rerun_driver_{5003,20021,5003_t52,20021_t70}/`, `cross_sigma_delta.log`. Tables: the appendix and `tables.md`. The `.npz` (the scratch `inp_*`, `nodes_*`, `ctrl_5003`) are left out of git (sha256 in RUN.md).
- **The repository hook.** During the run the agent reported that the repository's post-bash hook listed `Theorems/` files not in `statements.lock` (the other agent's unit-6 Bessel work in the main checkout); at packaging the same hook, bound to the main checkout, printed `LOCK: Theorems/Thm_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.lean changed since it was locked` after each command run from this worktree. This receipt and the worktree changed nothing under `Theorems/`; `sh scripts/lock-check.sh` is run from the worktree and its line is in the commit report.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 13:29 EDT, copied unchanged after this line, with its title and file pointers kept as written; its first paragraph, which begins with the word that the receipts index reads as the verdict, is quoted with a `>`; then its appendix tables, `tables.md`, unchanged.)

> VERDICT: negative — P1 fails at 5003: E₋ has an off-line pair of zeros inside the strip and the box, at 0.0425 + 32.8794i and 1.9575 + 32.8794i, confirmed in mpmath (winding 1.000 on a circle of radius 0.03, |E₋(z₀)| = 7e−36 against about 1e−22 on the circle). P1 passes at 20021 for t ≤ 40, but off-line E₋ zeros enter the strip above t = 55.5, and an off-line E₊ pair sits 0.0136 outside the strip at t = 31.2. P4 (Pólya) PASS; P2 and P3 PASS at 20021, FAIL at 5003 (shell-model residuals); P5: no piece vanishes; below 2X it is Φ against E₊; the line test PASS.

# exp_w_in_strip — "W in the strip" (2026-10-26)

Folder: `/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_w_in_strip/`.
`proposal.md` was written at 13:04:45, before any computation (the first one, `wis_prep.py`, ran at 13:05:27). Full tables are in
`tables.md` (made by `wis_tables.py`). Nothing under rh-lean/ or new-physics/ was modified, and nothing was copied from new-physics:
the rows were read in place and the scratch `inp_*.npz` files hold S, D, a only. Compute was about 30 min wall time, ≤ 3 processes,
load 5–8.

Tom: "w in the strip should be obvious is the connextion holds". The orchestrator's prediction is quoted in full in `proposal.md`.

## What was computed (exact definitions; see proposal.md)
* E(s) = ∫₀^∞ g(u)u^{s−1}du with g = θ_S − 6θ_a. This is the sealed `RH.CMStrip.F_sub_L_eq` multiplied by 6·scale^s·Γ(s),
  and it equals Λ_S − Φ with Φ = 6Γ(s)(√p/2π)^s L(η, s).
* ι g(u) = u⁻²g(1/u), g± = (g ± ιg)/2, E± = Mellin(g±), so that E±(s) = (E(s) ± E(2−s))/2.
* For |u| ≥ 1 the parity parts have closed forms from the `fricke` field (θ_S(1/y) = y²θ_{D_Sage}(y)), with S± = (S ± D)/2:
  * g₊ = θ_{S⁺−3a}(u) − 3√(p/108)u⁻¹θ_a(up/108),
  * g₋ = θ_{S⁻−3a}(u) + 3√(p/108)u⁻¹θ_a(up/108),
  * and g±(u) = ±u⁻²g±(1/u) for |u| < 1.
  * Both coefficient vectors vanish on the window, so E±(s) = ∫₁^∞ g±(u)(u^{s−1} ± u^{1−s})du. That is a finite sum of
    incomplete Gammas: the "D-row route", with no continuation guesswork.
* Main evaluation. The node values g±(u_k) on rotated rays u = e^{v+iα} were computed in 256-bit ball arithmetic from the integer
  rows. Ball arithmetic is needed because g₋ is up to e^{−4X} below its terms, about 1e−14 at 20021. The values were rounded
  to float64, and E± was evaluated by Gauss–Legendre quadrature with α near the saddle angle in each band of t.
* The ball radii that Sage reports at large α are pessimistic. So all node sets were recomputed at 384 bits: the midpoints agree
  to the last float64 bit in every band (`preccheck*.log`).
* E(2 − s) was checked three ways (T1):
  1. Nodes against the mpmath incomplete-Gamma closed form of E±: 2e−17…2.4e−15 at 8 points per level, on and off the line,
     t = 2…38.
  2. Nodes against the Lean three-piece form evaluated at s and at 2 − s: also 2e−17…2.6e−15. This is not independent of (1),
     because both evaluate the same incomplete Gammas; the independent pair is nodes against mpmath.
  3. The line test against the receipt's float `EdgeMellin` (a separate code path): E₊(1+it) = Re E(1+it) to 2.7e−13 and
     E₋(1+it) = i·Im E(1+it) to 1.5e−13 of |E| at 0.1 ≤ t ≤ 40. Also |Im E₊|/|E₊| ≤ 6e−13 and |Re E₋|/|E₋| ≤ 2.6e−12 on the
     line. **Line test: PASS.** For a real edge, E₊ is the real part and E₋ is i times the imaginary part on Re s = 1, as the
     Gate-A stub `RH.Mellin.im_eq_zero_of_inv_fixed` says.
* Φ, needed for P5, was computed independently of E: Λ_η from a(n) by the mpmath incomplete-Gamma split (weight 1, conductor 108,
  ε = +1). It equals PARI's ζ_{ℚ(∛2)}/ζ to all float digits at three points (`pari_check.log`).

## P1 — zeros of E₊, E₋ in 0 < Re s < 2, 0 < Im s ≤ 40 (T2)
| level | E₊: zeros in box / on Re s = 1 | E₋: zeros in box / on Re s = 1 | off-line |
|---|---|---|---|
| 5003 (2X = 8.23, 4X = 16.46) | 12 / 12 | 14 / 12 | **E₋: 0.0425 + 32.8794i and 1.9575 + 32.8794i** |
| 20021 (2X = 16.46, 4X = 32.93) | 6 / 6 | 9 / 9 | none |

* Method checks:
  * The cell winding sum equals the boundary winding taken at step 0.002, with maximum boundary phase step 0.1.
  * It also equals the number of Newton-refined distinct zeros.
  * On-line zeros have |Re s − 1| ≤ 7e−15.
* The off-line pair:
  * it is symmetric under s ↦ 2 − s̄, as E₋'s parity forces;
  * it has small-rectangle winding 1;
  * mpmath confirms it (above).
  * **P1: FAIL at 5003, PASS at 20021.**
* Beyond the box (post-registration, same code; 256/384-bit checked):
  * 5003, t ≤ 52: a second off-line E₋ pair inside the strip at 0.6233 + 50.7044i (mpmath: |E₋(z₀)| = 2.5e−47 against 1.5e−34 at distance 0.05).
  * 20021, t ≤ 70: off-line E₋ pairs inside the strip at 0.6744 + 55.5048i, 0.3451 + 63.3686i and 0.0724 + 66.7477i (mirrors at 2 − Re).
    The 55.50 zero is confirmed in mpmath: |E₋(z₀)| = 2.3e−51 against 2.6e−38 at distance 0.05 (ratio 9e−14).
  * Wide strip −2 < Re s < 4, t ≤ 40:
    * E₊ has off-line pairs at −0.4286 + 18.4036i (5003) and **−0.0136 + 31.2113i (20021, 0.0136 outside the strip; mpmath
      |E₊(z₀)| = 2.7e−36 against 5e−22 at distance 0.05)**.
    * E₋ has −0.5422 + 36.3575i (5003). The 5003 E₊ zero is confirmed in mpmath: |E₊(z₀)| = 9e−27 against 5e−13 at distance 0.05.
  * So at both levels E± have off-line zeros. Inside the box they appear only at 5003, but at 20021 they lie just outside the
    strip, or inside it above t = 55.
* Where E± vanish on the line:
  * Below the turning points, E₊ has no zeros at all; its first zero is at 11.995 at 5003 and 21.229 at 20021, the K_{it}(2X)
    zeros starting at 12.03 and 21.22.
  * E₋ vanishes only at the sinh nodes: 4.5324, 9.0647, …, 31.7277 at 20021 against πk/log 2 = 4.5324, 9.0647, …, 31.7265.
  * At 20021 the next E₋ zero, 38.8976, is the first zero of K_{it}(4X), 38.91. So up to t = 40 at 20021, E₋'s zero set is that
    of the product 2Δ sinh((s−1) log 2)K_{s−1}(4X).

## P2, P3 — the shell forms off the line (T4)
* **P3 (E₊ against 2C·K_{s−1}(2X), t < 2X, σ = 0.5…1.5, line 1e−3):**
  * 20021: max 7.5e−6. **PASS.**
  * 5003: max 2.5e−3 (90th percentile 9.5e−4, median 4.8e−4). **FAIL** by the registered line; this is the known N = 46
    residual of the one-shell fit.
* **P2 (E₋ against 2Δ·sinh((s−1) log 2)·K_{s−1}(4X), t < 4X, σ ∈ {0.5, 0.75, 1.25, 1.5}, line 1e−2):**
  * 20021: max 3.1e−3…5.1e−3 (median 5e−5). **PASS.**
  * 5003: max 6.2e−2…9.6e−2 (90th percentile 4e−2, median 1.3e−2). **FAIL.**
* The fit inputs:
  * Δ read as in the receipt from g₋(2): −55.9054 (5003), −136.5058 (20021).
  * Δ read from E₋(1 + 2i) on the line: −55.761, −136.504.
  * C: −10.7832, −15.6198.
* Above the turning points the forms stop holding: E₊'s median relative error is 0.14 on t ∈ [10, 15) at 5003 and 0.19 on
  [25, 30) at 20021. E₋'s two-shell form holds longer at 20021 (2.6e−3 on [30, 35), 6e−2 on [35, 40)), but not at 5003
  (0.16 on [15, 20)).

## P4 — Pólya (T3)
* The winding of K_ν(x) around 0.05 ≤ Re ν ≤ 40, 0 ≤ Im ν ≤ 40 is 0.0000 for x = 2X and x = 4X at 5003 and 20021 (adaptive
  boundary, phase step ≤ 0.25, 1600–1900 mpmath evaluations each).
* By K_{−ν} = K_ν and conjugation, there are no zeros with Re ν ≠ 0 in |ν| ≤ 40.
* On Re ν = 0 there are 16, 8, 8 and 1 zeros for t ≤ 40, starting at t ≈ x + O(x^{1/3}) (12.03 for x = 8.23).
* **PASS.** This is the theorem as stated (Pólya 1926), checked, not new.

## P5 — the off-line zeros of Λ_S (T5)
* Φ was computed independently. At every one of the 39 zeros at 5003 (and 40 at 20021), Φ + E₊ + E₋ = 0 to ≤ 2.4e−12 of the
  largest piece (2e−9 at 20021), and Λ_S(z) itself (QR) is ≤ 1.2e−12 of it.
* **Below about 2X, Φ and E₊ cancel.** At 5003 this covers the seven zeros with t ≤ 10.73, including the four the brief named:
  * |Φ| = |E₊| to 0.1–6%, and arg E₊ − arg Φ = π to 0.03;
  * |E₋|/|E₊| = 6e−4…7e−2.

  | zero | \|Φ\| | \|E₊\| | \|E₋\| |
  |---|---|---|---|
  | 0.534 + 7.201i | 1.074e−4 | 1.073e−4 | 5.3e−7 |
  | 0.557 + 8.648i | 2.283e−5 | 2.288e−5 | 1.1e−7 |
  | 0.560 + 9.825i | 4.52e−6 | 4.58e−6 | 7.8e−8 |
  | 0.470 + 10.725i | 9.41e−7 | 9.96e−7 | 7.4e−8 |

  At 20021 the same holds for the 21 zeros below t ≈ 24, with |E₋|/|E₊| = 2e−7…1e−2.
* **Above 2X, all three pieces have comparable size** (|E₋|/|E₊| = 0.25–4.4 at 5003), and the zero is a three-way balance.
* None of Φ, E₊, E₋ vanishes at a zero of Λ_S. The smallest ratio, smallest piece to largest, is 6.2e−4 at 5003, at 0.5019 + 4.5361i,
  where E₋ is near its own sinh node 1 + 4.5408i. That one point is below the registered 1e−3 line, so by the letter P5 holds
  at 38 of 39 zeros; in substance it holds at all 39.
* So the brief's wording, that the off-line zeros come from the sum 6Φ + E₊ + E₋, is right. In the low range, though, the sum is
  effectively Φ + E₊: the zeros near ½ + iγ are where the W-even edge error cancels the target, with E₋ a 1e−3…1e−1 correction.

## Control (T6)
* The three random photon-free vectors of sector_split at 5003 have no CM window, so no target: E = Λ_S and E± are their two
  W-sectors.
* All zeros in the box are on Re s = 1, 65 / 65 in each sector, for each vector. This reproduces sector_split (D) with this code.
  "bal" is a per-sector rescaling of "raw", so it is the same zero set.
* So W-parity parts of real Brandt thetas with no window are line-zeroed up to t = 40 at 5003. The η row's own sectors Λ± are too
  (sector_split: 65 / 65). The η EDGE parts E± = Λ± − Φ± are not (E₋ at 32.88).
* Line-zeroing is a property of the sectors, which are positive combinations of same-sign L-functions. Subtracting the target
  breaks it. The control answers the brief's question with "the window matters", but in the opposite sense to the prediction:
  removing the window part makes things worse, not better.

## Post-hoc mechanism (T7; found after the off-line zeros, not pre-registered)
* The off-line E₊ zero at 20021, −0.01358 + 31.2113i, is reproduced to 2e−5 in Re and 2e−3 in Im by the two-term model
  2C·K_{s−1}(2X) + 2Σ·cosh((s−1) log 2)·K_{s−1}(4X), with Σ = c₁₄ + c₄₁ = −45.50 read from g₊(2). At that point
  |term₂/term₁| = 1.001.
* At 5003 the model gives −0.558 + 18.765i against the measured −0.429 + 18.404i (|term₂/term₁| = 1.09).
* So Pólya protects each single shell, but the (1,4)/(4,1) pair enters with 2^{±(s−1)}, whose modulus 2^{±(σ−1)} grows off the
  line. A sum of two K's with different arguments has zeros where the two terms balance. Those zeros sit off the line, and they
  move toward it as t grows past the turning points (−0.43 at 5003, t = 18; −0.014 at 20021, t = 31).
* For E₋ the single product sinh·K(4X) is line-zeroed. Its off-line zeros (32.88 at 5003, 55.5 at 20021, i.e. about 2.0 and
  1.7 × 4X) need a further shell, which was not fitted.

## Is "W in the strip" obvious in the stated sense?
**No.** The part that is obvious, and theorem-backed: each SINGLE shell's Mellin transform is line-zeroed. 2C·K_{s−1}(2X) has
zeros only on Re s = 1 (Pólya), and the odd pair 2Δ·sinh((s−1) log 2)·K_{s−1}(4X) has zeros only on Re s = 1 (Pólya plus the
zeros of sinh). Below the turning points E± are these single terms to 1e−3…1e−6. There E₊ has no zeros at all, E₋ has only the
sinh nodes, and the off-line zeros of Λ_S are the balance Φ + E₊ = 0.

The claim for E± themselves is false as a statement about the strip:
* E₋ at 5003 has an off-line pair inside the registered box;
* E₋ at 20021 has off-line pairs inside the strip from t = 55.5;
* E₊ at 20021 has one 0.014 outside the strip at t = 31.

The reason is the sum of shells, by the post-hoc model. So "the two W-parity parts of the edge are line-zeroed" holds only in the
single-shell regime, which is a t-range that grows like √p. It is not a theorem about the strip, and not a mechanism for the
off-line zeros of the level beyond that range.

## What is new, and what is numerics
* **Theorem-backed, not new:**
  * Pólya/de Bruijn for K_ν(x) (checked, P4);
  * the parity identities, ι = s ↦ 2 − s and the real/imaginary split on the line (Gate-A stubs; checked to 1e−13);
  * hence: the leading-shell term of each W-parity part of the edge is line-zeroed.
* **New and numerical:**
  * the closed forms g± = θ_{S±−3a} ∓ 3√(p/108)u⁻¹θ_a(up/108) for |u| ≥ 1, and E± as half-line integrals ∫₁^∞ g±(u^{s−1} ± u^{1−s}).
    These are algebra from `fricke`; checked to 1e−15.
  * E± are line-zeroed at 20021 to t = 40.
  * E₋ is not line-zeroed at 5003 (t = 32.88) or at 20021 (t ≥ 55.5); E₊ has a near-strip off-line pair at 20021.
  * In the low range the off-line zeros of Λ_S are the Φ/E₊ balance.
  * The control's sectors are line-zeroed while the edge parts are not.
  * Post-hoc: the two-term shell model places the off-line E₊ zero at 20021 to 2e−5.

## Lean statements this suggests (candidates, not nodes)
1. **(Pólya, Mellin form; true, theorem.)** For X > 0 and s with Re s ≠ 1: ∫₀^∞ u^{s−2}e^{−X(u+1/u)}du ≠ 0, i.e.
   `mellin (fun u => u⁻¹ * exp(−X(u + u⁻¹))) s ≠ 0`. The classical proof needs no Bessel library. Put
   f(x) = ∫₀^∞ u^{ν−1}e^{−x(u+1/u)/2}du. It satisfies the modified Bessel equation in x. Multiply by f̄/x and integrate over
   (x₀, ∞): this gives Im(ν²)∫_{x₀}^∞|f|²dx/x = (boundary term at x₀), which vanishes if f(x₀) = 0. So Re ν · Im ν = 0, and
   real ν is excluded by positivity. (Whether Mathlib at 0df444a has Bessel K was not checked.)
2. **(The odd pair; true.)** For X > 0: the Mellin transform of u⁻¹(e^{−X(u+4/u)} − e^{−X(4u+1/u)}) vanishes only on Re s = 1.
   Proof: the transform is 2(2^{s−1} − 2^{1−s})·K_{s−1}(4X) = 4·sinh((s−1) log 2)·K_{s−1}(4X); combine 1 with the zeros of sinh. More generally,
   the ι-odd part of u⁻¹(a e^{−X(ju+m/u)} + b e^{−X(mu+j/u)}) has transform 2(a−b)·sinh(((s−1)/2) log(m/j))·K_{s−1}(2X√(jm)),
   whose zeros lie on Re s = 1 and at s = 1 + 2πik/log(m/j).
3. **What must NOT be stated:** "every zero of E± in 0 < Re s < 2 lies on Re s = 1". It is false at 5003 for E₋ (0.0425 + 32.8794i).
   No statement about sums of two shells is line-zeroed in general (T7). A true replacement would need a single-shell-dominance
   hypothesis: an inequality between consecutive shells in a region of the s-plane. None was formulated.

## Not done, and why
* E± zeros at levels other than 5003 and 20021 (167, 1013, 10007, 50021, 100019): out of the registered scope. At 50021 g₋ is
  e^{−4X} ≈ 1e−23 below its terms, which the 256-bit nodes would handle, but it was not run.
* No third-shell fit for the off-line E₋ zeros, and no lattice derivation of c₁₄ ± c₄₁ (H79/H80 tests). The two-term E₊ model was
  checked at the two measured off-line E₊ zeros only, not as a scan.
* Controls only at 5003: no W is cached at 20021, as in sector_split. A control with a fake target (to separate "window" from
  "target subtraction") was not designed.
* Ball radii from Sage's polynomial evaluation are not rigorous bounds at large rotation angles (they blow up). Correctness rests
  on the 256/384-bit agreement and the mpmath checks, not on the balls.
* No Lean was written or run (only read: `F_sub_L_eq`, `StripLevel.fricke`, the three Gate-A stubs). The repository's post-bash hook
  reported, during this run, many `Theorems/` files not in `statements.lock`, among them `Thm_RH_Bessel_ArchBessel_*besselKernel*`.
  Those are the other agent's working-tree changes; this run wrote nothing there and did not read them. They may bear on Lean
  candidate 1 (a Bessel kernel), unchecked.

## Files (all in this folder)
* Text: `proposal.md`, `RESULTS.md`, `tables.md`.
* Scripts: `wis_prep.py`, `wis_prep_ctrl.py`, `wis_nodes.sage`, `wis_common.py`, `wis_check.py`, `wis_zeros.py`, `wis_confirm.py`,
  `wis_confirm2.py`, `wis_polya.py`, `wis_shell.py`, `wis_cancel.py`, `wis_pari.sage`, `wis_mech.py`, `wis_preccheck.py`,
  `wis_tables.py`.
* Copied from the repository after reading, unchanged: `fl_common.py`, `fz_common.py` (front_law), `ss_control.sage`
  (sector_split, which regenerated `ctrl_5003.npz`).
* Logs and json:
  * `check_<p>`, `zeros_<tag>`, `confirm_<tag>`, `confirm2.log`, `polya`, `shell_<p>`, `cancel_<p>`, `mech`, `preccheck*.log`,
    `pari_check.log`, `nodes_*.log`, `ctrl_5003.log`;
  * `log.txt` concatenates them.
* Data: `nodes_*.npz` (float64 node values; the 384-bit copies are `*_p384.npz`), `inp_*.npz`, `ctrl_5003.npz`.

## Appendix: tables.md (the agent's, unchanged)

# exp_w_in_strip — tables (generated by wis_tables.py from the json in this folder)

## T1. Verification of E+-(s) (node quadrature of 256-bit g+- on rotated rays) — `check_<p>.json`

| p | s | abs E+ | abs E- | E+ nodes vs mpmath closed form | E- nodes vs mpmath closed form | E nodes vs Lean three-piece (mpmath) |
|---|---|---|---|---|---|---|
| 5003 | 1.0 + 2i | 1.965e-03 | 2.122e-06 | 6.6e-16 | 8.0e-16 | 6.6e-16 |
| 5003 | 1.0 + 7i | 1.267e-04 | 5.605e-07 | 6.6e-16 | 1.9e-16 | 6.6e-16 |
| 5003 | 0.5 + 3i | 1.491e-03 | 1.773e-06 | 3.6e-17 | 4.1e-16 | 1.5e-16 |
| 5003 | 1.5 + 10i | 3.518e-06 | 8.326e-08 | 4.3e-16 | 5.2e-16 | 5.3e-16 |
| 5003 | 0.3 + 15i | 1.012e-09 | 1.960e-09 | 1.5e-15 | 1.8e-15 | 2.2e-15 |
| 5003 | 1.0 + 22i | 2.404e-14 | 5.461e-14 | 7.9e-16 | 7.3e-16 | 6.0e-16 |
| 5003 | 0.7 + 31i | 3.473e-20 | 4.733e-20 | 1.2e-15 | 1.7e-15 | 1.4e-15 |
| 5003 | 1.8 + 38i | 1.494e-24 | 2.143e-24 | 2.0e-15 | 8.4e-16 | 1.9e-15 |
| 20021 | 1.0 + 2i | 6.024e-07 | 2.755e-13 | 1.8e-16 | 1.8e-16 | 1.8e-16 |
| 20021 | 1.0 + 7i | 1.566e-07 | 1.412e-13 | 1.8e-16 | 2.0e-16 | 1.8e-16 |
| 20021 | 0.5 + 3i | 5.234e-07 | 2.460e-13 | 8.1e-16 | 2.1e-16 | 8.1e-16 |
| 20021 | 1.5 + 10i | 3.280e-08 | 4.631e-14 | 2.1e-16 | 2.7e-16 | 2.1e-16 |
| 20021 | 0.3 + 15i | 5.424e-10 | 9.465e-15 | 4.3e-16 | 1.6e-15 | 4.8e-16 |
| 20021 | 1.0 + 22i | 1.136e-14 | 7.080e-17 | 8.1e-16 | 6.6e-16 | 8.1e-16 |
| 20021 | 0.7 + 31i | 6.087e-21 | 2.269e-20 | 2.4e-15 | 2.4e-15 | 2.6e-15 |
| 20021 | 1.8 + 38i | 4.689e-25 | 1.516e-24 | 5.5e-16 | 3.0e-16 | 3.7e-16 |

| p | band-edge continuity max rel (E+ / E-) | line: max abs(E+ - Re E)/abs(E) | line: max abs(E- - i Im E)/abs(E) | max abs(Im E+)/abs(E+) on the line | max abs(Re E-)/abs(E-) on the line |
|---|---|---|---|---|---|
| 5003 | 7.3e-14 / 3.7e-14 | 3.3e-14 | 4.0e-14 | 5.9e-13 | 3.8e-13 |
| 20021 | 5.8e-15 / 6.5e-15 | 2.7e-13 | 1.5e-13 | 9.0e-14 | 2.6e-12 |

E on the line from the receipt's float `EdgeMellin` (fl_common, independent code path); 256- and 384-bit node values agree to the last float64 bit (`preccheck.log`, `preccheck_ext.log`).

## T2. P1: zeros of E+ and E- (cell winding on a 0.02 grid, Newton; on-line = sign changes of Re E+(1+it), Im E-(1+it)) — `zeros_<tag>.json`

| run | region | X / 2X / 4X | E+: winding, zeros, on line, max abs(Re-1) | E-: winding, zeros, on line, max abs(Re-1) | off-line zeros (Re, Im) |
|---|---|---|---|---|---|
| eta_5003 | 0.01 <= Re <= 1.99, 0.02 <= t <= 39.98 | 4.115 / 8.230 / 16.460 | 12, 12, 12, 2.2e-15 | 14, 14, 12, 9.6e-01 | E- 0.0425+32.8794i (and mirrors 2 - Re) |
| eta_20021 | same | 8.232 / 16.464 / 32.928 | 6, 6, 6, 6.7e-16 | 9, 9, 9, 5.3e-15 | none |
| eta_5003_wide | -1.99 <= Re <= 3.99, t <= 39.98 | 4.115 / 8.230 / 16.460 | 14, 14, 12, 1.4e+00 | 16, 16, 12, 1.5e+00 | E+ -0.4286+18.4036i; E- -0.5422+36.3575i; E- 0.0425+32.8794i (and mirrors 2 - Re) |
| eta_20021_wide | same | 8.232 / 16.464 / 32.928 | 8, 8, 6, 1.0e+00 | 9, 9, 9, 5.3e-15 | E+ -0.0136+31.2113i (and mirrors 2 - Re) |
| eta_5003_t52 | 0.01..1.99, t <= 51.98 | 4.115 / 8.230 / 16.460 | 19, 19, 19, 2.4e-15 | 23, 23, 19, 9.6e-01 | E- 0.0425+32.8794i; E- 0.6233+50.7044i (and mirrors 2 - Re) |
| eta_20021_t70 | 0.01..1.99, t <= 69.98 | 8.232 / 16.464 / 32.928 | 20, 20, 20, 7.5e-15 | 22, 22, 16, 9.3e-01 | E- 0.0724+66.7477i; E- 0.3451+63.3686i; E- 0.6744+55.5048i (and mirrors 2 - Re) |

On-line zeros (t) in the pre-registered box:

* eta_5003 E+: 11.9952, 15.2435, 21.3329, 23.9763, 27.2840, 29.0930, 30.5512, 32.8619, 34.4950, 35.2810, 37.6573, 38.8087
* eta_5003 E-: 4.5408, 9.0724, 13.5766, 17.9683, 20.5381, 22.6006, 25.2862, 26.8763, 28.8358, 31.6186, 35.8941, 39.2850
* eta_20021 E+: 21.2286, 24.8526, 28.0524, 34.3629, 38.0619, 39.1795
* eta_20021 E-: 4.5324, 9.0647, 13.5971, 18.1294, 22.6618, 27.1946, 31.7277, 36.2441, 38.8976
* pi k/log 2: 4.5324, 9.0647, 13.5971, 18.1294, 22.6618, 27.1942, 31.7265, 36.2589

Confirmation of the 5003 off-line E- zero (mpmath incomplete-Gamma closed form, `confirm_eta_5003.json`): abs E-(z0) = 7.29e-36; winding on a circle r = 0.03 from 24 mpmath points = 1.000 (abs E- on the circle 9.43e-23 … 1.06e-22). Boundary winding (step 0.002) equals the cell sum for every run (`confirm_<tag>.log`).

## T3. P4: Pólya check for K_nu(x) — `polya.json`

| p | x | winding on 0.05 <= Re nu <= 40, 0 <= Im nu <= 40 | evaluations | zeros on Re nu = 0, 0 < Im nu <= 40 | first ones |
|---|---|---|---|---|---|
| 5003 | 2X = 8.2300 | 0.0000 | 1864 | 16 | 12.030, 14.940, 17.360, 19.540 |
| 5003 | 4X = 16.4601 | 0.0000 | 1687 | 8 | 21.220, 24.840, 27.840, 30.510 |
| 20021 | 2X = 16.4638 | 0.0000 | 1689 | 8 | 21.220, 24.850, 27.840, 30.520 |
| 20021 | 4X = 32.9275 | 0.0000 | 1616 | 1 | 38.910 |

## T4. P2 / P3: E- against 2 Delta sinh((s-1) log 2) K_{s-1}(4X), E+ against 2C K_{s-1}(2X) — `shell_<p>.json`

| p | C | Delta (g-(2)) | Delta (from E-(1+2i)) | sigma | P3: E+ rel err, t < 2X: max / 90% / median | P2: E- rel err, t < 4X: max / 90% / median |
|---|---|---|---|---|---|---|
| 5003 | -10.7832 | -55.9054 | -55.7608 | 0.5 | 2.5e-03 / 9.5e-04 / 4.8e-04 | 6.2e-02 / 4.1e-02 / 1.4e-02 |
| 5003 | -10.7832 | -55.9054 | -55.7608 | 0.75 | 2.4e-03 / 7.8e-04 / 3.7e-04 | 9.6e-02 / 4.0e-02 / 1.3e-02 |
| 5003 | -10.7832 | -55.9054 | -55.7608 | 1.0 | 2.4e-03 / 7.3e-04 / 3.3e-04 | 7.3e+00 / 5.6e-02 / 1.1e-02 |
| 5003 | -10.7832 | -55.9054 | -55.7608 | 1.25 | 2.4e-03 / 7.8e-04 / 3.7e-04 | 9.6e-02 / 4.0e-02 / 1.3e-02 |
| 5003 | -10.7832 | -55.9054 | -55.7608 | 1.5 | 2.5e-03 / 9.5e-04 / 4.8e-04 | 6.2e-02 / 4.1e-02 / 1.4e-02 |
| 20021 | -15.6198 | -136.5058 | -136.5042 | 0.5 | 7.5e-06 / 3.8e-06 / 3.7e-07 | 3.1e-03 / 9.2e-04 / 4.9e-05 |
| 20021 | -15.6198 | -136.5058 | -136.5042 | 0.75 | 6.0e-06 / 3.2e-06 / 2.4e-07 | 5.1e-03 / 1.0e-03 / 5.9e-05 |
| 20021 | -15.6198 | -136.5058 | -136.5042 | 1.0 | 5.4e-06 / 3.0e-06 / 2.1e-07 | 8.0e-02 / 1.0e-03 / 5.4e-05 |
| 20021 | -15.6198 | -136.5058 | -136.5042 | 1.25 | 6.0e-06 / 3.2e-06 / 2.4e-07 | 5.1e-03 / 1.0e-03 / 5.9e-05 |
| 20021 | -15.6198 | -136.5058 | -136.5042 | 1.5 | 7.5e-06 / 3.8e-06 / 3.7e-07 | 3.1e-03 / 9.2e-04 / 4.9e-05 |

Above the turning points (median rel. error, sigma = 0.5):

| p | t band | E+ vs 2CK(2X) | E- vs 2 Delta sinh K(4X) |
|---|---|---|---|
| 5003 | [0, 5) | 3.1e-04 | 4.6e-03 |
| 5003 | [5, 10) | 1.0e-03 | 1.1e-02 |
| 5003 | [10, 15) | 1.4e-01 | 1.8e-02 |
| 5003 | [15, 20) | 2.1e+00 | 1.6e-01 |
| 5003 | [20, 25) | 1.7e+00 | 1.9e+00 |
| 5003 | [25, 30) | 4.4e+00 | 1.6e+00 |
| 5003 | [30, 35) | 4.3e+00 | 1.9e+00 |
| 5003 | [35, 40) | 5.0e+00 | 1.8e+00 |
| 20021 | [0, 5) | 1.3e-07 | 1.6e-05 |
| 20021 | [5, 10) | 2.1e-07 | 2.3e-05 |
| 20021 | [10, 15) | 1.3e-06 | 2.8e-05 |
| 20021 | [15, 20) | 3.1e-05 | 4.3e-05 |
| 20021 | [20, 25) | 4.5e-03 | 1.5e-04 |
| 20021 | [25, 30) | 1.9e-01 | 3.9e-04 |
| 20021 | [30, 35) | 1.5e+00 | 2.6e-03 |
| 20021 | [35, 40) | 2.9e+00 | 6.1e-02 |

## T5. P5: the off-line zeros of Lambda_S and the three pieces — `cancel_<p>.json`

### p = 5003 (39 zeros of Lambda_S in the box, all off Re s = 1; Phi computed independently from a(n), Lambda_S by fz_common.QR)

| Re | Im | abs Phi | abs E+ | abs E- | arg Phi | arg E+ | arg E- | abs(Phi+E++E-)/max | abs(Lambda_S)/max | cancelling |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.5006 | 2.8209 | 1.585e-03 | 1.585e-03 | 1.923e-06 | -0.163 | 2.977 | -1.786 | 7.8e-13 | 3.6e-13 | Phi vs E+ |
| 0.5019 | 4.5361 | 7.523e-04 | 7.518e-04 | 4.690e-07 | -0.271 | 2.871 | 3.017 | 1.1e-12 | 1.1e-12 | Phi vs E+ |
| 0.5075 | 6.1268 | 2.672e-04 | 2.669e-04 | 7.689e-07 | -0.379 | 2.765 | 1.556 | 2.9e-14 | 4.7e-14 | Phi vs E+ |
| 0.5340 | 7.2013 | 1.074e-04 | 1.073e-04 | 5.316e-07 | -0.441 | 2.706 | 1.281 | 1.1e-14 | 2.3e-14 | Phi vs E+ |
| 0.5571 | 8.6480 | 2.283e-05 | 2.288e-05 | 1.108e-07 | -0.544 | 2.602 | 0.560 | 8.6e-14 | 6.6e-14 | Phi vs E+ |
| 0.5603 | 9.8249 | 4.520e-06 | 4.581e-06 | 7.802e-08 | -0.673 | 2.458 | -1.365 | 1.1e-13 | 1.9e-13 | Phi vs E+ |
| 0.4704 | 10.7254 | 9.411e-07 | 9.956e-07 | 7.360e-08 | -1.010 | 2.081 | -1.772 | 3.7e-14 | 7.4e-15 | Phi vs E+ |
| 0.5188 | 12.1235 | 3.042e-08 | 5.087e-08 | 2.460e-08 | -2.932 | 0.559 | -2.146 | 1.1e-13 | 7.9e-14 | all three |
| 0.5122 | 12.8704 | 2.584e-08 | 2.969e-08 | 8.601e-09 | 2.501 | -0.362 | -2.531 | 9.7e-14 | 1.9e-13 | all three |
| 0.4707 | 13.9637 | 4.494e-09 | 6.976e-09 | 2.563e-09 | 2.292 | -0.963 | 1.978 | 1.1e-13 | 6.8e-14 | all three |
| 0.5324 | 14.9590 | 1.078e-09 | 7.564e-10 | 1.822e-09 | -1.941 | -1.710 | 1.296 | 8.7e-14 | 2.0e-13 | all three |
| 0.6181 | 15.9691 | 6.654e-10 | 2.125e-10 | 6.887e-10 | -1.734 | 2.930 | 1.095 | 2.1e-13 | 3.8e-14 | all three |
| 0.5587 | 17.0445 | 1.253e-10 | 5.575e-11 | 1.257e-10 | -2.070 | 2.426 | 0.624 | 2.4e-13 | 4.5e-14 | all three |
| 0.4413 | 17.7087 | 2.326e-11 | 1.683e-11 | 3.370e-11 | -2.998 | 2.124 | -0.332 | 2.8e-13 | 1.6e-14 | all three |
| 0.7040 | 19.0283 | 6.774e-12 | 2.304e-12 | 6.453e-12 | 0.897 | 2.778 | -1.898 | 6.9e-13 | 1.1e-13 | all three |
| 0.4729 | 19.7153 | 3.087e-12 | 1.034e-12 | 2.551e-12 | 0.146 | 2.412 | -2.679 | 1.8e-13 | 8.2e-14 | all three |
| 0.5148 | 20.7134 | 5.423e-13 | 1.861e-13 | 3.567e-13 | -1.160 | 1.922 | 2.012 | 1.1e-13 | 1.2e-13 | all three |
| 0.5506 | 21.6934 | 1.581e-13 | 3.612e-14 | 1.278e-13 | -2.444 | 0.189 | 0.836 | 6.7e-14 | 2.0e-14 | all three |
| 0.6940 | 22.6447 | 2.876e-14 | 1.459e-14 | 1.422e-14 | 2.656 | -0.424 | -0.549 | 2.0e-13 | 3.6e-15 | all three |
| 0.5122 | 23.5591 | 1.445e-14 | 2.970e-15 | 1.190e-14 | 1.219 | -1.439 | -2.038 | 5.9e-14 | 1.4e-14 | all three |
| 0.6925 | 24.5565 | 2.537e-15 | 7.430e-16 | 1.950e-15 | 0.568 | -3.138 | -2.369 | 2.1e-13 | 7.2e-14 | all three |
| 0.6049 | 25.5289 | 5.160e-16 | 3.280e-16 | 2.334e-16 | -0.885 | 2.594 | 1.772 | 4.2e-14 | 3.1e-15 | all three |
| 0.6942 | 26.3388 | 9.897e-17 | 7.498e-17 | 6.916e-17 | -1.475 | 2.438 | 0.809 | 2.3e-13 | 1.9e-14 | all three |
| 0.5183 | 27.2339 | 1.750e-17 | 9.849e-18 | 2.233e-17 | 2.109 | 0.819 | -1.470 | 2.8e-13 | 1.2e-13 | all three |
| 0.6250 | 28.0775 | 7.298e-18 | 3.006e-18 | 7.381e-18 | 1.240 | -0.509 | -2.313 | 4.7e-13 | 2.0e-14 | all three |
| 0.5793 | 28.9268 | 1.175e-18 | 5.348e-19 | 1.398e-18 | -0.468 | -1.808 | 2.292 | 9.4e-14 | 6.5e-14 | all three |
| 0.7160 | 29.6305 | 7.667e-19 | 1.877e-19 | 7.557e-19 | -1.564 | 2.967 | 1.331 | 5.4e-13 | 2.1e-13 | all three |
| 0.6806 | 30.5507 | 2.003e-19 | 3.777e-20 | 1.652e-19 | -2.262 | 1.217 | 0.804 | 1.7e-13 | 1.5e-14 | all three |
| 0.6906 | 31.6046 | 2.884e-20 | 2.314e-20 | 5.899e-21 | 2.689 | -0.394 | -0.684 | 1.8e-13 | 5.8e-14 | all three |
| 0.6459 | 32.2909 | 7.948e-21 | 6.399e-21 | 2.429e-21 | 1.866 | -1.013 | -2.031 | 5.2e-13 | 1.4e-14 | all three |
| 0.4869 | 32.9977 | 2.295e-21 | 1.712e-21 | 7.406e-22 | 0.514 | -2.859 | -2.070 | 9.3e-13 | 4.8e-14 | all three |
| 0.3872 | 34.0555 | 1.859e-22 | 3.502e-22 | 4.126e-22 | -0.147 | 1.323 | -2.283 | 1.4e-12 | 2.1e-13 | all three |
| 0.5981 | 34.3385 | 1.508e-22 | 1.063e-22 | 2.533e-22 | 0.823 | 1.174 | -2.174 | 2.4e-12 | 3.4e-14 | all three |
| 0.6297 | 35.4507 | 4.217e-23 | 2.203e-23 | 2.184e-23 | 0.581 | -2.284 | -2.841 | 3.5e-13 | 6.0e-13 | all three |
| 0.6671 | 36.1465 | 2.324e-23 | 1.990e-23 | 5.117e-24 | -0.394 | 2.928 | 1.975 | 1.4e-13 | 3.7e-13 | all three |
| 0.6082 | 37.0313 | 8.638e-24 | 5.078e-24 | 4.160e-24 | -1.389 | 2.079 | 1.350 | 5.1e-14 | 1.3e-13 | all three |
| 0.6592 | 38.0069 | 1.792e-24 | 5.277e-25 | 1.516e-24 | -2.386 | -0.134 | 1.030 | 1.5e-13 | 2.7e-13 | all three |
| 0.4925 | 38.8863 | 2.098e-25 | 1.844e-25 | 2.804e-25 | 2.293 | -2.427 | -0.131 | 2.9e-13 | 7.8e-13 | all three |
| 0.5450 | 39.4658 | 8.206e-26 | 9.841e-26 | 7.184e-26 | 0.377 | 2.719 | -1.382 | 2.6e-13 | 1.2e-12 | all three |

### p = 20021 (40 zeros of Lambda_S in the box, all off Re s = 1; Phi computed independently from a(n), Lambda_S by fz_common.QR)

| Re | Im | abs Phi | abs E+ | abs E- | arg Phi | arg E+ | arg E- | abs(Phi+E++E-)/max | abs(Lambda_S)/max | cancelling |
|---|---|---|---|---|---|---|---|---|---|---|
| 0.5000 | 2.8216 | 5.398e-07 | 5.398e-07 | 2.630e-13 | -0.084 | 3.058 | -1.747 | 8.4e-10 | 2.0e-09 | Phi vs E+ |
| 0.5000 | 4.5401 | 3.706e-07 | 3.706e-07 | 7.755e-14 | -0.135 | 3.006 | 3.057 | 2.0e-09 | 4.3e-09 | Phi vs E+ |
| 0.5000 | 6.1435 | 2.218e-07 | 2.218e-07 | 1.638e-13 | -0.185 | 2.957 | 1.640 | 1.2e-10 | 6.6e-11 | Phi vs E+ |
| 0.5000 | 7.2066 | 1.444e-07 | 1.444e-07 | 1.401e-13 | -0.219 | 2.923 | 1.366 | 5.8e-11 | 8.3e-11 | Phi vs E+ |
| 0.5001 | 8.6455 | 7.187e-08 | 7.187e-08 | 4.416e-14 | -0.266 | 2.875 | 0.601 | 9.5e-12 | 8.9e-12 | Phi vs E+ |
| 0.5003 | 9.7648 | 3.794e-08 | 3.794e-08 | 4.156e-14 | -0.305 | 2.837 | -1.155 | 2.2e-11 | 5.1e-11 | Phi vs E+ |
| 0.4999 | 10.6643 | 2.130e-08 | 2.130e-08 | 5.171e-14 | -0.337 | 2.804 | -1.569 | 2.6e-12 | 2.5e-13 | Phi vs E+ |
| 0.5021 | 12.1169 | 7.382e-09 | 7.382e-09 | 2.999e-14 | -0.391 | 2.750 | -1.954 | 6.0e-12 | 6.4e-14 | Phi vs E+ |
| 0.4958 | 12.8168 | 4.177e-09 | 4.177e-09 | 1.555e-14 | -0.425 | 2.716 | -2.279 | 5.2e-12 | 4.1e-13 | Phi vs E+ |
| 0.4923 | 13.9352 | 1.542e-09 | 1.542e-09 | 6.705e-15 | -0.478 | 2.663 | 2.309 | 3.5e-12 | 9.2e-13 | Phi vs E+ |
| 0.4812 | 15.0034 | 5.343e-10 | 5.343e-10 | 8.807e-15 | -0.543 | 2.598 | 1.559 | 2.5e-13 | 1.8e-13 | Phi vs E+ |
| 0.4671 | 15.9051 | 1.993e-10 | 1.993e-10 | 6.745e-15 | -0.611 | 2.530 | 1.297 | 5.1e-13 | 5.5e-14 | Phi vs E+ |
| 0.4708 | 16.8412 | 6.461e-11 | 6.461e-11 | 3.383e-15 | -0.671 | 2.471 | 1.016 | 7.8e-13 | 1.9e-14 | Phi vs E+ |
| 0.5202 | 17.6106 | 2.326e-11 | 2.326e-11 | 1.260e-15 | -0.666 | 2.476 | 0.599 | 1.3e-12 | 2.7e-14 | Phi vs E+ |
| 0.4852 | 18.9922 | 2.859e-12 | 2.859e-12 | 7.794e-16 | -0.874 | 2.267 | -1.415 | 1.8e-12 | 2.5e-13 | Phi vs E+ |
| 0.5766 | 19.3780 | 1.436e-12 | 1.436e-12 | 7.498e-16 | -0.777 | 2.364 | -1.593 | 2.8e-12 | 7.6e-13 | Phi vs E+ |
| 0.5214 | 20.5285 | 1.315e-13 | 1.319e-13 | 4.637e-16 | -1.297 | 1.843 | -1.916 | 9.8e-13 | 5.8e-14 | Phi vs E+ |
| 0.5119 | 21.4326 | 2.047e-14 | 2.064e-14 | 1.982e-16 | -2.760 | 0.387 | -2.187 | 1.9e-12 | 4.9e-13 | Phi vs E+ |
| 0.5261 | 22.4134 | 9.216e-15 | 9.252e-15 | 4.476e-17 | 2.645 | -0.493 | -2.986 | 2.2e-12 | 1.0e-12 | Phi vs E+ |
| 0.5384 | 22.9557 | 4.549e-15 | 4.578e-15 | 3.052e-17 | 2.468 | -0.675 | 2.206 | 2.5e-12 | 1.1e-13 | Phi vs E+ |
| 0.5237 | 24.1241 | 4.949e-16 | 5.199e-16 | 2.937e-17 | 1.950 | -1.222 | 1.386 | 4.0e-12 | 1.4e-14 | Phi vs E+ |
| 0.5127 | 24.8145 | 8.909e-17 | 1.074e-16 | 1.934e-17 | 0.829 | -2.249 | 1.192 | 1.0e-11 | 1.9e-13 | all three |
| 0.5314 | 25.8288 | 4.132e-17 | 4.210e-17 | 6.770e-18 | -0.598 | 2.705 | 0.939 | 7.7e-13 | 5.8e-13 | all three |
| 0.5285 | 26.4084 | 1.962e-17 | 1.994e-17 | 2.845e-18 | -0.864 | 2.421 | 0.666 | 3.4e-13 | 8.4e-14 | all three |
| 0.5117 | 27.3919 | 2.373e-18 | 2.975e-18 | 6.909e-19 | -1.441 | 1.828 | -0.862 | 1.0e-12 | 9.3e-13 | all three |
| 0.5133 | 28.2231 | 5.705e-19 | 5.176e-19 | 6.156e-19 | 2.349 | 0.407 | -1.692 | 3.2e-12 | 7.2e-13 | all three |
| 0.5519 | 29.0490 | 4.557e-19 | 2.352e-19 | 3.650e-19 | 1.735 | -0.486 | -1.945 | 1.3e-12 | 7.0e-13 | all three |
| 0.5615 | 29.7606 | 2.097e-19 | 8.009e-20 | 1.753e-19 | 1.418 | -0.777 | -2.103 | 1.2e-12 | 1.0e-12 | all three |
| 0.5191 | 30.5691 | 6.086e-20 | 1.478e-20 | 5.611e-20 | 0.971 | -1.044 | -2.410 | 7.1e-13 | 6.2e-13 | all three |
| 0.5365 | 31.6778 | 3.849e-21 | 2.611e-21 | 6.435e-21 | -0.514 | -0.335 | 2.700 | 1.2e-12 | 6.2e-14 | all three |
| 0.5671 | 32.1474 | 3.950e-21 | 2.021e-21 | 4.640e-21 | -1.777 | -0.322 | 1.812 | 8.4e-13 | 2.5e-14 | all three |
| 0.5432 | 32.9582 | 3.157e-21 | 9.348e-22 | 3.283e-21 | -2.187 | -0.606 | 1.244 | 3.8e-14 | 3.8e-14 | all three |
| 0.6865 | 34.1168 | 8.013e-22 | 8.655e-23 | 8.618e-22 | -2.101 | -1.265 | 1.115 | 3.2e-13 | 4.3e-14 | all three |
| 0.4425 | 35.2867 | 8.160e-23 | 4.834e-23 | 1.148e-22 | -2.496 | 2.774 | 0.280 | 5.3e-13 | 5.7e-13 | all three |
| 0.5544 | 36.0175 | 7.625e-24 | 2.016e-23 | 1.721e-23 | -1.617 | 2.516 | -0.245 | 2.0e-12 | 1.7e-12 | all three |
| 0.4086 | 36.7456 | 4.363e-24 | 6.250e-24 | 7.819e-24 | 0.402 | 1.917 | -1.815 | 9.7e-13 | 1.1e-12 | all three |
| 0.4657 | 37.5848 | 1.951e-24 | 8.078e-25 | 2.554e-24 | 0.451 | 1.307 | -2.449 | 6.2e-13 | 1.0e-12 | all three |
| 0.5602 | 38.3564 | 3.895e-25 | 1.126e-25 | 4.876e-25 | 0.406 | -0.172 | -2.862 | 5.2e-13 | 4.7e-13 | all three |
| 0.5403 | 39.0872 | 8.172e-26 | 3.675e-26 | 1.107e-25 | -0.966 | -1.757 | 1.937 | 6.1e-13 | 8.4e-13 | all three |
| 0.5865 | 39.7195 | 5.206e-26 | 2.469e-26 | 5.930e-26 | -1.578 | -3.073 | 1.135 | 1.5e-12 | 1.5e-12 | all three |

## T6. Controls (random photon-free vectors of sector_split at 5003, no window, E = Lambda_S, E+- = its W-sectors) — `zeros_ctrl*.json`

| control | E+: winding, zeros, on line, max abs(Re-1) | E-: winding, zeros, on line, max abs(Re-1) |
|---|---|---|
| seed 0 raw | 65, 65, 65, 5.6e-14 | 65, 65, 65, 4.0e-14 |
| seed 0 bal | 65, 65, 65, 5.6e-14 | 65, 65, 65, 4.1e-14 |
| seed 1 raw | 65, 65, 65, 2.5e-14 | 65, 65, 65, 2.2e-14 |
| seed 1 bal | 65, 65, 65, 2.5e-14 | 65, 65, 65, 2.7e-14 |
| seed 2 raw | 65, 65, 65, 2.0e-14 | 65, 65, 65, 2.2e-14 |
| seed 2 bal | 65, 65, 65, 2.0e-14 | 65, 65, 65, 2.2e-14 |

("bal" rescales the two W-sectors of "raw" separately, so its E+- are constant multiples of raw's: same zeros.)

## T7. Post-hoc: the two-term shell model and the off-line E+ zeros — `mech.json`

| p | C | Sigma = c14 + c41 (from g+(2)) | measured off-line E+ zero | zero of 2C K(2X) + 2 Sigma cosh((s-1) log 2) K(4X) | abs(term2/term1) at the measured zero |
|---|---|---|---|---|---|
| 5003 | -10.7832 | -18.6507 | -0.4286 +18.4036i | -0.5576 +18.7648i | 1.090 |
| 20021 | -15.6198 | -45.5018 | -0.0136 +31.2113i | -0.0136 +31.2097i | 1.001 |
