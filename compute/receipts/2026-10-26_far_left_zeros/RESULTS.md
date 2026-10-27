VERDICT: positive

The verdict word is for the REGISTERED connection (LIVE_PROOF section 0.4 item 10 and hint H84, quoted verbatim in `proposal.md`; Tom, 2026-10-26: "is the far left windows just 2 and 3", "write it up in the notes unless you can find something else that connects"): **the far-left zeros of Λ_S are the zeros of the ideal-count series** P_D^{I5}(w) = Σ_{108n<2p} 2·r_K(108n − p)·n^{−w}, which needs no Brandt data. P1 PASS: all 23 zeros of the `dual_remainder` receipt in [5, 20] × (0, 1200] at p = 5003 are reproduced from the cached row to 1.2e−13 and the argument-principle count on the box is 23, so the receipt missed none there. P2 PASS: the I5 series (30 nonzero terms, n = 47 … 92) has exactly 23 zeros on the same box and every zero with Re w ≥ 8 is within 0.025 of a zero of the full row (pass line 0.5); the match improves with Re w. I5 itself, D(n) = 2·r_K(108n − p) for every n with 108n < 2p, holds over its whole range at the three cached levels (46, 185, 463 values, 0 mismatches, r_K against Sage 0 mismatches). **What the verdict word does not cover: "march left linearly in p", as registered, FAILS** (P3a FAIL; P3b, the scaled box added before the run, PASSES at 20021 and FAILS at 50021): the zeros scale with N₀ per residue class m₀ = 108N₀ − p, not uniformly in p, and the law found in its place (a rescaled limit, τ = w/N₀ → the zeros of the m₀ mod 108 component of the weight-1 theta series of ℤ[ω], error ∝ 1/N₀) is TEST, not registered. **The two-term heuristic Re w ≈ N₀·log|D(n+1)/D(n)| is NEG** (1 of 23 zeros within 0.5; the Newton polygon does not locate them) **and so is the polynomial approximation at 5003** (treating the series as a polynomial in e^{−w/N₀} puts every root at Re w 5.1 – 6.1 while the zeros reach 17.9; E1). The obstruction does not thin: the dominant single-zero weight on the cosine span is 8.3e13, 1.1e114, 4.5e113 at 5003, 20021, 50021. The Ward zeros at 2 and 3 are not involved: 2 and 3 enter only through the modulus 108 = 2²·3³ and the field ℚ(√−3).

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) The connection, "the far zeros are the zeros of the ideal-count series": TEST, positive (P1, P2).** F(w) = P_D(w)·N₀^w/D(N₀), P_D(w) = Σ_{n≥N₀} D_Sage(n) n^{−w} = −Σ D_Lean(n) n^{−w}; from the Lean's `fricke` and `completed` (read directly, `lean_declaration_file` returned "No declaration available") and `sector_split`'s sign, the zeros of Λ_S at s = 2 − w are the zeros of P_D. At 5003 on [5, 20] × (0, 1200]: winding 23 = located 23 on two grids (cells 1 × 10 and 0.75 × 7.3), the 23 receipt zeros reproduced to 1.2e−13, no extra zero, no real zero (F ≥ 1.65 on [4, 40]), floats against mpmath (dps 30, exact integer D) 1.1e−12; the I5 series: winding 23 = located 23, e.g. 9.461355 + 77.9145i against I5 9.439095 + 77.9258i (0.0250), 14.197638 + 145.5879i against 14.200179 + 145.5876i (0.0026), 12.113981 + 348.5965i against 12.115749 + 348.5956i (0.0020), 17.871024 + 759.6665i against 17.871131 + 759.6667i (0.0002), 5.276627 + 736.8718i against 5.511183 + 737.1091i (0.3336, the worst). Median |Δw| by Re w: 0.19 on [5, 6), 2.6e−3 on [10, 16), 2e−4 on [16, 20). At the higher levels the full row and the I5 series agree on 23 / 23 zeros at 20021 for Re w ≥ 19.8 (max 1.2e−5) and 46 / 46 at 50021 for Re w ≥ 20 (max 3.7e−5).
- **(2) I5 over its whole range: TEST (exact).** D(n) = 2·r_K(108n − p) for every n ≥ N₀ with 108n < 2p at 5003, 20021, 50021: 46, 185, 463 values, 0 mismatches; the numpy sieve for r_K agrees with Sage (`ideals_of_bdd_norm` for m ≤ 3000, divisor sums at 2000 random m ≤ 4.5e6 and at every m of the I5 ranges), r_K(73), r_K(67), r_K(91) = 2, 2, 4. This extends `gross_waldspurger`'s I5 at these three levels from the first window break to every n of the range (that receipt checked every n of the range at 174 primes, and the cached rows at the three levels). The range is 108n < 2p, one term shorter than the brief's N₀ ≤ n < 2N₀ (n = 2N₀ − 1 = 93, 371, 927 is not in it).
- **(3) "March left linearly in p": NEG as registered; a law per residue class m₀ = 108N₀ − p instead (TEST).** P3a (box [5, 20] × (0, 1200·N₀/47]): count 23, 76, 202; median Re w 7.35, 7.66, 8.62 (÷N₀: 0.156, 0.041, 0.019); mean spacing 52, 62, 59 (÷2πN₀: 0.177, 0.053, 0.020): a constant density of about 1/55 per unit height on a fixed band at all three levels; FAIL (the proposal had stated the first clause could not pass on a band capped at Re w = 20). P3b (scaled box [5N₀/47, 32N₀/47] × (0, 1200N₀/47]): 20021 PASS (23 zeros, spacing/2πN₀ 0.177 as at 5003, median τ up 11 %); 50021 FAIL (5 zeros, spacing/2πN₀ 0.81), because m₀ = 91 = 7·13 gives D(N₀) = 8 against neighbours of 4, the leading term dominates, the limit object for m₀ = 91 has no zero with Re τ > 0.084, and 41 zeros sit left of the scaled box in [20, 49.4]. The zero-free bound x_max/N₀ = 0.6235, 0.6251, 0.3484 tracks each class's limit 0.600, 0.619, 0.346: no zeros with Re s < 2 − x_max = −27.3, −114.3, −159.6.
- **(4) Two-term heuristic and polynomial approximation: NEG (E1).** N₀·log|D(n+1)/D(n)| on the I5 range takes the values 13.52, 19.06, 32.58; 1 of the 23 zeros is within 0.5 (median distance 6.2); the Newton polygon of Σ c_k z^k gives 1.36 and 8.14. The linearised ideal-count polynomial Q(z) = Σ c_k z^k, w = −N₀ log z + 2πiN₀ℓ, gives 20 points at Re w 5.1 – 6.1, 1 of them within 1 of a zero: at N₀ = 47 the correction log(1 + k/N₀) ≠ k/N₀ is not small, it pushes the dominant zero 14.20 + 145.6i right by a factor 2.6 from its limit zero at Re τ = 0.116.
- **(5) The limit (E2, E2b): TEST (numerical, with a proof sketch).** On the I5 range D(N₀ + k)/D(N₀) = r_K(m₀ + 108k)/r_K(m₀) does not depend on p, (1 + k/N₀)^{−N₀τ} → e^{−kτ}, and the Brandt terms n ≥ 2N₀ are O(poly·2^{−N₀ Re τ}); so F(N₀τ) → Q_∞^{(m₀)}(e^{−τ}) = Σ_k r_K(m₀ + 108k) e^{−kτ}/r_K(m₀) on compacts of Re τ > 0, and by Hurwitz the rescaled zeros converge to its zeros. The sketch assumes I5 for every p (verified at three levels here and, at the first window break, at 174 primes in `gross_waldspurger`). Convergence measured: max |τ − τ_∞| from 0.32 to 0.0018 (m₀ = 73) and from 0.70 to 0.0013 (m₀ = 67) as N₀ goes 47 → 20000, halving per doubling (the m₀ = 73 entries at N₀ = 187 and 465 are 0.25 and 1.6, one limit zero not yet formed); all 18 admissible classes (p prime ≡ 2 mod 3 ⇒ m₀ ≡ 1 mod 6) have 8 – 20 limit zeros per period, largest Re τ from 0.084 (m₀ = 91) to 1.27 (m₀ = 25). The identification Q_∞ = (e^{τm₀/108}/6)·Σ_{α∈ℤ[ω], N(α) ≡ m₀ (108)} e^{−τN(α)/108} (the m₀ mod 108 component of the weight-1 theta series of ℤ[ω]) is the standard theta / ideal-count dictionary, checked here only through r_K. In s the zeros recede linearly in p along a class: s ≈ 2 + N₀·log z_j. Not zeros of ζ_{ℚ(ω)} or of a shifted Hecke L-series scaled.
- **(6) Window weights (P4): the obstruction worsens by ~100 orders of magnitude and is not monotone in p.** Dominant single-zero weight on the cosine span (M = 16), log10: 13.92 (s = −12.20 + 145.6i, 8.31e13), 114.06 (−56.03 + 406.9i), 113.65 (−59.20 + 4781.6i, mpmath dps 60); the weight code reproduces the receipt (8.31e13, 2.56e9, 4.49e8, 1.10e8) and the record's two 20021 zeros (6.9e13, 3.3e14). The dominant is only among the zeros located (heights ≤ 1200·N₀/47); float64 cannot resolve the high zeros' weights, the top candidates were recomputed in mpmath. The exploratory strip at 5003 (Re w ∈ [20, 29.3], Im ≤ 30000: 42 zeros reaching s = −25.1 by Im 4317) has O(1) or smaller weights and leaves the 5003 dominant unchanged.
- **(7) Photon control (P5): PASS.** The photon row's dual Σ S₀(n) n^{−w} (S₀(1) = 5.957, W fixes P₀, no window) has no zeros on the box, and none with Re w > 1.64: the far zeros belong to the window.
- **(8) "Is the far left windows just 2 and 3?" No.** The far-left zeros are not the Ward zeros at 2 and 3; they are the zeros of an elementary arithmetic object, the ideal counts of ℤ[ω] along the progression m ≡ −p mod 108, and the class m₀ of p sets where they sit. The obstruction to a uniform window positivity is this arithmetic object and grows with p.
- **(9) Lean candidates (none written; the agent's text).** (a) I5 as a statement `∀ n, N ≤ n → 108 * n < 2 * p → D_Lean n = -(2 * rK (108 * n - p))` with `rK m = Σ_{d ∣ m} χ₋₃(d)`; as a `StripLevel` field it would be an input like `dual_window`, as a theorem it needs the concrete Brandt module in Lean (absent); the r_K values are decidable (`Certificates/` candidates, e.g. r_K(73) = 2, r_K(91) = 4). (b) Its consequence that Λ_S has zeros with Re s ≤ 2 − c(m₀)·N₀, so statements that assume 0 ≤ β on all zeros, such as `TowerProbe.visible_zero_le`, fail at every large p and not only at 5003; this needs Hurwitz / Rouché, not in Mathlib in this form.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H84 (the far-left zeros are the ideal-count series; was UNTESTED):** TOUCHED. Positive for the connection (P1, P2), NEG for "Re w ≈ N₀·log|D(n+1)/D(n)|" and for "march left linearly in p" as stated (it holds per residue class m₀ in the scaling τ = w/N₀, and the dominant weight is not monotone in p).
- **H78 (the S₃ structure, D(N₀) = 2·r_K(108N₀ − p)):** line added, status unchanged (UNTESTED for its moment reading): I5 holds over its whole range 108n < 2p at 5003, 20021, 50021; the k ≥ 2 terms (n ≥ 2N₀) are still not pinned down, and P2 shows they are not needed for Re w ≥ 8.
- **H82 (the balance Φ + E₊ = 0):** line added, status unchanged: a different range of zeros; the far-left zeros are zeros of the dual series at Re w ≥ 5 (Re s ≤ −3) and are not the strip zeros the balance describes.
- **H85 (new, UNTESTED for the theta identification and for I5 beyond the three levels):** the far-left zeros of Λ_S are the zeros of Σ 2r_K(108n − p) n^{−w}; in the scaling τ = w/N₀ they converge to the zeros of the m₀ mod 108 component of the weight-1 theta series of ℤ[ω]; the obstruction to a uniform window positivity is this arithmetic object and grows with p.

## Packaging notes (not part of the agent's text)
- **Rerun at packaging.** (1) The driver `compute/sage/far_left_zeros.py` (a `.py`: Python / numpy / mpmath, Sage only for r_K), run with `sage -python` from the repository root in 33.5 s: `CHEAP PART at p = 5003, 20021, 50021: hold` (6 items: rows, I5 over its range with 46 / 185 / 463 values and 0 mismatches, r_K against Sage, P1 on two grids, floats against mpmath, P2). Its `zeros_P1_eta_5003.json`, `zeros_P1_eta_5003_grid2.json`, `zeros_P2_i5_5003.json` equal the agent's **bit for bit** (every zero, every residual, the stats; only `seconds` differs) and its `mpcheck_*.json` are equal (`data/rerun_driver/`). (2) The agent's own scripts, the kept final copies, were run in a work folder from the same rows: every `zeros_*.json` (the boxes at 5003, 20021 and 50021, the six 50021 height chunks and their merge included), `weights_*.json`, `weights_mp_*.json`, `mpcheck_*.json`, `limit_E2.json`, `qinf_classes.json` and `analysis.json` equals the agent's, `tables.md` is **byte-identical**, and every log equals the agent's after removing the time stamps, except as listed in `data/rerun_packaging.txt` (the 3-line `log_P1_eta_5003_grid2.txt`, the seconds in `log_merge_50021.txt`, and the validation run's `weights_test_5003.json` and log, whose old version listed the zeros in another order and had no `reliable` field). The zero lists produced before `fl_core.py` and `fl_run.py` were last edited (20:57:31 and 20:58:54; the earlier versions are not kept) are reproduced by the final versions: nothing in the agent's numbers depends on the edit. Wall time of the rerun about 6 min (the 50021 chunks 3.7 min in parallel).
- **Residuals.** The agent's "residuals ≤ 4e−14 at 5003 and every scaled box; up to 1.2e−12 at heights ≈ 1e4 in the fixed windows at 20021 and 50021; |F|/Σ|terms| ≤ 5.5e−14 for all 1123 located zeros; 3 zeros just above the brief's 1e−12", checked in the json: 1123 is the count of entries in all `zeros_*.json` including the merged 50021 file (202) and the 20021 rerun (76); the distinct zeros located are 845; the entries above 1e−12 are 3 (the c5 chunk's zero at 1.2e−12 counted again in the merged file, and one I5 zero at 50021 at 1.1e−12), i.e. 2 distinct zeros; the maximum |F|/Σ|terms| is 5.5e−14 (E3). The maximum residual at 5003 is 2.2e−14 (full row) and 3.9e−14 (I5).
- **The agent's text against its json (nothing in the report is changed).** (a) The report's table row "[6, 8) | 9 | 1.1e−1 | 2.3e−1": the median over the nine zeros of [6, 8) is 1.29e−1 (the driver's log); 1.1e−1 is the median of the [7, 8) bin of `tables.md`; the maximum 2.3e−1 and n = 9 are right. (b) "A0 agrees with `forms_5003_19.json` to 15 digits": A0[0,1] to 1.3e−15 (0.29377588960289647 against 0.29377588960289610), A0[0,0] to 1.2e−14 relative (3.531494022875729 against 3.53149402287577072). (c) "30 / 114 / 274 terms" of the I5 series: confirmed (`fl_rows.i5_series`: 30, 114, 274 nonzero terms; the ranges have 46, 185, 463 values of n and r_K vanishes at the others). (d) "About 25 minutes of wall time" agrees with the file times (proposal 20:45:10, RESULTS.md 21:10:28; the first computation 20:48:01).
- **The one range difference from the brief.** I5 holds for 108n < 2p (the registered range); the brief's N₀ ≤ n < 2N₀ adds n = 2N₀ − 1 = 93, 371, 927, where 108n ≥ 2p. The driver prints, as information outside the rule, D(2N₀ − 1) against 2·r_K(108n − p): 2 and 2 at 5003, 4 and 4 at 20021, 0 and 0 at 50021 (equal at all three; no claim is made for n ≥ 2N₀ − 1).
- **What was registered and what was run.** P1, P2 as written (the pass lines 1e−6, 0.5, 1e−10 met); P3a run as written and read with the caveat the proposal stated in advance; P3b is the proposal's scaled box (added before the run); P4 as registered, with the saddle proxy and mpmath for the unresolved weights; P5 as registered. E1, E2 are exploratory in the proposal; E2b (all 18 classes) and E3 (the 5003 strip Re w ∈ [20, 29.3], Im ≤ 30000) were added during the run and are labelled so in the report; the killed first single-process attempt at the 50021 box is kept in `log.txt`.
- **Where things are.** Scripts: `compute/sage/far_left_zeros/` (README.md: run order, inputs, the hard-coded paths) and the driver `compute/sage/far_left_zeros.py`. json in `data/` (`zeros_*`, `weights_*`, `weights_mp_*`, `mpcheck_*`, `limit_E2`, `qinf_classes`, `analysis`); logs in `log.txt` (every log of the agent concatenated, with the file times); packaging: `data/rerun_driver/` (the driver's log, rule json and zero files), `data/rerun_packaging.txt`. Tables: the appendix and `tables.md`. No `.npz` is involved (the input rows are read in place; sha256 in `RUN.md`).
- **The repository hook.** The commit guard is not expected to block (the main checkout is on `notes/far-left-zeros`); see the commit report.

---

## The agent's report
(The agent's RESULTS.md, 2026-10-26 21:10 EDT, copied unchanged after this line, with its title and file pointers kept as written: its `fl_*.py`, `zeros_*.json`, `weights_*.json`, `mpcheck_*.json`, `limit_E2.json`, `qinf_classes.json`, `analysis.json` and `log_*.txt` are in `compute/sage/far_left_zeros/`, `data/` and `log.txt`; its first paragraph, which begins with the word that the receipts index reads as the verdict, is quoted with a `>`; then its appendix, `tables.md`, unchanged.)

> VERDICT: positive for the registered connection (the far-left zeros are the zeros of the I5 ideal-count series: P1 PASS, P2 PASS); negative for "march left linearly in p" as registered (P3a FAIL; P3b PASS at 20021, FAIL at 50021) and for the two-term heuristic; in its place, a law per residue class m₀ = 108N₀ − p, tested: τ = w/N₀ → zeros of the m₀ mod 108 component of the ℤ[ω] theta series, with error ∝ 1/N₀ (E2).

# exp_far_left: the far-left zeros as the ideal-count series (§0.4 item 10, H84), 2026-10-26

Proposal: `proposal.md`, written before any zero search (item 10 and H84 quoted verbatim there). Everything below comes from
the scripts and logs in this folder. Nothing under rh-lean/ or new-physics/ was written. The rows were read in place:
`brandt_rows/rows_<p>.npz`, sha256 e12c365c… (5003), d1d8de5c… (20021), 6ee88cc2… (50021).

**Object.** P_D(w) = Σ_{n≥N₀} D_Sage(n) n^{−w} = −Σ D_Lean(n) n^{−w}. D_Sage is the cached row `D_f{0,2,2}_r1`, real
integers. From `fricke` and `completed` in the Lean, together with `sector_split`'s Λ_S(s) = +Λ_{D_Sage}(2 − s), the zeros
of Λ_S at s = 2 − w are the zeros of P_D. All residuals are quoted for F = P_D·N₀^w/D(N₀).

**Facts checked before the run.**
* D(n) = 0 for n < N₀.
* D(n) = 2·r_K(108n − p) holds for every n with 108n < 2p, not only at N₀: 46, 185 and 463 values, with 0 mismatches.
* r_K is computed by a sieve. It was checked against Sage's `ideals_of_bdd_norm` for m ≤ 3000 and against Σ_{d|m} kronecker(−3, d) at 2000 random m ≤ 4.5e6, with 0 mismatches (`log_rk_check.txt`).

**Method.** The argument principle was run on a grid of cells, with adaptive boundary sampling: consecutive samples need
|Δarg| ≤ 0.5 and h|F′/F| ≤ 0.5, else the interval is bisected. Cells were then bisected recursively, and each zero was
refined by Newton on the full row. Residuals: |F| ≤ 4e−14 at 5003 and in every scaled box. In the fixed window at 20021 and 50021 they reach 1.2e−12 at heights ≈ 1e4; that is the float64 floor (phase y·log n ≈ 6e4), since |F|/Σ|terms| ≤ 5.5e−14 for all 1123 located zeros, and 3 zeros sit just above the brief's 1e−12. Every box reports its total winding, and it equals
the number of zeros located in every run. The sampling rule is a heuristic, not a certificate.
**Float check against mpmath (dps 30, exact integer D, all n ≤ 7560) at 5003:** max |w_float − w_mp| = 1.1e−12 (full
row) and 1.1e−12 (I5 series).

## P1 and P2 at 5003, box [5, 20] × (0, 1200]

| # | receipt zero w (s = 2 − w) | reproduced (this run) | |Δ| | I5-only zero | |Δw| I5 vs full |
|---|---|---|---|---|---|
| 1 | 9.461355 + 77.9145i | 9.4613549403 + 77.91445273i | 7e−15 | 9.439095 + 77.9258i | 0.0250 |
| 2 | 14.197638 + 145.5879i | 14.1976381804 + 145.58789386i | 3e−14 | 14.200179 + 145.5876i | 0.0026 |
| 3 | 7.240253 + 163.6887i | 7.2402533262 + 163.68874143i | 6e−14 | 7.255854 + 163.4612i | 0.2281 |
| 4 | 7.319418 + 221.2610i | 7.3194176329 + 221.26100955i | 3e−15 | 7.293488 + 221.2901i | 0.0390 |
| 5 | 12.113981 + 348.5965i | 12.1139812043 + 348.59650333i | 2e−15 | 12.115749 + 348.5956i | 0.0020 |
| 6 | 7.278944 + 381.1036i | 7.2789444033 + 381.10359210i | 1e−14 | 7.297701 + 381.2146i | 0.1126 |
| 7 | 11.135969 + 399.1159i | 11.1359689886 + 399.11586974i | 5e−15 | 11.142244 + 399.1168i | 0.0063 |
| 8 | 6.979191 + 438.7082i | 6.9791906936 + 438.70815409i | 3e−14 | 7.090306 + 438.6432i | 0.1287 |
| 9 | 14.539782 + 454.8659i | 14.5397817540 + 454.86588349i | 3e−14 | 14.541041 + 454.8635i | 0.0027 |
| 10 | 5.785464 + 457.6559i | 5.7854642700 + 457.65588312i | 1e−14 | 5.907283 + 457.8065i | 0.1937 |
| 11 | 6.774492 + 532.6157i | 6.7744920689 + 532.61573185i | 2e−15 | 6.604041 + 532.7226i | 0.2012 |
| 12 | 6.724264 + 545.5866i | 6.7242640738 + 545.58657700i | 1e−13 | 6.726517 + 545.4517i | 0.1349 |
| 13 | 11.475316 + 663.9962i | 11.4753164834 + 663.99624519i | 5e−15 | 11.473913 + 663.9941i | 0.0026 |
| 14 | 14.689317 + 706.9026i | 14.6893173193 + 706.90259984i | 1e−13 | 14.689585 + 706.9027i | 0.0003 |
| 15 | 5.276627 + 736.8718i | 5.2766271662 + 736.87183510i | 3e−14 | 5.511183 + 737.1091i | 0.3336 |
| 16 | 17.871024 + 759.6665i | 17.8710236974 + 759.66654693i | 1e−14 | 17.871131 + 759.6667i | 0.0002 |
| 17 | 6.410474 + 781.6336i | 6.4104741723 + 781.63357660i | 1e−14 | 6.250070 + 781.7633i | 0.2063 |
| 18 | 15.765286 + 976.0897i | 15.7652855765 + 976.08969516i | 4e−15 | 15.764910 + 976.0895i | 0.0004 |
| 19 | 13.560555 + 1023.9762i | 13.5605551851 + 1023.97622126i | 1e−13 | 13.562929 + 1023.9778i | 0.0029 |
| 20 | 17.531136 + 1065.0552i | 17.5311360401 + 1065.05522014i | 4e−15 | 17.530911 + 1065.0552i | 0.0002 |
| 21 | 5.657540 + 1086.1373i | 5.6575396230 + 1086.13726407i | 1e−14 | 5.784941 + 1086.0356i | 0.1630 |
| 22 | 6.947441 + 1119.1133i | 6.9474413491 + 1119.11333597i | 0 | 6.930295 + 1119.0751i | 0.0419 |
| 23 | 7.345301 + 1146.7158i | 7.3453013626 + 1146.71584525i | 4e−14 | 7.247490 + 1146.6838i | 0.1029 |

**(P1) PASS.**
* All 23 receipt zeros are reproduced to 1.2e−13. The argument-principle count on the box is 23, so the receipt missed no zero in this box.
* A second grid (cells 0.75 × 7.3, step cap 0.2) also gives 23, agreeing to 1.2e−13.
* F > 1.65 on the real segment [4, 40], so there is no real zero.
* The receipt's own caveat (a grid phase step of 2.94, close to π) did not cost it a zero here.

**(P2) PASS.**
* The I5 series has 30 nonzero terms: n = 47 … 92, 108n < 2p, ideal counts only, no Brandt data.
* It has exactly 23 zeros on the same box.
* For every zero with Re w ≥ 8 (11 zeros), |Δw| ≤ 0.025, against a pass line of 0.5. All 23 zeros are within 0.334.
* The match improves with Re w, as predicted (corr(Re w, log|Δw|) = −0.97):

| Re w | n | median |Δw| | max |Δw| |
|---|---|---|---|
| [5, 6) | 3 | 1.9e−1 | 3.3e−1 |
| [6, 8) | 9 | 1.1e−1 | 2.3e−1 |
| [8, 10) | 1 | 2.5e−2 | 2.5e−2 |
| [10, 13) | 3 | 2.6e−3 | 6.4e−3 |
| [13, 16) | 5 | 2.6e−3 | 2.9e−3 |
| [16, 20) | 2 | 2.0e−4 | 2.3e−4 |

**The same comparison at the other levels** (`log_compare_i5.txt`):

| level | box | full / I5 count | matched within 0.5 | |Δw| |
|---|---|---|---|---|
| 20021 | [19.8, 126.6] × (0, 4749] | 23 / 23 | 23 | max 1.2e−5 |
| 50021 | [20, 315.9] × (0, 11847] | 46 / 46 | 46 | max 3.7e−5 |
| 20021 | [5, 20] | 76 / 73 | 70 | ≤ 9e−3 for Re w ≥ 12 |
| 50021 | [5, 20] | 202 / 199 | 191 | ≤ 5e−3 for Re w ≥ 12 |

At [5, 20] the misses all have Re w < 8, where the omitted n ≥ 2N₀ terms are not small.

**Two-term heuristic: negative.**
* The values N₀·log|D(n+1)/D(n)| on the I5 range at 5003 take only 13.52, 19.06 and 32.58.
* Only 1 of the 23 zeros has Re w within 0.5 of one of them (median distance 6.2).
* The Newton polygon of the polynomial Σ c_k z^k predicts the root moduli 1.36 and 8.14 for Re w, and does not locate the zeros either.

**(E1) Linearized ideal-count polynomial at 5003: negative.** This is the polynomial Q(z) = Σ c_k z^k, mapped by
w = −N₀ log z + 2πiN₀ℓ. It gives 20 points in the box, at Re w of only 5.1 to 6.1, while the zeros reach 17.9. Only 1 of
the 20 points is within 1 of a zero.
* At N₀ = 47 the curvature correction e^{w k²/2N₀²} is not small. It is what pushes the zeros to large Re w; the dominant zero 14.20 + 145.6i is a limit zero at Re τ = 0.116, moved right by a factor of 2.6.
* The linear picture holds only as N₀ → ∞ (E2).

## P3 scaling (cached rows)

| p | N₀ | box | count (= winding) | median Re w | median Re w/N₀ | max Re w | max Re w/N₀ | mean spacing Y₁/count | spacing/2πN₀ | dominant single-zero weight (log10) |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 47 | P3a [5,20] × (0,1200] | 23 | 7.35 | 0.156 | 17.87 | 0.380 | 52.2 | 0.177 | 13.92 (s = −12.20 + 145.6i) |
| 20021 | 186 | P3a [5,20] × (0,4749] | 76 | 7.66 | 0.041 | 18.47 | 0.099 | 62.5 | 0.053 | |
| 50021 | 464 | P3a [5,20] × (0,11847] (6 height chunks) | 202 | 8.62 | 0.019 | 19.64 | 0.042 | 58.6 | 0.020 | |
| 5003 | 47 | P3b [5,32] × (0,1200] | 23 | 7.35 | 0.156 | 17.87 | 0.380 | 52.2 | 0.177 | 13.92 |
| 20021 | 186 | P3b [19.8,126.6] × (0,4749] | 23 | 32.15 | 0.173 | 62.26 | 0.335 | 206.5 | 0.177 | 114.06 (s = −56.03 + 406.9i) |
| 50021 | 464 | P3b [49.4,315.9] × (0,11847] | 5 | 61.20 | 0.132 | 65.36 | 0.141 | 2369 | 0.813 | 113.65 (s = −59.20 + 4781.6i) |
| 50021 | 464 | gap [20,49.4] × (0,11847] | 41 | 26.83 | 0.058 | 45.76 | 0.099 | 289 | 0.099 | (in the line above) |

**Zero-free bound** x_max (the x where Σ_{n>N₀}|D(n)/D(N₀)|(n/N₀)^{−x} = 1). The rows have no zeros with Re w > x_max,
i.e. none with Re s < 2 − x_max:

| p | x_max | x_max/N₀ | limit object's τ_free |
|---|---|---|---|
| 5003 | 29.30 | 0.6235 | 0.5999 (m₀ = 73) |
| 20021 | 116.28 | 0.6251 | 0.6194 (m₀ = 67) |
| 50021 | 161.65 | 0.3484 | 0.3462 (m₀ = 91) |

**Tail bounds.** The rigorous Deligne tail beyond NMAX at the left edge Re w = 5 is 6e−5 (5003), 3e−4 (20021) and 3e−5
(50021); it is ≤ 1.4e−6 by Re w = 6. Zeros with Re w < 6 therefore carry a location uncertainty of order tail/|F′| ≈ 1e−4
to 1e−3, which is invisible at the scale of every reading here.

**(P3a) as registered: FAIL.**
* The median Re w is 7.35, 7.66 and 8.62; it does not grow like N₀.
* The mean spacing is 52, 62 and 59, against a predicted 52·N₀/47 = 206 and 513, so it fails by more than a factor of 3.
* The proposal had stated the first clause was structurally unreachable, since a fixed window caps Re w at 20. The result has content all the same: on the fixed band Re w ∈ [5, 20] the zero density per unit height is about constant, near 1/55, at all three levels. This band is τ ∈ [5/N₀, 20/N₀], which moves toward the limit object's natural boundary |z| = 1, where its zeros accumulate.

**(P3b) scaled box, added before the run.**
* **20021: PASS.** The count is 23 (equal to 5003's), the median τ is 0.173 (+11 %) and the spacing/2πN₀ is 0.177 (equal).
* **50021: FAIL.** The count is 5 and the spacing/2πN₀ is 0.81; the median τ, 0.132 (−16 %), passes alone.
* The cause is the class m₀, not p. At 50021, m₀ = 91 = 7·13 gives D(N₀) = 8 against neighbours of 4. The leading term dominates, and the limit object for m₀ = 91 has no zero with Re τ > 0.084 (E2b). Its zeros sit left of the scaled box: the gap box [20, 49.4] holds 41 of them.

**Reading.** Re w and the heights do scale with N₀, but per class m₀, with class-dependent constants:
* x_max/N₀ = 0.62, 0.63, 0.35 tracks τ_free(m₀) = 0.60, 0.62, 0.35;
* the 20021 scaled box looks like a copy of the 5003 one.
* So "march left linearly in p" holds along each residue class of p mod 108, not uniformly in p.

## P4 window weights
The single-zero weight is max over the cosine span (M = 16) of |ĝ(γ)|²/‖g‖², with L = log N, as in `dr_zweights.py`.
* The implementation was validated against the receipt: 8.31e13, 2.56e9, 4.49e8 and 1.10e8 at 5003, the same values.
* It also reproduces the record's two 20021 zeros: 6.88e13 and 3.33e14.
* A0 agrees with `forms_5003_19.json` to 15 digits.
* Float64 cannot resolve |ĝ| below about 1e−12 of the integrand scale, i.e. for high zeros. Those zeros were ranked by a saddle-point proxy, which tracks mpmath to within about 3 in log10. The top 3 or 4 at each level were recomputed in mpmath (dps 60, validated on the dominant float zero to 3e−4 in log10).

| p | N | located far zeros | dominant zero s | log10 weight | log10 e^{|β−½|L/2} of it | next two |
|---|---|---|---|---|---|---|
| 5003 | 46 | 65 (23 in P3b + 42 above Im 3100, E3) | −12.20 + 145.6i | 13.92 | 10.56 | −15.87 + 759.7i: 9.41; −7.46 + 77.9i: 8.65 |
| 20021 | 185 | 99 | −56.03 + 406.9i | 114.06 | 64.08 | −54.90 + 778.8i: 106.58; −58.08 + 1590.9i: 106.11 |
| 50021 | 463 | 248 | −59.20 + 4781.6i (mpmath) | 113.65 | 79.56 | −63.36 + 7730.8i: 112.94; −49.87 + 1831.3i: 105.52 |

**(P4) reading.** The obstruction worsens by about 100 orders of magnitude from 5003 to the higher levels: 1e14, then
1e114, then 4.5e113. It does not thin. It is not monotone in p, because the class m₀ sets the constants.
* The crude factor e^{|β−½|L} grows as N^{c·N₀} for each class, with c = Re τ of the zero.
* Caveat: the dominant zero is the dominant one among the zeros located, at heights ≤ 1200·N₀/47. At 50021, zeros with Re w up to x_max = 162 could exist far higher (Bohr–Jessen) with larger weight; they were not searched.
* At 5003 the exploratory search E3 ([20, 29.3] × (0, 30000], 42 zeros) found zeros up to Re w = 27.13 (s = −25.1) by Im 4317, beyond the receipt's search heights and close to x_max = 29.3. Their weights are O(1) (mpmath: 1.5, 0.2, 1e−47), so they do not change the 5003 dominant.

## P5 photon control
The trivial row's dual is its own cusp row (`rows_afe.sage`: W fixes P₀; S₀(1) = 5.957, no window).
* The row Σ S₀(n) n^{−w} has **0 zeros** on [5, 20] × (0, 1200] (winding 0).
* Σ_{n≥2}|S₀(n)/S₀(1)| n^{−x} < 1 for x > 1.64, so this row has no far zeros beyond Re w = 1.64 at all.
* The far zeros belong to the window, i.e. to the dual series starting at N₀ ≈ p/108 with ideal-count coefficients. The photon row has no window, so it has none.

## The limit (E2, E2b), and what the far zeros are
Put τ = w/N₀ and m₀ = 108N₀ − p (73, 67, 91 at the three levels).

**The terms.**
* On the I5 range, D(N₀ + k)/D(N₀) = r_K(m₀ + 108k)/r_K(m₀) does not depend on p.
* For fixed τ, (1 + k/N₀)^{−N₀τ} → e^{−kτ}.
* The Brandt terms n ≥ 2N₀ are O(poly·2^{−N₀ Re τ}).

**The limit.** For Re τ > 0, F(N₀τ) → Q_∞^{(m₀)}(e^{−τ}) = Σ_{k≥0} r_K(m₀ + 108k) e^{−kτ}/r_K(m₀), uniformly on compacts.
* This is dominated convergence: (1 + k/N₀)^{−N₀ Re τ} ≤ e^{−k Re τ log 2} for k ≤ N₀, and the Deligne bound handles the tail.
* By Hurwitz, the far zeros rescaled by N₀ converge to the zeros of Q_∞^{(m₀)}.
* This is a proof sketch that assumes I5 for all n with 108n < 2p, which is verified numerically only.
* Q_∞^{(m₀)}(e^{−τ}) = (e^{τm₀/108}/6)·Σ_{α∈ℤ[ω], N(α) ≡ m₀ (108)} e^{−τN(α)/108}: the m₀ mod 108 component of the theta series of ℤ[ω] (weight 1) at z = iτ/216π. That identification is the standard theta / ideal-count dictionary; only r_K was checked here.

**Not ζ_{ℚ(ω)}.** The variable is the exponential e^{−τ}, not m^{−u}, so the far zeros are not zeros of ζ_{ℚ(ω)} or of a
shifted Hecke L-series scaled. In s they recede linearly, s ≈ 2 + N₀ log z_j.

**E2 convergence**, max |τ(N₀) − τ_∞| over the limit zeros in the τ-box [5/47, 32/47] × (0, 2π]:

| m₀ | N₀ = 47 | 187 | 465 | 1000 | 2000 | 5003 | 10000 | 20010 |
|---|---|---|---|---|---|---|---|---|
| 73 (4 limit zeros: 0.1295 + 1.574i, 0.1156 + 2.838i and their mirrors) | 0.32 | 0.25 | 1.6 (one limit zero not yet formed) | 0.039 | 0.019 | 0.0073 | 0.0036 | 0.0018 |
| 67 (6 limit zeros: 0.128 + 1.187i, 0.308 + 2.159i, 0.140 + 2.734i, …) | 0.70 | 0.18 | 0.072 | 0.033 | 0.015 | 0.0054 | 0.0026 | 0.0013 |
| 91 (none in the box) | 0 zeros | 1 zero | 1 | 1 | 0 | 0 | 0 | 0 |

The error halves as N₀ doubles, i.e. it falls like 1/N₀. For m₀ = 91, the finite-N₀ zeros in the box are transients that
are gone by N₀ = 2000.

**E2b, the limit object for every admissible class** (p prime ≡ 2 mod 3 ⇒ m₀ ≡ 1 mod 6; 18 classes). These are the zeros
of Q_∞^{(m₀)} in τ ∈ [0.03, 2] × (0, 2π]: 8 to 20 per period. The largest Re τ, which sets the asymptotically leftmost
far zero s ≈ 2 − N₀·Re τ, spans 0.084 (m₀ = 91) to 1.266 (m₀ = 25, where r_K(25) = 1 and r_K(133) = 4). It reads
0.129 / 0.308 / 0.084 for the three levels' classes 73 / 67 / 91. The zero-free τ_free spans 0.35 to 1.52. Full table:
`tables.md`, E2b.

**What happens at fixed p and growing height.** Bohr–Jessen theory predicts that zeros fill Re w up to near x_max.
* E3 at 5003 is consistent with this: up to Im 30000, max Re w = 27.1 against x_max = 29.3.
* The leftmost far zero over all heights is at s ≈ 2 − τ_free(m₀)·N₀.

## Answers
* **"Is the far left windows just 2 and 3?"** No.
  * The far-left zeros are not the Ward zeros at 2 and 3.
  * They are the zeros of an explicit series in the ℤ[ω] ideal counts of 108n − p, i.e. of the residue class m ≡ −p mod 108 = 2²·3³.
  * 2 and 3 enter only through the modulus 108 and through the field ℚ(√−3).
  * Which class p falls in (m₀) sets where the zeros sit, through the values of r_K along the progression m₀ + 108k. At 50021, m₀ = 91 = 7·13 makes D(N₀) = 8 and pulls everything toward the line.
* **Is the obstruction an elementary object?** Yes.
  * For Re w ≥ 8 at 5003 and Re w ≥ 20 at 20021 and 50021, the far zeros are those of Σ_{108n<2p} 2r_K(108n − p) n^{−w}, which has 30 / 114 / 274 terms and needs no Brandt data. It matches to 2.5e−2 at 5003 and to ≤ 4e−5 at the higher levels.
  * As p → ∞ in a class, the rescaled zeros converge to the zeros of a residue-class component of the ℤ[ω] theta series.
  * The obstruction is arithmetic (ideal counts in a progression), not spectral. It grows: the dominant weight goes 1e14, then 1e114, then 4.5e113.

## Lean statements this suggests (none written; candidates only)
1. **I5 as a field or theorem.** It is not in the Lean today. For the η row of the Brandt level p ≡ 2 mod 3:
   `∀ n, N ≤ n → 108 * n < 2 * p → D_Lean n = -(2 * rK (108 * n - p))`, with `rK m = Σ_{d ∣ m} χ₋₃(d)`. The sign follows the Lean's convention, D_Lean = −D_Sage.
   * As a `StripLevel` field it would be an input, like `dual_window`.
   * As a theorem it needs the concrete Brandt module in Lean, which does not exist.
   * The r_K side is decidable, so the values used here could be `decide` certificates (e.g. r_K(73) = 2, r_K(91) = 4).
2. **A negative consequence, provable from (1) plus the Deligne bound** (the Lean's `dual_bound` 6n^{3/2} is too weak for the
   Re w ≈ 5 range, but is enough for large Re w).
   * Λ_S has zeros with Re s ≤ 2 − c·N₀ for an explicit class constant c > 0.
   * Statements that assume 0 ≤ β on all zeros (`TowerProbe.visible_zero_le`, already flagged by the audit) fail for every large p, not only at 5003.
   * This needs Hurwitz/Rouché in Lean; Mathlib has the argument principle only in limited form.

## What was not done, and why
* There is no certificate of completeness. The sampling rule is heuristic (two grids agree at 5003; every winding equals the located count).
* Zeros with Re w < 5 (the band −3 < Re s < −0.99) and heights above 1200·N₀/47 were not searched, outside the 5003 E3 strip.
* At 50021 the dominant weight is over the located zeros only.
* No window form or inertia was recomputed; P4 is single-zero weights only.
* The modular-form identification of Q_∞ was not tested numerically beyond r_K.
* The k ≥ 2 extension of I5 (n ≥ 2N₀) is still unknown. P2 shows that for Re w ≥ 8 it is not needed.
* The proposal's I5 range is 108n < 2p, not the brief's n < 2N₀; it omits n = 2N₀ − 1 (93 / 371 / 927), which I5 does not give.
* `lean_declaration_file` returned "No declaration available" for `StripLevel` and `completed`, so the files were read directly.
* Time: about 25 minutes of wall time for all runs. The 50021 P3a box was split into 6 height chunks at nice 5; the first single-process attempt was killed and is kept as `log_P3a_eta_50021_killed_first_attempt.txt`.

## Files (this folder)
* Scripts:
  * `fl_core.py`: argument principle and Newton.
  * `fl_rows.py`: rows, I5, Q_∞, the r_K sieve.
  * `fl_run.py`: one box.
  * `fl_rk_check.sage`, `fl_mpcheck.py`, `fl_weights.py`, `fl_weights_mp.py`, `fl_proxy.py`, `fl_limit.py` (E2), `fl_qinf_classes.py` (E2b), `fl_compare.py`, `fl_merge.py`, `fl_analyse.py`.
* Data:
  * `zeros_*.json`: one per box and series.
  * `mpcheck_*.json`, `weights_*.json`, `weights_mp_*.json`, `limit_E2.json`, `qinf_classes.json`, `analysis.json`.
  * Logs `log_*.txt`; `tables.md` (all tables, generated); `proposal.md`.

## Appendix: tables.md (the agent's, unchanged)

# exp_far_left — tables (generated by fl_analyse.py)

## P1 / P2 at 5003, box [5, 20] x (0, 1200]

| # | receipt zero w (s = 2 - w) | reproduced w (this run) | |Δ| | I5-only zero w | |Δw| I5 vs full | Re w ≥ 8 |
|---|---|---|---|---|---|---|
| 1 | 9.461355 +77.9145i | 9.4613549403 +77.91445273i | 7.1e-15 | 9.439095 +77.9258i | 0.0250 | yes |
| 2 | 14.197638 +145.5879i | 14.1976381804 +145.58789386i | 3.1e-14 | 14.200179 +145.5876i | 0.0026 | yes |
| 3 | 7.240253 +163.6887i | 7.2402533262 +163.68874143i | 5.6e-14 | 7.255854 +163.4612i | 0.2281 |  |
| 4 | 7.319418 +221.2610i | 7.3194176329 +221.26100955i | 2.7e-15 | 7.293488 +221.2901i | 0.0390 |  |
| 5 | 12.113981 +348.5965i | 12.1139812043 +348.59650333i | 1.8e-15 | 12.115749 +348.5956i | 0.0020 | yes |
| 6 | 7.278944 +381.1036i | 7.2789444033 +381.10359210i | 1.4e-14 | 7.297701 +381.2146i | 0.1126 |  |
| 7 | 11.135969 +399.1159i | 11.1359689886 +399.11586974i | 5.3e-15 | 11.142244 +399.1168i | 0.0063 | yes |
| 8 | 6.979191 +438.7082i | 6.9791906936 +438.70815409i | 2.5e-14 | 7.090306 +438.6432i | 0.1287 |  |
| 9 | 14.539782 +454.8659i | 14.5397817540 +454.86588349i | 2.7e-14 | 14.541041 +454.8635i | 0.0027 | yes |
| 10 | 5.785464 +457.6559i | 5.7854642700 +457.65588312i | 1.3e-14 | 5.907283 +457.8065i | 0.1937 |  |
| 11 | 6.774492 +532.6157i | 6.7744920689 +532.61573185i | 1.8e-15 | 6.604041 +532.7226i | 0.2012 |  |
| 12 | 6.724264 +545.5866i | 6.7242640738 +545.58657700i | 1.1e-13 | 6.726517 +545.4517i | 0.1349 |  |
| 13 | 11.475316 +663.9962i | 11.4753164834 +663.99624519i | 5.3e-15 | 11.473913 +663.9941i | 0.0026 | yes |
| 14 | 14.689317 +706.9026i | 14.6893173193 +706.90259984i | 1.2e-13 | 14.689585 +706.9027i | 0.0003 | yes |
| 15 | 5.276627 +736.8718i | 5.2766271662 +736.87183510i | 3.0e-14 | 5.511183 +737.1091i | 0.3336 |  |
| 16 | 17.871024 +759.6665i | 17.8710236974 +759.66654693i | 1.4e-14 | 17.871131 +759.6667i | 0.0002 | yes |
| 17 | 6.410474 +781.6336i | 6.4104741723 +781.63357660i | 1.1e-14 | 6.250070 +781.7633i | 0.2063 |  |
| 18 | 15.765286 +976.0897i | 15.7652855765 +976.08969516i | 3.6e-15 | 15.764910 +976.0895i | 0.0004 | yes |
| 19 | 13.560555 +1023.9762i | 13.5605551851 +1023.97622126i | 1.1e-13 | 13.562929 +1023.9778i | 0.0029 | yes |
| 20 | 17.531136 +1065.0552i | 17.5311360401 +1065.05522014i | 3.6e-15 | 17.530911 +1065.0552i | 0.0002 | yes |
| 21 | 5.657540 +1086.1373i | 5.6575396230 +1086.13726407i | 9.8e-15 | 5.784941 +1086.0356i | 0.1630 |  |
| 22 | 6.947441 +1119.1133i | 6.9474413491 +1119.11333597i | 0.0e+00 | 6.930295 +1119.0751i | 0.0419 |  |
| 23 | 7.345301 +1146.7158i | 7.3453013626 +1146.71584525i | 4.1e-14 | 7.247490 +1146.6838i | 0.1029 |  |

P1: 23 receipt zeros, 23 located here (argument principle on the whole box: 23); max |Δ| receipt vs here 1.2e-13; second grid (0.75 x 7.3, hcap 0.2) count 23, max |Δ| 1.2e-13; mpmath dps 30 max |w_float − w_mp| 1.1e-12; zeros the receipt missed: 0
P2: I5-only count 23 vs full 23; Re w ≥ 8: 11 zeros, max |Δw| 0.0250 (pass line 0.5); all zeros: max |Δw| 0.3336

| Re w bin | n | median |Δw| | max |Δw| | 2^{-Re w} (bin centre) |
|---|---|---|---|---|
| [5, 6) | 3 | 1.94e-01 | 3.34e-01 | 2.2e-02 |
| [6, 7) | 5 | 1.35e-01 | 2.06e-01 | 1.1e-02 |
| [7, 8) | 4 | 1.08e-01 | 2.28e-01 | 5.5e-03 |
| [8, 10) | 1 | 2.50e-02 | 2.50e-02 | 2.0e-03 |
| [10, 13) | 3 | 2.60e-03 | 6.35e-03 | 3.5e-04 |
| [13, 16) | 5 | 2.56e-03 | 2.85e-03 | 4.3e-05 |
| [16, 20) | 2 | 2.00e-04 | 2.27e-04 | 3.8e-06 |
corr(Re w, log |Δw|) = -0.972

## Two-term heuristic Re w ≈ N₀ log|D(n+1)/D(n)| at 5003 (I5 range, consecutive nonzero pairs)

values (positive ones): [13.521057, 19.05686, 32.577917]
distance of the 23 full zeros' Re w to the nearest positive two-term value: median 6.18, max 8.24; zeros within 0.5: 1 / 23
Newton polygon of Q(z) = Σ c_k z^k (c_k = 2 r_K(73 + 108k)): vertices k = [0, 6, 27, 41, 45]; segment values N₀·(−slope) = [-5.43, -0.907, 1.361, 8.144] (Re w predicted for |root| = e^{slope})

## E1: roots of the ideal-count polynomial Q, mapped w = −N₀ log z + 2πiN₀ℓ, in [5,20] x (0,1200] at 5003: 20 points (I5 zeros 23, full 23)
| E1 point | nearest I5 zero | |Δ| | nearest full zero | |Δ| |
|---|---|---|---|---|
| 6.065 +74.02i | 9.439 +77.93i | 5.160 | 9.461 +77.91i | 5.166 |
| 5.399 +133.35i | 14.200 +145.59i | 15.070 | 14.198 +145.59i | 15.069 |
| 5.076 +147.65i | 14.200 +145.59i | 9.356 | 14.198 +145.59i | 9.353 |
| 5.399 +161.96i | 7.256 +163.46i | 2.391 | 7.240 +163.69i | 2.529 |
| 6.065 +221.29i | 7.293 +221.29i | 1.229 | 7.319 +221.26i | 1.255 |
| 6.065 +369.33i | 7.298 +381.21i | 11.947 | 7.279 +381.10i | 11.834 |
| 5.399 +428.66i | 7.090 +438.64i | 10.121 | 6.979 +438.71i | 10.167 |
| 5.076 +442.96i | 7.090 +438.64i | 4.768 | 6.979 +438.71i | 4.663 |
| 5.399 +457.26i | 5.907 +457.81i | 0.743 | 5.785 +457.66i | 0.550 |
| 6.065 +516.60i | 6.604 +532.72i | 16.134 | 6.774 +532.62i | 16.034 |
| 6.065 +664.64i | 11.474 +663.99i | 5.448 | 11.475 +664.00i | 5.449 |
| 5.399 +723.97i | 5.511 +737.11i | 13.136 | 5.277 +736.87i | 12.898 |
| 5.076 +738.27i | 5.511 +737.11i | 1.244 | 5.277 +736.87i | 1.417 |
| 5.399 +752.57i | 17.871 +759.67i | 14.347 | 17.871 +759.67i | 14.347 |
| 6.065 +811.91i | 6.250 +781.76i | 30.145 | 6.410 +781.63i | 30.276 |
| 6.065 +959.95i | 15.765 +976.09i | 18.829 | 15.765 +976.09i | 18.830 |
| 5.399 +1019.28i | 13.563 +1023.98i | 9.417 | 13.561 +1023.98i | 9.414 |
| 5.076 +1033.58i | 13.563 +1023.98i | 12.819 | 13.561 +1023.98i | 12.818 |
| 5.399 +1047.88i | 17.531 +1065.06i | 21.024 | 17.531 +1065.06i | 21.024 |
| 6.065 +1107.22i | 6.930 +1119.08i | 11.890 | 6.947 +1119.11i | 11.929 |

## P3 scaling

| p | N₀ | box | count (winding) | median Re w | median Re w / N₀ | max Re w | max Re w / N₀ | mean spacing Y1/count | spacing / 2πN₀ | tail bound at left edge |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 47 | P3a [5,20]×(0,1200] | 23 (23) | 7.35 | 0.1563 | 17.87 | 0.3802 | 52.2 | 0.177 | 6.0e-05 |
| 20021 | 186 | P3a [5,20]×(0,4749] | 76 (76) | 7.66 | 0.0412 | 18.47 | 0.0993 | 62.5 | 0.053 | 3.3e-04 |
| 50021 | 464 | P3a [5,20]×(0,11847] (6 height chunks) | 202 (202) | 8.62 | 0.0186 | 19.64 | 0.0423 | 58.6 | 0.020 | 3.0e-05 |
| 5003 | 47 | P3b [5,32]×(0,1200] | 23 (23) | 7.35 | 0.1563 | 17.87 | 0.3802 | 52.2 | 0.177 | 6.0e-05 |
| 20021 | 186 | P3b [19.8,126.6]×(0,4749] | 23 (23) | 32.15 | 0.1729 | 62.26 | 0.3347 | 206.5 | 0.177 | 2.0e-38 |
| 50021 | 464 | P3b [49.4,315.9]×(0,11847] | 5 (5) | 61.20 | 0.1319 | 65.36 | 0.1409 | 2369.4 | 0.813 | 1.3e-124 |
| 50021 | 464 | gap [20,49.4]×(0,11847] | 41 (41) | 26.83 | 0.0578 | 45.76 | 0.0986 | 288.9 | 0.099 | 5.9e-46 |

Zero-free bound of the full row (Σ_{n>N₀} |D(n)/D(N₀)| (n/N₀)^{−x} = 1; the tail beyond NMAX is < 1e−20 there):
  p = 5003: x_max = 29.302, x_max/N₀ = 0.6235  (s ≥ -27.30)
  p = 20021: x_max = 116.277, x_max/N₀ = 0.6251  (s ≥ -114.28)
  p = 50021: x_max = 161.647, x_max/N₀ = 0.3484  (s ≥ -159.65)

## P4 single-zero weights on the cosine span (log10), L = log N; float64 where resolved, mpmath (dps 60) for the unresolved zeros ranked highest by the saddle proxy (fl_proxy.py)

| p | N | located far zeros | float-resolved | mp-computed | dominant zero s | log10 weight | how | log10 e^{|β−½|L/2} of it | log10 e^{|β−½|L} of it | next two (s: log10 w) |
|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 46 | 65 | 23 | 3 | -12.20 +145.59i | 13.92 | float | 10.56 | 21.11 | -15.87+759.7i: 9.41; -7.46+77.9i: 8.65 |
| 20021 | 185 | 99 | 26 | 4 | -56.03 +406.89i | 114.06 | float | 64.08 | 128.16 | -54.90+778.8i: 106.58; -58.08+1590.9i: 106.11 |
| 50021 | 463 | 248 | 27 | 4 | -59.20 +4781.57i | 113.65 | mpmath | 79.56 | 159.13 | -63.36+7730.8i: 112.94; -49.87+1831.3i: 105.52 |

## P5 photon row at 5003: zeros of Σ S₀(n) n^{−w} on [5,20]×(0,1200]: 0 (winding 0); zero-free for Re w > 1.636 (Σ_{n≥2}|S₀(n)/S₀(1)| n^{−x} < 1)

## E2 limit p → ∞, m₀ fixed: zeros of P_D^{I5} in τ = w/N₀ ∈ [5/47, 32/47] × (0, 2π] vs Q_∞^{(m₀)}

| m₀ | Q_∞ zeros (τ) | p | N₀ | count | max |τ − τ_∞| | median |
|---|---|---|---|---|---|---|
| 73 | 0.1295+1.5741i; 0.1156+2.8379i; 0.1156+3.4453i; 0.1295+4.7090i | 5003 | 47 | 4 | 3.20e-01 | 8.04e-02 |
| 73 |  | 20123 | 187 | 4 | 2.50e-01 | 8.40e-02 |
| 73 |  | 50147 | 465 | 3 | 1.57e+00 | 1.73e-01 |
| 73 |  | 107927 | 1000 | 5 | 3.93e-02 | 2.97e-02 |
| 73 |  | 215927 | 2000 | 5 | 1.87e-02 | 1.48e-02 |
| 73 |  | 540251 | 5003 | 4 | 7.27e-03 | 5.91e-03 |
| 73 |  | 1079927 | 10000 | 4 | 3.60e-03 | 2.95e-03 |
| 73 |  | 2161007 | 20010 | 4 | 1.79e-03 | 1.48e-03 |
| 67 | 0.1281+1.1867i; 0.3084+2.1589i; 0.1399+2.7338i; 0.1399+3.5494i; 0.3084+4.1243i; 0.1281+5.0964i | 5009 | 47 | 6 | 6.96e-01 | 2.29e-01 |
| 67 |  | 20021 | 186 | 6 | 1.82e-01 | 8.16e-02 |
| 67 |  | 50153 | 465 | 6 | 7.19e-02 | 2.93e-02 |
| 67 |  | 108041 | 1001 | 6 | 3.29e-02 | 1.55e-02 |
| 67 |  | 216149 | 2002 | 6 | 1.50e-02 | 7.66e-03 |
| 67 |  | 540041 | 5001 | 6 | 5.38e-03 | 3.04e-03 |
| 67 |  | 1079933 | 10000 | 6 | 2.60e-03 | 1.51e-03 |
| 67 |  | 2160149 | 20002 | 6 | 1.29e-03 | 7.56e-04 |
| 91 | none | 5309 | 50 | 0 | - | - |
| 91 |  | 19997 | 186 | 1 | - | - |
| 91 |  | 50021 | 464 | 1 | - | - |
| 91 |  | 108233 | 1003 | 1 | - | - |
| 91 |  | 215909 | 2000 | 0 | - | - |
| 91 |  | 540233 | 5003 | 0 | - | - |
| 91 |  | 1080341 | 10004 | 0 | - | - |
| 91 |  | 2160017 | 20001 | 0 | - | - |

## E2b the limit object per class m₀ = 108N₀ − p (p prime ≡ 2 mod 3): zeros of Q_∞^{(m₀)} in τ ∈ [0.03, 2] × (0, 2π]

| m₀ | first k (c_k) | zeros | max Re τ (leftmost s ≈ 2 − N₀·this) | zero-free Re τ > |
|---|---|---|---|---|
| 1 | 0 (1), 1 (2), 2 (4), 3 (2) | 12 | 0.5739 | 1.2271 |
| 7 | 0 (1), 2 (1), 3 (1), 4 (1) | 14 | 0.2460 | 0.4761 |
| 13 | 0 (1), 1 (0.5), 2 (1), 3 (1) | 16 | 0.2055 | 0.5576 |
| 19 | 0 (1), 1 (1), 3 (2), 5 (2) | 17 | 0.5930 | 0.6054 |
| 25 | 0 (1), 1 (4), 2 (2), 3 (2) | 11 | 1.2659 | 1.5168 |
| 31 | 0 (1), 1 (1), 2 (2), 4 (1) | 12 | 0.3105 | 0.7607 |
| 37 | 0 (1), 3 (1.5), 4 (2), 5 (1) | 10 | 0.3157 | 0.4415 |
| 43 | 0 (1), 1 (1), 2 (2), 3 (1) | 16 | 0.1519 | 0.7973 |
| 49 | 0 (1), 1 (0.667), 3 (0.667), 4 (1.33) | 14 | 0.1262 | 0.4461 |
| 55 | 0 (1), 1 (1), 2 (1), 3 (1) | 15 | 0.2498 | 0.6780 |
| 61 | 0 (1), 1 (1.5), 2 (1), 5 (1) | 20 | 0.1997 | 0.7377 |
| 67 | 0 (1), 1 (1), 2 (1), 4 (1) | 12 | 0.3084 | 0.6194 |
| 73 | 0 (1), 1 (1), 2 (0.5), 3 (1) | 16 | 0.1295 | 0.5999 |
| 79 | 0 (1), 3 (2), 4 (2), 5 (1) | 10 | 0.3843 | 0.4700 |
| 85 | 0 (1), 1 (2), 2 (1), 4 (0.5) | 10 | 0.2630 | 0.9084 |
| 91 | 0 (1), 1 (0.5), 2 (0.5), 4 (0.5) | 14 | 0.0838 | 0.3462 |
| 97 | 0 (1), 2 (1), 3 (1), 4 (0.5) | 8 | 0.2434 | 0.4955 |
| 103 | 0 (1), 1 (1), 3 (2), 5 (1) | 11 | 0.5463 | 0.5974 |
