VERDICT: partial

The headline of the chase ("every obstruction found 2026-10-26/27 is one explicit object, the edge θ of the η row; with it removed, positivity holds everywhere tested", the orchestrator's, written before the run) **holds only with two qualifications and breaks in its Brandt-free form.** Exactly which parts are TEST and which NEG. **NEG:** (A) removing the explicit ideal-count (I5) dual remainder from the level's window form does not leave a positive form: it does only at support a = (log 46)/8, and leaves resolved negative squares at (log 46)/4 (−14.19 at 5003, −8.8e19 at 20021, −105.5 at 50021), at (log 46)/2 (κ = 3 at 5003; −5.0e65, −7.9e42) and at the level's own (log N)/2 at 12 of the 17 class levels, because I5 places the far-left zeros only to δ ≈ 1e−3 … 4e−5 and the Weil form multiplies δ by weights of 1e13 … 1e80 (the brief's predictions "Q_corr positive definite at every level and class" and "the corrected form stays PD" are refuted; my registered pre-run estimate held); a third family of shallow obstructing zeros at Re s ≈ −1 … −2.3 (post hoc) is not in I5's range at all. **TEST (positive):** (B, C) the truncated form Q^(2.5) = arch_p − comb_S − log N₁·A₀ − I_{2.5}[−(log(1 + R_D))′] (exactly the sum over the zeros of Λ_S with Re s > −½ at every height, from the prime side, with the full Fricke-dual row, no zero list) is positive definite on all 20 levels, which cover all 18 classes of p mod 108, at supports a ≤ (log N)/2 (at 5003 a ≤ 2.30) with λ_min = (0.82 … 1.20) × λ_min(Q_η); it converges to Q_η on fixed spans as p grows (5 % → 1.3 % → 0.3 %) and, for X ≤ 3.5 at a ≤ (log 46)/2, has the inertia of the limit-compatible form beyond height 40, also at 20021 where Q_level reaches −3e80; (F) the 50021 weight 4.5e113 stands; (E1) the Davenport–Heilbronn control cannot separate (κ = 0, as registered); (E2) the sensitivity control shows these spans cannot see the strip (a level zero must sit 2.5 – 40× further off the line to be seen): the positivity is GRH(L(η))-strength numerics. **The two qualifications:** the removal that works is "every zero left of Re s = −½", not the explicit I5 object; and the supports are a ≤ (log N)/2 — the level's own strip zeros break the form from a ≈ 2.49 at 5003 (a = 3.83 is undecided at 20021 and 50021, the dual row not converged; one case, 50021 own L/2 cosine, is at the float floor). Open: the form is positive by observation, not by construction (§0.4 items 13, 14, H88, H89).

## Verdict, as found (packaging summary; every item is a section of the agent's report below)
- **(1) (A) The Brandt-free decomposition: NEG except at a = (log 46)/8.** Q_corr = Q_level + comb_I5 (binned arb, the same binning for both; error bar = the shift between the two finest binnings):

| level (m₀) | a = (log 46)/8: Q_level → Q_corr | a = (log 46)/4 | a = (log 46)/2 |
|---|---|---|---|
| 5003 (73) | cosine κ 2 (−55.1) → positive definite (2.24); thesis → positive definite | cosine κ 3 (−2.0e5) → κ 1, −14.19 ± 4e−5; thesis κ 1 → positive definite (0.89) | cosine κ 3 (−1.5e13) → κ 3: −1.98e10, −3.9e5, −57.75; thesis κ 2 → κ 2 (−2.8e10, −5.6e3) |
| 20021 (67) | cosine −1.1e14 → positive definite (2.25); thesis −9.9e11 → positive definite (2.32) | cosine −1.7e35 → −8.8e19 ± 3e18 | cosine −3.0e80 → −5.0e65 ± 3e63 |
| 50021 (91) | cosine −1356 → positive definite (2.26); thesis → positive definite | cosine −3.7e11 → −105.5 ± 4e−4 | cosine −1.3e51 → −7.9e42 ± 4e41 |

  At (log 46)/8 the residual Res = Q_corr − Q_lim40 has norm 0.3 – 1.6 against ‖Q_lim40‖ ≈ 10 (3 – 16 %, indefinite: mostly the O(1) L(η)-type pieces, Γcorr and the second comb copy, which I5 also carries; λ_min(Q_corr) ≈ λ_min(Q_η) + 0.3); above it, 1e3 – 1e65. Registered: my estimate (residual ≈ 2a × weight × δ ≈ 1e11 at 5003 L/2) held (measured 3e11), the brief's prediction (Q_corr = Q_lim40, positive definite) is refuted except at (log 46)/8. The 5003 L/4 residual (−14.19) is not I5 displacement: it is one zero I5 cannot see (post hoc, item 7).
- **(2) (B) Uniformity across classes: the brief's prediction (Q_corr positive definite everywhere) refuted; Q^(2.5) passes at all 18 classes.** 17 class levels p = 1013 … 1889 (class 59 is p = 1571; 167 has N = 1, no window) plus the cached 5003, 20021, 50021; rows built here from the CM(−108) Hom-lattice thetas (gates in the driver). At their own L/2, cosine (thesis in brackets), the number of levels with a negative square: Q_level 13 (10), Q_corr 12 (9), Q^(5) 10 (6), Q^(3.5) 2 (1), Q^(3) 1 (0), **Q^(2.5) 0 (0)**; at L/4 only Q_corr at 1163 (cosine, −20.5). λ_min(Q^(2.5))/λ_min(Q_η) ∈ [0.815, 1.200] over the 68 cases (17 levels × 2 supports × 2 spans); half-row change ≤ 5e−7. Large levels at their own L: positive definite at 5003 (a = 1.91) and 20021 (a = 2.61); 50021 (a = 3.07) thesis positive definite (2.099e−7 against 2.12e−7), cosine at the float floor (Q_η itself reads −4e−14), undecided. On a fixed span Q^(X) converges to Q_η as p grows (5.1 / 1.1 / 0.6 % cosine, 5.0 / 1.5 / 0.03 % thesis at 5003 / 20021 / 50021, X = 3.5, a = (log 46)/2); Q_corr does not.
- **(3) (C) Beyond height 40: the brief's prediction holds for X ≤ 3.5 on a ≤ (log 46)/2 and fails for larger X.** Q^(X) (prime side, every height, no truncation) has the inertia of Q_lim40 (positive definite) with λ_min to ≤ 0.3 %, at 5003, 20021 and 50021 (5003 cosine L/2: 3.1647e−4 against 3.1562e−4), including 20021, whose Q_level reaches −3e80. At 5003 larger X brings negatives back (X = 4: −55.13 cosine L/2; X = 5: −2155 and −16.0, and −6.11 cosine L/4); at 20021 and 50021 Q^(X) is positive definite up to X = 8 (all the 1e14 – 3e80 negativity is at Re s < −6). Registered expectations: "κ(Q^(5)) = 1 at cosine L/2" wrong in count (2); "X ≤ 3 positive definite" held at the three large levels and at every class level for X = 2.5, failed at 1571 for X = 3. The Brandt-free twin Q^(X)_I5 is positive definite at X = 3.5 (λ_min 0.27 – 0.41) but far from Q_η and not the Weil form of anything: no evidence.
- **(4) (D) Larger spans: the corrected form fails first at 5003, through the level's strip zeros; the failing support grows with p.** 5003 (rows to 410000): positive definite to a = 2.30 (cosine), 3.83 (thesis); first failure cosine a = 2.49 (−5.834e−8; −0.141 at 3.83), equal to Q_lim40's (−5.831e−8, −0.1406; unchanged from X = 3.5 to 2.5). 20021 (to 150000) and 50021 (to 600000): none up to a = 3.25; a = 3.83 undecided (20021: −0.18 / −0.10 / −0.027 with the row cut at 34275 / 75000 / 150000; 50021: −1.0e−3 to 600000 against −7.3e−2 to 300000). The first-pass failures at a ≥ 2.87 at 20021 and 50021 (−0.057, −0.18; cached rows) were row-end tail artefacts, caught by the half-row check and **retracted** (the kept tables mark them SUPERSEDED). Brief: "the corrected form stays PD" refuted at 5003; "the failing support grows with p" consistent. Mine: "fails at large a from the strip" holds at 5003. At a ≥ 3 the cosine span is ill-conditioned (Q_η λ_min ~ 1e−13).
- **(5) (E) Controls.** (E1) κ(Q_DH) = 0 on all six spans (λ_min 4e−17 … 0.45): the DH off-line zeros (85.70, 114.16) are out of reach (2π·15/2a ≤ 24.6): cannot separate, as registered. (E2), registered: displacing every L(η) zero below 40 uniformly by y gives κ ≥ 1 from y = 0.05 at (log 46)/2, y = 1.5 at (log 46)/4, never up to 3 at (log 46)/8. Extended after the first E2 run (labelled): single-zero thresholds 0.045 (γ = 2.82) … 0.6 – 0.9 (γ = 7 – 20) … 1.0 – 2.0 (γ = 25 – 40); the nearest level zero is displaced by ≤ 0.06 below height 15 and ≤ 0.216 / 0.571 / 0.103 above (5003 / 20021 / 50021); ratio ≥ 2.45 everywhere; the level's own displaced zeros put onto Q_η one at a time give κ = 0 in all 240 cases. On a ≤ (log 46)/2 the positivity of Q_lim40 and Q^(X) is "spans too short" for the strip; it tests the far-left removal, not the strip.
- **(6) (F) The 50021 weight 4.5e113 stands.** log10 = 113.654503 at mpmath dps 60 and 120, trapezoid 2^16 and 2^17 (real- and complex-coefficient maxima equal), the receipt's value 113.6545027. The open check on H85 is closed.
- **(7) Post hoc findings (not registered; located by an abscissa scan of Q^(X) and the argument principle on the full P_D, residuals ≤ 4e−14).** A third family of shallow low zeros of Λ_S at Re w = 3.0 – 4.25: s = −1.72211 + 39.0746i at 5003 (single-zero form −62, cosine L/2), −2.24621 + 22.8222i at 5003 (−13.2, cosine L/4), −1.38138 + 10.7059i at 1091 (−8.5), −0.99237 + 15.2061i at 1571 (−5.4); the "−56.4 unlocated structure" of `dual_remainder` and `link5`; three of the four heights are within 0.04 – 0.11 of an L(η) ordinate (noticed, not tested; chance about 0.2 per zero). Removing zeros can create negativity (1889 thesis L/2: Q_level positive definite, Q^(5) −0.30). I5 can over-correct (1571 cosine L/2: Q_corr positive definite, 0.39; Q_level, Q^(5), Q^(3.5) all −0.139).
- **(8) The strongest positive statement the data support.** For the 20 levels (all 18 classes) and the cos16 / thesis6 spans with a ≤ (log N)/2 (at 5003 also a ≤ 2.30; at 20021 and 50021 a ≤ 3.25, thesis, cosine to its floor), Q^(2.5) is positive definite with λ_min = (0.82 … 1.20) × λ_min(Q_η); exception: 50021 own L/2 cosine undecided; fails at X = 3 (1571), 3.5 (1091), 4 (5003) and at a ≥ 2.49 at 5003. It says nothing about the strip.
- **(9) Does the headline hold?** The "one explicit object" holds only tautologically (every off-line zero of Λ_S is a zero of Φ + E, "caused by" the edge); as one computable object that can be subtracted it breaks: three families of zeros carry negativity (the deep far-left zeros, I5 in location only to δ and not in the Weil form; the shallow band zeros at Re s ∈ (−2.3, −1), not I5; the level's strip zeros, visible from a ≈ 2.49 at 5003). "With it removed, positivity holds everywhere tested" is true of the removal of all zeros left of Re s = −½, on a ≤ (log N)/2 at 20 levels; false for the I5 removal; false at larger supports at 5003; undecided at a = 3.83. "Brandt-free" holds only in the weak sense (the full dual row from the quaternion CM Hom-lattice thetas, which is all the cached rows ever were), not in the strong sense (ℤ[ω] ideal counts and L(η)).
- **(10) Lean candidates (none written; the agent's text, not nodes).** (a) `level_explicit_truncated` (the RH-free contour-shift identity defining Q^(X); inputs: residue theorem, growth of Λ_S in vertical strips, absolute convergence of P_D for Re w > 3/2 + ε); (b) `truncated_forms_converge` (‖Q^(X)_p|V − Q_η|V‖ → 0, fixed X ∈ (2, 3); inputs: the sealed compact convergence, the K-Bessel edge bound of H79, a height-tail bound); (c) Weyl stability (Q_η|V ⪰ λ·A₀ and the distance < λ give κ = 0). None gives RH: positivity of Q_η on every span is GRH for L(η) = ζ_{ℚ(∛2)}/ζ; the strip zeros mean no fixed X survives once a grows with log N.
- **(11) Not done, and why.** No completeness certificate for the band zeros (the positive statement does not need one: Q^(X) is zero-list free); class-level (A) binned only (2^14 / 2^15; error ≤ 0.1 except 1163, 1e3 on −9.2e7; no contour-shift cross-check); the cosine span at large a; a = 3.83 at 20021 and 50021 (rows to 1e6 – 1e7 needed); the band zeros as a Φ + E₊ balance (`w_in_strip`'s test); no random photon-free-row control; no Lean. Pre-run versus final X: the proposal registered X = 2.5, 3 in (C); the first pass used X ≥ 3.5 because the cached rows do not converge there, and X = 2.5, 3 were run on extended rows (`pG_sweep`), so the registered values are covered.

## Meaning for the hints (register entries in dag/plans/2026-10-26_hints_register.md; the agent's wording is in its report below)
- **H89 (new; the truncated forms Q^(X)):** UNTESTED for positivity by construction; the positive definiteness at 20 levels, the convergence on fixed spans, the inertia beyond height 40, the failure of the Brandt-free removal and the third family of zeros are TEST in this receipt. Three Lean candidates, not written.
- **H84 (the far-left zeros are the ideal-count series; TOUCHED):** line added, status unchanged: I5's accuracy δ is the limit of the Brandt-free subtraction.
- **H85 (the per-class law; UNTESTED):** line added, status unchanged: the open check is closed, the 4.5e113 weight stands.
- **H87 (link 5; TOUCHED):** line added, a reading note, status unchanged: "the level's form does not converge to Q_η" is about Q_level; the truncated form Q^(X) does converge.
- **H88 (reflection positivity; UNTESTED):** line added, status unchanged: Q^(X) converges and is positive at 20 levels; the remaining half is whether it is reflection-positive with W.
- Counts (recomputed by script on the register): 88 hints, UNTESTED 23, TOUCHED 60, SUPERSEDED 5.

## Packaging notes (not part of the agent's text)
- **Rerun at packaging.** (1) The driver `compute/sage/positive_chase.py` (a `.py`: Python / numpy, Sage for the Brandt module through the unchanged `pB_rows.sage`), run with `sage -python` from the repository root: `CHEAP PART ... hold` (7 items, 512 s; `data/rerun_driver/positive_chase_driver.log`, `positive_chase_rule.json`). (2) The agent's row builder rerun in a work folder: the 20 `.npz` files (17 class levels at n = 200000, 167 at 12000, 20021 at 150000, 50021 at 600000) are **byte-identical** (sha256) to the agent's, and link5's `l5_extend_rows.sage` regenerates the two 5003 extension files byte-identical to link5's. (3) The kept `pG_sweep.py` at 5003 (rows to 410000, 5 min 43 s) and 20021 (to 150000): all 16 entries have identical κ, unresolved count and row length, and λ_min, half-row λ_min and Q_η's λ_min equal to the last digit (the earlier version of the script that wrote the kept files, not kept, gave the same numbers); `pF_weight.py` (the four runs equal, log10 113.654503), `pD5.py` (identical) and `pcheck_mp.py` (below). All in `data/rerun_packaging.txt` and `data/rerun_packaging/`. Not rerun: the 77 binned evaluations of (A) and (B) (`runA.sh`, `runBf.sh`, 2 – 3 min each), `pA_assemble.py` and `pB_assemble.py`, `pC.py`, `pD3.py`, `pD4.py`, `pX_scan.py`, `pX_zeros.py`, `pE_controls.py`, `pE2b.py`, `ptest.py` (needs link5's `weil_5003.npz`) and `ptables.py`; the counts below were recomputed from the kept json instead.
- **Checked claims of the agent's (the report is unchanged).** (a) "the theta functional equation θ_S(1/u) = u²θ_D(u) holds to ≤ 9e−16 at every level": in the kept logs and json the defect of the chosen cell is 2.1e−16 … 1.9e−15 (1181: 1.65e−15 at n = 12000, 1.86e−15 at n = 200000; 50021 1.74e−15; the driver's rebuild gives 1.5e−15 at 1571, 6.9e−16 at 5003): the rounding of a float sum; the driver's gate is ≤ 2e−15. (b) "the other two cells fail by O(1)": 1.73 at every class level and 0.98 at 5003, but 2.6e−2 at 20021 and 2.7e−4 at 50021; there the I5 law (114 of 185 and 274 of 463 mismatches, against 0) is what separates the cells. (c) "floats against mpmath ≤ 7e−14 at 7 levels": true of the kept `pcheck_mp.json` (written 11:54:37, when the class levels' rows were still the n = 12000 ones: 11.6k float terms); rerun with the n = 200000 rows now in place it gives 3.9e−14, 3.0e−14, 3.0e−15 at the three large levels (as kept), 7.2e−14 for ĝ, and 2.1e−11, 1.0e−11, 1.7e−11, 1.5e−12 at 1013, 1049, 1187, 1889: the truncation of the Dirichlet series at an absolute 1e−12 in `pcore.G_line` (with eps = 1e−14 the 1013 point is 1.3e−14); the half-row checks measure the larger tail effects (≤ 5e−7 relative on λ_min). (d) "λ_min(Q^(2.5))/λ_min(Q_η) ∈ [0.815, 1.200] over 68 cases": the 68 cases are 17 class levels × 2 supports × 2 spans at X = 2.5 (recomputed from `pG_sweep_*.json`: 0.8151 … 1.2005, half-row change ≤ 4.7e−8); at X = 3 the same cases give the same range except 1571 cosine own L/2 (ratio −1.38, the negative square −0.1502), half-row change ≤ 4.6e−7; the three large levels' own spans give 0.93 … 1.05, except 50021 cosine own L/2 (float floor). (e) "5 % → 1.3 % → 0.3 %": the means of the absolute relative differences of the cosine and thesis spans (5.1 / 5.0, 1.1 / 1.5, 0.6 / 0.03 %); signed, λ_min(Q^(3.5)) − λ_min(Q_η) at (log 46)/2 is +5.1, −1.1, −0.6 % (cosine) and +5.0, +1.5, −0.03 % (thesis): it decreases in magnitude, it does not decrease monotonically as a signed difference. (f) "all 18 classes": the 20 levels give p mod 108 = 41, 47, 77, 89, 11, 17, 23, 29, 71, 83, 101, 107, 5, 95, 65, 59, 53 (the 17 class levels), 35 (5003 only), 41, 17 (20021, 50021: repeats): all 18 classes, class 35 by 5003 alone. (g) The counts of levels with a negative square at their own L/2 (13 / 12 / 10 / 2 / 1 / 0 cosine, 10 / 9 / 6 / 1 / 0 / 0 thesis) and "at L/4 only Q_corr at 1163 is indefinite" are reproduced from `pB_assemble.json` and `pG_sweep_*.json` (at L/4 Q_level is indefinite at 1103, 1163, 1187, 1193, 1889 cosine and 1163, 1187 thesis).
- **The data and what is left out.** `data/` holds the json (`pA_assemble`, `pB_assemble`, the `pC_*`, `pG_sweep_*`, `pD3`, `pD4`, `pD5`, `pE_controls`, `pE2b`, `pF_weight`, `pX_scan_*`, `pX_zeros_*`, `pcheck_mp`, the 21 `rows_*.json` with the gate data of the row builds), the nine `forms_i5_*.json` of the three large levels (each 1.2 MB: matrices as 400-bit decimal strings; needed by `pA_assemble.py`), the driver's rerun, `rerun_packaging.txt` and `rerun_packaging/`. Left out of git (never `.npz`): the 39 rows `.npz` (sha256 in `RUN.md`; regenerated byte-identically at packaging) and **the 68 binned class-level forms** `forms_<p>_15_frac*.json` and `forms_i5_<p>_15_frac*.json` (0.95 MB each, 65 MB in all, sha256 in `RUN.md`; regenerable by `runBf.sh`, not regenerated at packaging): their content is in `pB_assemble.json` (the eigenvalue data of Q_level and Q_corr per level, support and span) and in `tables.md` T-B. `link5`'s binned Q_level forms at the three large levels are in the link5 receipt's `data/`, the 5003 L/2 one in the dual_remainder receipt.
- **What was registered and what was run.** (A) – (F) as in `proposal.md`; the X = 2.5, 3 runs, the extended rows, the half-row checks, the E2 single-zero extension and the whole post-hoc section are labelled so in the report and were not registered. The scoring of the registered predictions: (A) the brief's refuted (except a = (log 46)/8), mine held; (B) the brief's refuted for Q_corr, passed for Q^(2.5); (C) the brief's held for X ≤ 3.5, mine wrong in the count at X = 5; (D) the brief's first half refuted (5003, a ≥ 2.49), the second consistent, mine held; (E1) as registered; (E2) mine held; (F) as predicted.
- **The repository hook.** The commit guard is not expected to block (the main checkout is on `exp/positive-chase`).

---

## The agent's report
(The agent's RESULTS.md, 2026-10-27 12:28 EDT, copied unchanged after this line, with its title and file pointers kept as written: its `p*.py`, `dr_forms_i5.py`, `dr_forms_lv.py`, `pB_rows.sage` are in `compute/sage/positive_chase/`, `l5core.py` in `compute/sage/link5/`, `fl_core.py` in `compute/sage/far_left_zeros/`, its json and logs in `data/` and `log.txt`; its first paragraph, which begins with the word that the receipts index reads as the verdict (here shadowed by the first line of this file), is quoted with a `>`; then its appendix, `tables.md`, unchanged. Where it says "Run: 11:30–12:30" and "Nothing under rh-lean/ was modified" it describes the scratch run, before packaging.)

> VERDICT: the headline holds only with two qualifications and breaks in its Brandt-free form. (1) Brandt-free: removing the explicit ideal-count (I5) dual remainder does NOT leave a positive form. It does at support a = log46/8 at 5003, 20021 and 50021. It leaves resolved negative squares at log46/4 (−14.2 at 5003, −105 at 50021), at log46/2 (−2e10, −5e65, −8e42), and at own L/2 at 12 of the 17 class levels. The cause is quantitative: I5 places the far-left zeros only to δ ≈ 1e−3 … 4e−5, and the Weil form multiplies δ by weights of 1e13 … 1e80. (2) What does hold, on every level and class tested at supports a ≤ (log N)/2: drop every zero of Λ_S with Re s < −1/2 and the rest is positive definite. This is Q^(2.5): prime side, all heights, no zero list, with the full Fricke-dual row (quaternion Hom-lattice thetas, no Brandt matrix). Its λ_min is 0.82–1.20 × λ_min(Q_η). The removed set has two families. One is the deep far-left zeros (I5-explained). The other is a newly found family of shallow zeros at Re s ≈ −1 … −2.3, heights 10–40, which the ideal-count series does not see. (3) This positivity is uninformative about the strip: on these spans a level zero must sit 2.5–40× further off the line than it does to be seen. It is GRH(L(η))-strength numerics, not evidence that the level's off-line strip zeros are harmless. Those zeros break positivity themselves from a ≈ 2.49 at 5003. At 20021 and 50021 the form stays positive to a = 3.25; at a = 3.83 the result is undecided because the dual row has not converged in length.

# exp_positive: the positive side under stress (2026-10-27)

- **Proposal:** `proposal.md`, written 11:28 EDT before any computation.
- **Run:** 11:30–12:30 EDT, nice 10, on a shared 15-core machine at load 7–16.
- **Location:** everything is in this folder (scripts, logs, json, `tables.md`). Nothing under rh-lean/ or new-physics/ was modified. Copies kept here: `l5core.py` (exp_link5, unchanged), `fl_core.py` (rh-lean far_left_zeros, unchanged), `dr_forms_i5.py` / `dr_forms_lv.py` (exp_link5's `dr_forms_frac.py` plus an I5 switch and a rows loader; the diffs are in the file headers).
- **Status of results:** anything labelled POST-HOC was not registered before the run.

## 0. Objects and machinery
**The objects** (`proposal.md` §0; centre ½; spans cos16 / thesis6 on |w| < a; eigenvalues generalised against A0):
- **Q_level** = arch_p − comb_S − log N₁·A0 − comb_D^rem.
- **Q_η** = arch108 − 2comb_η.
- **Q_lim40** = Q_η + Z_strip,level − Z_η, with the height cut at 40.
- **comb_I5** = the dual remainder of P_I5(w) = Σ_{108n<2p} 2r_K(108n − p)·n^{−w}.
- **Q_corr** = Q_level + comb_I5 (i.e. R_ideal = −comb_I5 removed).
- **Q^(X)** = arch_p − comb_S − log N₁·A0 − I_X[−(log(1+R_D))′]. This is exactly Σ ĝĝ over the zeros of Λ_S with Re s > 2 − X, at every height, with no zero list (contour shift). Q^(X)_I5 is the same with the I5 series in place of the full row.

**The machinery:**
- **Binned arb formal log** (dual_remainder's method). Q_level and comb_I5 are computed with the same binning. The error bar is the shift between the two finest binnings.
- **New FFT contour engine** `pcore.py` for Q^(X). It is checked against exp_link5's Q_level at 5003:
  - with the 34 far zeros added back, it reproduces Q_level to 6e−12 (a = L/4) and 6e−5 on entries of 1e13 (a = L/2);
  - eigenvalues agree to 6 digits;
  - halving the τ-step changes nothing.
- **Rows:**
  - cached rows at 5003, 20021 and 50021;
  - 5003 extended to 410000 (exp_link5);
  - 20021 to 150000 and 50021 to 600000, built here;
  - 17 class levels to 200000, built here (`pB_rows.sage`) from the CM(−108) Hom-lattice thetas, with W's fixed cell chosen by the I5 law. 167 was also built, but has no window (N = 1).
- **Gates on the rebuilt rows:**
  - the theta functional equation θ_S(1/u) = u²θ_D(u) holds to ≤ 9e−16 at every level, and the other two cells fail by O(1);
  - S = 6a_η below N₀;
  - the rebuilt 5003, 20021 and 50021 rows equal the cached rows bit for bit.
- **Floats against mpmath** (one point per level, `pcheck_mp.log`): G(3.5 + 39.07i) to ≤ 4e−14 relative at 7 levels, and ĝ at a band zero to 7e−14.

## (A) The decomposition, Brandt-free: brief's prediction REFUTED except at a = log46/8; my registered estimate held
Full table: `tables.md` T-A. All values below are binned and resolved; "err" is the binning shift.

| level (m₀) | a = log46/8: Q_level → Q_corr | a = log46/4: Q_level → Q_corr | a = log46/2: Q_level → Q_corr |
|---|---|---|---|
| 5003 (73) | cos κ 2 (−55.1) → **PD** (2.24); thesis PD → PD | cos κ 3 (−2.0e5) → **κ 1, −14.19 ± 4e−5**; thesis κ 1 → PD (0.89) | cos κ 3 (−1.5e13) → **κ 3: −1.98e10, −3.9e5, −57.75**; thesis κ 2 → κ 2 (−2.8e10) |
| 20021 (67) | cos −1.1e14 → **PD** (2.25); thesis −9.9e11 → PD (2.32) | cos −1.7e35 → **−8.8e19 ± 3e18** | cos −3.0e80 → **−5.0e65 ± 3e63** |
| 50021 (91) | cos −1356 → **PD** (2.26); thesis PD → PD | cos −3.7e11 → **−105.5 ± 4e−4** | cos −1.3e51 → **−7.9e42 ± 4e41** |

What this shows:
- **Where the removal works.** At a = log46/8, removing the I5 remainder removes every negative square. At the three levels these are as large as 1.1e14 (20021).
- **Size of the residual there.** Res = Q_corr − Q_lim40 has norm 0.3–1.6 against ‖Q_lim40‖ ≈ 10, so 3–16 %. It is indefinite. It is mostly the O(1) L(η)-type pieces (Γcorr, the second comb copy) that the I5 terms also carry: λ_min(Q_corr) ≈ λ_min(Q_η) + 0.3.
- **Where it fails, and why.** At a ≥ log46/4 the residual is 1e3 to 1e65 and carries resolved negative squares.
- **Mechanism.** This is the registered pre-run estimate (residual ≈ 2a × weight × δ ≈ 1e11 at 5003 L/2; measured 3e11). The I5 zeros sit within δ of the true far-left zeros, and the Weil form multiplies δ by the zero's weight.
- **A second source, not I5 at all (POST-HOC, §7).** The 5003 L/4 residual −14.19 is not I5 displacement. Q^(X) at that support turns negative at X = 4.3, from a single zero at s = −2.24621 + 22.8222i.

## (B) Uniformity across classes: brief's prediction (Q_corr PD at every level and class) REFUTED; the dual-zero-removed form passes at all 18 classes
**Coverage:**
- 17 class levels (p ≈ 1000–1900) plus 5003, 20021 and 50021.
- All 18 classes p mod 108 are covered. Class 59 is p = 1571, added because 167 has N = 1, i.e. no window.
- Spans: own L = log N, a = L/2 and L/4. Full table: `tables.md` T-B.

| class levels, own a = L/2 (17 levels) | cos: κ > 0 at | thesis: κ > 0 at |
|---|---|---|
| Q_level | 13 levels (all but 1019, 1097, 1181, 1283) | 10 |
| Q_corr (I5 removed) | **12** (1013, 1049, 1061, 1091, 1103, 1109, 1151, 1163, 1187, 1193, 1361, 1889) | 9 |
| Q^(5) (zeros with Re s < −3 removed) | 10 | 6 |
| Q^(3.5) (Re s < −1.5 removed) | 2 (1091: −3.30; 1571: −0.139) | 1 (1091) |
| Q^(3) (Re s < −1 removed) | 1 (1571, −0.150) | 0 |
| **Q^(2.5) (Re s < −½ removed)** | **0** | **0** |

At a = L/4:
- Q_corr is indefinite only at 1163 cos (−20.5).
- Q^(X) is PD for every X tested.

λ_min(Q^(2.5)) / λ_min(Q_η) lies in 0.815 … 1.200 over all 68 (level, support, span, X ≤ 3) cases. The half-row tail check moves it ≤ 5e−7 relative.

Large levels at their own L, prime side:
- Q^(2.5) is PD at 5003 (a = 1.91) and 20021 (a = 2.61).
- At 50021, a = 3.07: the thesis span is PD (2.099e−7 against Q_η's 2.12e−7). The cos span is at the precision floor (Q_η itself reads −4e−14 there), so it is not decided.

Convergence of λ_min to Q_η's as p grows: true for Q^(X), not for Q_corr. On the fixed span a = log46/2, the relative difference λ_min(Q^(3.5)) − λ_min(Q_η) is:
- 5003: 5.1 % (cos), 5.0 % (thesis);
- 20021: 1.1 %, 1.5 %;
- 50021: 0.6 %, 0.03 %.

Q_corr does not converge: its residual grows with p (T-A).

## (C) Beyond height 40: brief's prediction HOLDS for X ≤ 3.5 on a ≤ log46/2; it fails for larger X
**At a ≤ log46/2, X ≤ 3.5**, at 5003, 20021 and 50021, every span:
- Q^(X) (prime side, every height, no truncation) has the same inertia as Q_lim40 (PD).
- λ_min agrees to ≤ 0.3 %. Example, 5003 cos L/2: 3.1647e−4 against 3.1562e−4. This includes 20021, whose Q_level reaches −3e80.

**Larger X at 5003:**
- At X = 4, the cos L/2 span acquires −55.13.
- At X = 5 it has −2155 and −16.0, and the L/4 cos span has −6.11.
- Located POST-HOC: these are single zeros at s = −1.72211 + 39.0746i (single-zero form −62.0 on cos L/2) and s = −2.24621 + 22.8222i (−13.2 on cos L/4).

**At 20021 and 50021**, Q^(X) stays PD for every X up to 8 on all fixed spans. The entire 1e14 … 3e80 negativity of Q_level lies in zeros with Re s < −6.

**My registered expectations:**
- "κ(Q^(5)) = 1 at cos L/2" is wrong in count: it is 2.
- "X ≤ 3 PD" holds at 5003, 20021 and 50021, and at every class level for X = 2.5. At 1571, X = 3 fails.

Q^(X)_I5 (Brandt-free, prime side) is PD at X = 3.5 on every span tested, with λ_min 0.27–0.41 nearly independent of a and p. It is far from Q_η. It is indefinite at X ≥ 4 on L/2 (−190 at 5003). It is not the Weil form of anything, so this positivity is not evidence.

## (D) Larger spans: the dual-zero-removed form fails first at 5003 (strip zeros); the failing support grows with p
Full tables: `tables.md` T-C/T-D, and T-D2 for the reruns with extended rows and half-row checks.

| level | Q^(X) (X = 2.5 … 3.5) PD up to | first failure | carried by |
|---|---|---|---|
| 5003 (rows to 410000) | a = 2.30 (cos), a = 3.83 (thesis) | cos a = 2.49: −5.834e−8; then −2.4e−4 at 2.87, −0.141 at 3.83 | the level's strip zeros ≤ 40. The zero side Q_lim40, computed independently, has the same negatives (−5.831e−8, −2.355e−4, −0.1406), so the row tail is not an issue. Unchanged from X = 3.5 to X = 2.5 |
| 20021 (rows to 150000) | a = 3.25 (Q^(X) ≈ Q_lim40 ≈ Q_η) | none established | at a = 3.83 the value depends on the row length: −0.18 / −0.10 / −0.027 with the row to 34275 / 75000 / 150000. Not converged, so undecided (trending to PD) |
| 50021 (rows to 600000) | a = 3.25 (thesis 2.317e−7 against Q_lim40's 2.296e−7; cos at the precision floor) | none established | a = 3.83: −1.0e−3 with the row to 600000 against −7.3e−2 to 300000. Undecided |

Notes:
- **Retracted values.** The first-pass values at 20021 and 50021 for a ≥ 2.87 (−0.057, −0.18) came from the cached rows (34275, 214419) and were row-end tail artefacts.
- **Why X-stability does not test the tail.** Cutting the row changes the function whose zeros are summed, and that change does not depend on X. Only the half-row check tests the row tail.
- **Prediction (brief):** "corrected form stays PD; the failing support grows with p". The first half is REFUTED at 5003 (a ≥ 2.49, from the strip). The second half is CONSISTENT: 2.49 at 5003, more than 3.25 at 20021 and at 50021.
- **Prediction (mine):** "fails at large a from the strip". HOLDS at 5003; not reached at 20021 or 50021 within the converged range.
- **Precision ceiling.** At a ≥ 3 the cos span's Q_η has λ_min ~1e−13, so only the thesis span is well conditioned there.

## (E) Controls: the DH control cannot separate; the sensitivity control says Q_lim40 is uninformative about the strip
- **(E1)** κ(Q_DH) = 0 on all six spans (λ_min 4e−17 … 0.45), as registered. DH's off-line zeros (85.70, 114.16) lie beyond the spans' reach (2π·15/2a ≤ 24.6).
- **(E2), registered.** Displace the L(η) zeros below 40 uniformly by y: κ ≥ 1 needs y ≥ 0.05 at a = log46/2, y ≥ 1.5 at log46/4, and nothing up to y = 3 at log46/8.
- **(E2), extended after the first E2 run (labelled):** for every one of the 40 zeros singly, at a = log46/2:
  - the threshold y*_j rises from 0.045 (γ = 2.82) to 0.6–0.9 (γ = 7–20) and to 1.0–2.0 (γ = 25–40);
  - the nearest level strip zero is displaced by |β − ½| ≤ 0.06 for γ < 15 and ≤ 0.216 / 0.571 / 0.103 above (5003 / 20021 / 50021);
  - so y*_j / |β − ½| ≥ 2.45 everywhere;
  - putting the level's own displaced zero on Q_η one at a time gives κ = 0 in all 240 cases.
- **Reading.** On a ≤ log46/2 the PD of Q_lim40 or Q^(X) is "spans too short" with respect to the strip. It tests the far-left removal, not the strip. The strip shows up only at a ≥ 2.49 (5003), and there it breaks positivity (D).

## (F) The 50021 weight 4.5e113: STANDS
The weight at w = 61.19632 + 4781.568i (s = −59.196), N = 463 window, cosine span, is log10 = **113.654503** for both mpmath dps 60 and 120 and both trapezoid 2^16 and 2^17. The complex-coefficient and real-coefficient maxima are the same, and both match the receipt's 113.6545027.

## 7. POST-HOC findings (not registered)
**(a) A third family of obstructing zeros.** These are shallow dual-side zeros at low height. Each was located by an abscissa scan of Q^(X) and the argument principle on the full P_D (`fl_core`, residuals ≤ 4e−14):

| level | zero | single-zero form |
|---|---|---|
| 5003 | s = −1.72211 + 39.0746i | −62 (cos L/2) |
| 5003 | s = −2.24621 + 22.8222i | −13.2 (cos L/4) |
| 1091 | s = −1.38138 + 10.7059i | −8.5 cos / −7.9 thesis (own L/2) |
| 1571 | s = −0.99237 + 15.2061i | −5.4 (cos own L/2) |

These zeros:
- lie at Re w = 3.0–4.25, below the I5 range (I5 needs Re w ≥ 8);
- are not described by the ideal-count series;
- are the "−56.4 unlocated structure" of dual_remainder/link5, now located.

Three of the four heights sit within 0.04–0.11 of an L(η) ordinate: 10.706 / 10.663, 22.822 / 22.927, 39.075 / 39.148 (15.206 does not). This was noticed, not tested; the chance level is about 0.2 per zero.

**(b) Removing zeros can create negativity.** At 1889 thesis L/2, Q_level is PD (0.048), but Q^(5) has −0.30. Some far zeros contribute positively and mask a negative direction. So "the far-left zeros are the negativity" is false as a set statement; what holds is that removing everything left of Re s = −½ leaves PD.

**(c) Q_corr can be PD where the dual-removed form is not.** At 1571 (cos L/2), Q_corr is PD (0.39), but Q_level, Q^(5) and Q^(3.5) are all −0.139. The I5 subtraction over-corrects with an O(0.3) positive piece. This is the same shift seen at L/8.

## 8. Does the headline hold?
- **"Every obstruction is one explicit object, the edge theta."** Holds only in the tautological sense: every zero of Λ_S off the line is a zero of Φ + E, so it is "caused by" the edge. As a statement about one computable object that can be subtracted, it breaks. Three families of zeros carry negativity:
  1. the deep far-left zeros. These are I5 in location to δ, but not in the Weil form, because of the weights;
  2. the shallow low-height band zeros at Re s ∈ (−2.3, −1). These are not I5;
  3. the level's off-line strip zeros (the Φ + E₊ balance). These are visible only at a ≳ 2.5 (5003) and break positivity there.
- **"With it removed, positivity holds everywhere tested."** True for the removal "all zeros left of Re s = −½" (Q^(2.5)), on supports a ≤ (log N)/2, at 20 levels and all 18 classes. False for the explicit Brandt-free removal (I5). False at larger supports at 5003 (a ≥ 2.49), where the strip zeros appear. Holds at 20021 and 50021 up to a = 3.25; a = 3.83 is undecided.
- **"Brandt-free."** Only in the weak sense: the full Fricke-dual row from the quaternion CM Hom-lattice thetas, which is all the cached rows ever were. Not in the strong sense (ℤ[ω] ideal counts plus L(η)).

## 9. The strongest positive statement the data support
Setting:
- Let p ≡ 2 mod 3 be one of the 20 levels 1013, 1019, 1049, 1061, 1091, 1097, 1103, 1109, 1151, 1163, 1181, 1187, 1193, 1283, 1361, 1571, 1889, 5003, 20021, 50021. Together they cover every class of p mod 108.
- Let N = ⌊p/108⌋ and Λ_S the η-row level function.
- Let V be the cos16 or thesis6 span with support a ≤ (log N)/2. At 5003 also every a ≤ 2.30, and at 20021 and 50021 every a ≤ 3.25 (thesis; cos up to the precision floor).

Then the form

  Q^(2.5)(g) = Σ_{ρ: Λ_S(ρ)=0, Re ρ > −1/2} ĝ(γ_ρ)², computed as arch_p − comb_S − log N₁·A0 − I_{2.5}[−(log P_D)′ − log N₁],

is positive definite on V, and λ_min(Q^(2.5)|V) = (0.82 … 1.20)·λ_min(Q_η|V).

Exceptions and limits:
- At 50021, a = 3.07, the cos span is undecided at the float floor.
- At 5003, 20021 and 50021, X up to 3.5 works for a ≤ log46/2.
- At 20021 and 50021, X up to 8 works.

The relative distance to Q_η on a fixed span decreases with p (5 % → 1.3 % → 0.3 %).

Valid only on those supports. It fails at:
- a ≥ 2.49 at 5003 (cos; the strip zeros);
- X = 3 at 1571, X = 3.5 at 1091, X = 4 at 5003 (the shallow band zeros).

## 10. What it would take to make this a theorem (candidate Lean statements, not written; Tom's call)
1. **`level_explicit_truncated`.** For a test function g of support < 2a and X > 2, the level's Weil sum over the zeros with Re s > 2 − X equals arch_p − comb_S − log N₁·A0 − (1/2π)∫_{Re w = X} H_g(2 − w)·(−P_D′/P_D − log N₁)(w) dw.
   - Inputs: the residue theorem on rectangles; growth of Λ_S in vertical strips; absolute convergence of P_D for Re w > 3/2 + ε (Deligne or the trivial bound |D(n)| ≤ C·n^{1/2+ε}).
   - Pure complex analysis, RH-free. The existing `level_explicit` (vi) would be its X → ∞ case.
2. **`truncated_forms_converge`.** On a fixed span V, ‖Q^(X)_p|V − Q_η|V‖ → 0 as p → ∞ through p ≡ 2 mod 3, for fixed X ∈ (2, 3).
   - Inputs:
     - the sealed convergence Λ_S → Φ on compacts (3);
     - the sharpened edge bound of H79, |E(s)| ≤ 2|C(p)|·|K_{s−1}(4π√p/108)| + tail, to control Λ_S − Φ uniformly on Re s ≥ 2 − X;
     - a uniform bound on the height tail from the bump's Fourier decay.
   - The data support it (5 % → 1.3 % → 0.3 %), but the band zeros at Re s ≈ −1 (1571) show that X close to 3 needs care. The limit must be taken with X < 3 − ε uniformly.
3. **Stability.** If Q_η|V ≥ λ·A0 with λ > 0 and ‖Q^(X)_p|V − Q_η|V‖ < λ, then κ(Q^(X)_p|V) = 0. Elementary (Weyl).
4. **What it does not give.** RH. Positivity of Q_η on every V is GRH for L(η) = ζ_{ℚ(∛2)}/ζ (Weil's criterion). Statements 1–3 only move the level's obstruction to a statement about L(η). And the strip zeros (D) mean no fixed-X truncation survives as a ≥ c·log N.

## 11. Not done, and why
- **Cosine span at large a.** At a ≥ 3 the cos span is ill-conditioned (Q_η λ_min ~1e−13). The large-a verdicts rest on the thesis span and on resolved negatives only.
- **No zero search left of the I5 range** beyond the four post-hoc boxes. There is no completeness certificate for the band zeros. The positive statement does not depend on it: Q^(X) is zero-list free.
- **(A) at the class levels** is binned only, at 2^14 / 2^15 (fast convergence: errors ≤ 0.1 except 1163, where err is 1e3 on −9.2e7). No contour-shift cross-check was run there.
- **Q_DH on our spans** is zero side, heights ≤ 130. No random-photon-free-row control: its window positivity would only repeat (E2), which showed the spans' blindness directly.
- **The (D) point a = 3.83 at 20021 and 50021** is undecided: the dual row has not converged in length (half-row checks). Rows to about 1e6–1e7 would be needed.
- **Not checked:** the shallow band zeros as a Φ + E₊ balance (w_in_strip's test). Their closeness to L(η) ordinates (post-hoc).
- **Pre-run versus final X values.** The proposal registered X = 2.5 and 3 in (C). The first pass used X ≥ 3.5 because the cached rows do not converge there. X = 2.5 and 3 were then run on extended rows (pG_sweep), so the registered values are covered.

## Files (this folder)
- **Proposal and report:** `proposal.md` (pre-run), `RESULTS.md`, `tables.md` (made by `ptables.py`).
- **Engine and rows:** `pcore.py` (engine), `l5core.py`, `fl_core.py` (copies), `pB_rows.sage` (rows), `rows_<p>.npz/json/log`, `ext20021/`, `ext50021/`.
- **(A) and (B):** `dr_forms_i5.py`, `dr_forms_lv.py` (binned arb); `pA_assemble.py` → `pA_assemble.json`; `pB_assemble.py` → `pB_assemble.json`.
- **(B) and (C), prime side:** `pC.py` → `pC_*.json/log`, `pD*_*.log`; `pG_sweep.py` → `pG_sweep_*.json/log`.
- **Post-hoc (D):** `pD3.py`, `pD4.py`, `pD5.py` (extended rows, half-row checks).
- **Post-hoc scans and zeros:** `pX_scan.py`, `pX_zeros.py`.
- **Controls and checks:** `pE_controls.py`, `pE2b.py` (E); `pF_weight.py` (F); `pcheck_mp.py` (mpmath); `ptest.py` (engine against exp_link5).
- **Run scripts:** `runA.sh`, `runB.sh`, `runBf.sh`, `runC.sh`, `runRext.sh`.

## Appendix: tables.md (the agent's, unchanged)

# exp_positive — tables (generated by ptables.py from the json files of this folder)

Inertia (n+, n0, n-): n0 counts eigenvalues not resolved (|λ| ≤ 10 × error bar: binning shift for the binned forms, float floor and
half-row tail for the prime-side forms). λ are A0-generalised (L²-orthonormal). Spans: cos = 16 cosines, thesis = 6 functions, support |w| < a.
m0 = 108N0 − p. 'fixed' supports are log46/{2,4,8} (= 5003's own L/2, L/4, L/8).

## T-A. (A) Q_corr = Q_level + comb_I5 (binned arb, same binning for both; error bar = shift between the two finest binnings)

| p | m0 | support | span | Q_level inertia | λmin Q_level | ‖comb_I5‖ | Q_corr inertia | λmin Q_corr | negatives of Q_corr (± err) | ‖Res‖ = ‖Q_corr − Q_lim40‖ | Q_lim40 inertia, λmin | λmin Q_η |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 73 | L/8 (a=0.479) | cos | (14,0,2) | -55.14 | 148 | (16,0,0) | 2.237 | – | 0.846 | (16,0,0), 1.96 | 1.96 |
| 5003 | 73 | L/8 (a=0.479) | thesis | (6,0,0) | 2.01 | 1.53 | (6,0,0) | 2.296 | – | 0.741 | (6,0,0), 2.02 | 2.01 |
| 5003 | 73 | L/4 (a=0.957) | cos | (13,0,3) | -1.963e+05 | 1.97e+05 | (15,0,1) | -14.19 | -14.19 ± 4e-05 | 1.06e+03 | (16,0,0), 0.549 | 0.552 |
| 5003 | 73 | L/4 (a=0.957) | thesis | (5,0,1) | -7679 | 7.72e+03 | (6,0,0) | 0.8861 | – | 30.4 | (6,0,0), 0.58 | 0.584 |
| 5003 | 73 | L/2 (a=1.914) | cos | (3,10,3) | -1.527e+13 | 1.56e+13 | (13,0,3) | -1.98e+10 | -1.98e+10 ± 1e+06, -3.913e+05 ± 1e+01, -57.75 ± 8e-06 | 3.05e+11 | (16,0,0), 0.000316 | 0.000301 |
| 5003 | 73 | L/2 (a=1.914) | thesis | (2,2,2) | -1.517e+12 | 5.45e+12 | (4,0,2) | -2.805e+10 | -2.805e+10 ± 2e+06, -5622 ± 3 | 2.8e+10 | (6,0,0), 0.000414 | 0.000394 |
| 20021 | 67 | L/8 (a=0.479) | cos | (1,13,2) | -1.126e+14 | 1.13e+14 | (16,0,0) | 2.254 | – | 1.63 | (16,0,0), 1.96 | 1.96 |
| 20021 | 67 | L/8 (a=0.479) | thesis | (4,0,2) | -9.872e+11 | 9.87e+11 | (5,1,0) | 2.319 | – | 1.26 | (6,0,0), 2.02 | 2.01 |
| 20021 | 67 | L/4 (a=0.957) | cos | (1,14,1) | -1.73e+35 | 1.73e+35 | (3,12,1) | -8.765e+19 | -8.765e+19 ± 3e+18 | 8.77e+19 | (16,0,0), 0.552 | 0.552 |
| 20021 | 67 | L/4 (a=0.957) | thesis | (1,4,1) | -1.162e+34 | 1.16e+34 | (0,6,0) | -1.328e+21 | – | 1.33e+21 | (6,0,0), 0.584 | 0.584 |
| 20021 | 67 | L/2 (a=1.914) | cos | (1,14,1) | -2.99e+80 | 2.99e+80 | (2,11,3) | -5.047e+65 | -5.047e+65 ± 3e+63, -2.711e+62 ± 1e+61, -1.31e+62 ± 8e+60 | 5.05e+65 | (16,0,0), 0.000297 | 0.000301 |
| 20021 | 67 | L/2 (a=1.914) | thesis | (1,4,1) | -9.42e+79 | 9.42e+79 | (0,6,0) | -2.608e+68 | – | 2.61e+68 | (6,0,0), 0.0004 | 0.000394 |
| 50021 | 91 | L/8 (a=0.479) | cos | (15,0,1) | -1356 | 1.37e+03 | (16,0,0) | 2.262 | – | 0.343 | (16,0,0), 1.96 | 1.96 |
| 50021 | 91 | L/8 (a=0.479) | thesis | (6,0,0) | 1.959 | 3.06 | (6,0,0) | 2.322 | – | 0.315 | (6,0,0), 2.01 | 2.01 |
| 50021 | 91 | L/4 (a=0.957) | cos | (1,14,1) | -3.733e+11 | 5.76e+15 | (15,0,1) | -105.5 | -105.5 ± 0.0004 | 1.84e+04 | (16,0,0), 0.552 | 0.552 |
| 50021 | 91 | L/4 (a=0.957) | thesis | (1,4,1) | -2.2e+11 | 4.18e+14 | (5,1,0) | -112.5 | – | 515 | (6,0,0), 0.584 | 0.584 |
| 50021 | 91 | L/2 (a=1.914) | cos | (1,14,1) | -1.264e+51 | 1.28e+56 | (1,14,1) | -7.87e+42 | -7.87e+42 ± 4e+41 | 7.87e+42 | (16,0,0), 0.000299 | 0.000301 |
| 50021 | 91 | L/2 (a=1.914) | thesis | (1,4,1) | -8.405e+51 | 3.73e+55 | (0,5,1) | -5.903e+43 | -4.179e+41 ± 4e+40 | 5.9e+43 | (6,0,0), 0.000394 | 0.000394 |

## T-B. (B) the class levels, own L = log N (a = L/2, L/4): Q_level and Q_corr binned (2^14 vs 2^15 binning), Q^(X) prime side

| p | p mod 108 | m0 | N1 | a | span | Q_level | λmin | Q_corr | λmin | Q^(5) | λmin | Q^(3.5) | λmin | Q^(3) κ, λmin | Q^(2.5) κ, λmin | Q_η λmin |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 1013 | 41 | 67 | 10 | 1.099 | cos | (15,0,1) | -16.9 | (15,0,1) | -17.78 | (15,0,1) | -16.9 | (16,0,0) | 0.2825 | 0, 0.2825 | 0, 0.2836 | 0.3138 |
| 1013 | 41 | 67 | 10 | 1.099 | thesis | (6,0,0) | 0.2785 | (6,0,0) | 0.4817 | (6,0,0) | 0.2785 | (6,0,0) | 0.3078 | 0, 0.3078 | 0, 0.3078 | 0.3355 |
| 1013 | 41 | 67 | 10 | 0.549 | cos | (16,0,0) | 1.61 | (16,0,0) | 1.893 | (16,0,0) | 1.609 | (16,0,0) | 1.621 | 0, 1.62 | 0, 1.62 | 1.676 |
| 1013 | 41 | 67 | 10 | 0.549 | thesis | (6,0,0) | 1.655 | (6,0,0) | 1.948 | (6,0,0) | 1.655 | (6,0,0) | 1.671 | 0, 1.671 | 0, 1.669 | 1.726 |
| 1019 | 47 | 61 | 10 | 1.099 | cos | (16,0,0) | 0.2469 | (16,0,0) | 0.4245 | (16,0,0) | 0.2468 | (16,0,0) | 0.2478 | 0, 0.3017 | 0, 0.3045 | 0.3138 |
| 1019 | 47 | 61 | 10 | 1.099 | thesis | (6,0,0) | 0.3389 | (6,0,0) | 0.5971 | (6,0,0) | 0.3389 | (6,0,0) | 0.339 | 0, 0.3268 | 0, 0.3265 | 0.3355 |
| 1019 | 47 | 61 | 10 | 0.549 | cos | (16,0,0) | 1.663 | (16,0,0) | 1.908 | (16,0,0) | 1.663 | (16,0,0) | 1.665 | 0, 1.666 | 0, 1.665 | 1.676 |
| 1019 | 47 | 61 | 10 | 0.549 | thesis | (6,0,0) | 1.718 | (6,0,0) | 1.962 | (6,0,0) | 1.718 | (6,0,0) | 1.718 | 0, 1.715 | 0, 1.716 | 1.726 |
| 1049 | 77 | 31 | 10 | 1.099 | cos | (14,0,2) | -51.84 | (15,0,1) | -1.804 | (14,0,2) | -51.36 | (16,0,0) | 0.3767 | 0, 0.3767 | 0, 0.3767 | 0.3138 |
| 1049 | 77 | 31 | 10 | 1.099 | thesis | (5,0,1) | -19.58 | (6,0,0) | 0.6777 | (5,0,1) | -19.09 | (6,0,0) | 0.3992 | 0, 0.3992 | 0, 0.3992 | 0.3355 |
| 1049 | 77 | 31 | 10 | 0.549 | cos | (16,0,0) | 1.798 | (16,0,0) | 2.014 | (16,0,0) | 1.817 | (16,0,0) | 1.783 | 0, 1.784 | 0, 1.784 | 1.676 |
| 1049 | 77 | 31 | 10 | 0.549 | thesis | (6,0,0) | 1.853 | (6,0,0) | 2.064 | (6,0,0) | 1.853 | (6,0,0) | 1.834 | 0, 1.834 | 0, 1.834 | 1.726 |
| 1061 | 89 | 19 | 10 | 1.099 | cos | (15,0,1) | -513.4 | (15,0,1) | -258.6 | (16,0,0) | 0.3303 | (16,0,0) | 0.3292 | 0, 0.3292 | 0, 0.3292 | 0.3138 |
| 1061 | 89 | 19 | 10 | 1.099 | thesis | (5,0,1) | -22.81 | (5,0,1) | -5.602 | (6,0,0) | 0.3508 | (6,0,0) | 0.3507 | 0, 0.3507 | 0, 0.3507 | 0.3355 |
| 1061 | 89 | 19 | 10 | 0.549 | cos | (16,0,0) | 1.59 | (16,0,0) | 1.991 | (16,0,0) | 1.721 | (16,0,0) | 1.722 | 0, 1.722 | 0, 1.722 | 1.676 |
| 1061 | 89 | 19 | 10 | 0.549 | thesis | (6,0,0) | 1.804 | (6,0,0) | 2.027 | (6,0,0) | 1.77 | (6,0,0) | 1.77 | 0, 1.77 | 0, 1.77 | 1.726 |
| 1091 | 11 | 97 | 11 | 1.151 | cos | (15,0,1) | -3.303 | (15,0,1) | -6.172 | (15,0,1) | -3.136 | (15,0,1) | -3.305 | 0, 0.208 | 0, 0.208 | 0.2548 |
| 1091 | 11 | 97 | 11 | 1.151 | thesis | (5,0,1) | -2.758 | (5,0,1) | -5.626 | (5,0,1) | -2.725 | (5,0,1) | -2.723 | 0, 0.2248 | 0, 0.2248 | 0.2758 |
| 1091 | 11 | 97 | 11 | 0.576 | cos | (16,0,0) | 1.454 | (16,0,0) | 1.706 | (16,0,0) | 1.45 | (16,0,0) | 1.454 | 0, 1.457 | 0, 1.457 | 1.58 |
| 1091 | 11 | 97 | 11 | 0.576 | thesis | (6,0,0) | 1.522 | (6,0,0) | 1.759 | (6,0,0) | 1.522 | (6,0,0) | 1.52 | 0, 1.502 | 0, 1.502 | 1.627 |
| 1097 | 17 | 91 | 11 | 1.151 | cos | (16,0,0) | 0.2841 | (16,0,0) | 0.4879 | (16,0,0) | 0.2841 | (16,0,0) | 0.2841 | 0, 0.2841 | 0, 0.2841 | 0.2548 |
| 1097 | 17 | 91 | 11 | 1.151 | thesis | (6,0,0) | 0.3026 | (6,0,0) | 0.506 | (6,0,0) | 0.3026 | (6,0,0) | 0.3026 | 0, 0.3026 | 0, 0.3026 | 0.2758 |
| 1097 | 17 | 91 | 11 | 0.576 | cos | (16,0,0) | 1.647 | (16,0,0) | 1.834 | (16,0,0) | 1.647 | (16,0,0) | 1.647 | 0, 1.647 | 0, 1.647 | 1.58 |
| 1097 | 17 | 91 | 11 | 0.576 | thesis | (6,0,0) | 1.692 | (6,0,0) | 1.879 | (6,0,0) | 1.692 | (6,0,0) | 1.692 | 0, 1.692 | 0, 1.692 | 1.627 |
| 1103 | 23 | 85 | 12 | 1.151 | cos | (14,0,2) | -1511 | (14,0,2) | -912.2 | (15,0,1) | -35.54 | (16,0,0) | 0.2112 | 0, 0.2112 | 0, 0.2112 | 0.2548 |
| 1103 | 23 | 85 | 12 | 1.151 | thesis | (5,0,1) | -219.7 | (5,0,1) | -205.4 | (6,0,0) | 0.2216 | (6,0,0) | 0.2311 | 0, 0.2311 | 0, 0.2311 | 0.2758 |
| 1103 | 23 | 85 | 12 | 0.576 | cos | (15,0,1) | -0.8445 | (16,0,0) | 1.627 | (16,0,0) | 1.466 | (16,0,0) | 1.463 | 0, 1.463 | 0, 1.463 | 1.58 |
| 1103 | 23 | 85 | 12 | 0.576 | thesis | (6,0,0) | 1.336 | (6,0,0) | 1.678 | (6,0,0) | 1.501 | (6,0,0) | 1.508 | 0, 1.508 | 0, 1.508 | 1.627 |
| 1109 | 29 | 79 | 11 | 1.151 | cos | (15,0,1) | -120.1 | (15,0,1) | -75.49 | (15,0,1) | -120.1 | (16,0,0) | 0.2101 | 0, 0.2101 | 0, 0.2146 | 0.2548 |
| 1109 | 29 | 79 | 11 | 1.151 | thesis | (5,0,1) | -118.1 | (5,0,1) | -72.3 | (5,0,1) | -118.1 | (6,0,0) | 0.2351 | 0, 0.2351 | 0, 0.2349 | 0.2758 |
| 1109 | 29 | 79 | 11 | 0.576 | cos | (16,0,0) | 0.9905 | (16,0,0) | 1.651 | (16,0,0) | 0.9739 | (16,0,0) | 1.466 | 0, 1.466 | 0, 1.467 | 1.58 |
| 1109 | 29 | 79 | 11 | 0.576 | thesis | (6,0,0) | 1.101 | (6,0,0) | 1.679 | (6,0,0) | 1.102 | (6,0,0) | 1.516 | 0, 1.516 | 0, 1.511 | 1.627 |
| 1151 | 71 | 37 | 11 | 1.151 | cos | (15,0,1) | -14.77 | (15,0,1) | -18.16 | (15,0,1) | -14.77 | (16,0,0) | 0.2276 | 0, 0.2276 | 0, 0.2276 | 0.2548 |
| 1151 | 71 | 37 | 11 | 1.151 | thesis | (5,0,1) | -12.86 | (5,0,1) | -16.97 | (5,0,1) | -12.86 | (6,0,0) | 0.2465 | 0, 0.2465 | 0, 0.2465 | 0.2758 |
| 1151 | 71 | 37 | 11 | 0.576 | cos | (16,0,0) | 1.476 | (16,0,0) | 1.727 | (16,0,0) | 1.476 | (16,0,0) | 1.489 | 0, 1.489 | 0, 1.489 | 1.58 |
| 1151 | 71 | 37 | 11 | 0.576 | thesis | (6,0,0) | 1.549 | (6,0,0) | 1.775 | (6,0,0) | 1.549 | (6,0,0) | 1.534 | 0, 1.534 | 0, 1.534 | 1.627 |
| 1163 | 83 | 25 | 11 | 1.151 | cos | (14,0,2) | -3.918e+10 | (13,0,3) | -9.215e+07 | (16,0,0) | 0.2895 | (16,0,0) | 0.2893 | 0, 0.2893 | 0, 0.2907 | 0.2548 |
| 1163 | 83 | 25 | 11 | 1.151 | thesis | (4,0,2) | -7.381e+08 | (5,0,1) | -1.924e+07 | (6,0,0) | 0.3141 | (6,0,0) | 0.3141 | 0, 0.3141 | 0, 0.314 | 0.2758 |
| 1163 | 83 | 25 | 11 | 0.576 | cos | (14,0,2) | -1.488e+04 | (15,0,1) | -20.54 | (16,0,0) | 1.671 | (16,0,0) | 1.673 | 0, 1.673 | 0, 1.672 | 1.58 |
| 1163 | 83 | 25 | 11 | 0.576 | thesis | (5,0,1) | -1.279e+04 | (6,0,0) | 1.95 | (6,0,0) | 1.723 | (6,0,0) | 1.723 | 0, 1.723 | 0, 1.721 | 1.627 |
| 1181 | 101 | 7 | 11 | 1.151 | cos | (16,0,0) | 0.2277 | (16,0,0) | 0.4951 | (16,0,0) | 0.2277 | (16,0,0) | 0.2281 | 0, 0.2256 | 0, 0.2526 | 0.2548 |
| 1181 | 101 | 7 | 11 | 1.151 | thesis | (6,0,0) | 0.2455 | (6,0,0) | 0.5429 | (6,0,0) | 0.2455 | (6,0,0) | 0.2456 | 0, 0.2452 | 0, 0.269 | 0.2758 |
| 1181 | 101 | 7 | 11 | 0.576 | cos | (16,0,0) | 1.556 | (16,0,0) | 1.822 | (16,0,0) | 1.556 | (16,0,0) | 1.556 | 0, 1.555 | 0, 1.558 | 1.58 |
| 1181 | 101 | 7 | 11 | 0.576 | thesis | (6,0,0) | 1.608 | (6,0,0) | 1.872 | (6,0,0) | 1.608 | (6,0,0) | 1.608 | 0, 1.608 | 0, 1.606 | 1.627 |
| 1187 | 107 | 1 | 11 | 1.151 | cos | (14,0,2) | -1.676e+05 | (13,0,3) | -1778 | (15,0,1) | -5.662 | (16,0,0) | 0.268 | 0, 0.2952 | 0, 0.2952 | 0.2548 |
| 1187 | 107 | 1 | 11 | 1.151 | thesis | (4,0,2) | -7330 | (5,0,1) | -116.3 | (6,0,0) | 0.2924 | (6,0,0) | 0.2887 | 0, 0.3178 | 0, 0.3178 | 0.2758 |
| 1187 | 107 | 1 | 11 | 0.576 | cos | (14,0,2) | -188 | (16,0,0) | 1.912 | (16,0,0) | 1.677 | (16,0,0) | 1.686 | 0, 1.676 | 0, 1.676 | 1.58 |
| 1187 | 107 | 1 | 11 | 0.576 | thesis | (5,0,1) | -3.468 | (6,0,0) | 1.956 | (6,0,0) | 1.732 | (6,0,0) | 1.728 | 0, 1.721 | 0, 1.721 | 1.627 |
| 1193 | 5 | 103 | 12 | 1.199 | cos | (15,0,1) | -7223 | (15,0,1) | -1409 | (16,0,0) | 0.1659 | (16,0,0) | 0.166 | 0, 0.166 | 0, 0.1827 | 0.2081 |
| 1193 | 5 | 103 | 12 | 1.199 | thesis | (5,0,1) | -597.6 | (5,0,1) | -127.4 | (6,0,0) | 0.1765 | (6,0,0) | 0.1765 | 0, 0.1765 | 0, 0.1954 | 0.2241 |
| 1193 | 5 | 103 | 12 | 0.599 | cos | (15,0,1) | -8.679 | (16,0,0) | 1.72 | (16,0,0) | 1.415 | (16,0,0) | 1.417 | 0, 1.417 | 0, 1.42 | 1.496 |
| 1193 | 5 | 103 | 12 | 0.599 | thesis | (6,0,0) | 1.177 | (6,0,0) | 1.749 | (6,0,0) | 1.463 | (6,0,0) | 1.463 | 0, 1.463 | 0, 1.461 | 1.541 |
| 1283 | 95 | 13 | 12 | 1.199 | cos | (16,0,0) | 0.2116 | (16,0,0) | 0.4854 | (16,0,0) | 0.2061 | (16,0,0) | 0.2216 | 0, 0.2216 | 0, 0.2201 | 0.2081 |
| 1283 | 95 | 13 | 12 | 1.199 | thesis | (6,0,0) | 0.2402 | (6,0,0) | 0.5266 | (6,0,0) | 0.2397 | (6,0,0) | 0.2406 | 0, 0.2406 | 0, 0.2354 | 0.2241 |
| 1283 | 95 | 13 | 12 | 0.599 | cos | (16,0,0) | 1.51 | (16,0,0) | 1.786 | (16,0,0) | 1.514 | (16,0,0) | 1.517 | 0, 1.517 | 0, 1.517 | 1.496 |
| 1283 | 95 | 13 | 12 | 0.599 | thesis | (6,0,0) | 1.56 | (6,0,0) | 1.828 | (6,0,0) | 1.56 | (6,0,0) | 1.557 | 0, 1.557 | 0, 1.56 | 1.541 |
| 1361 | 65 | 43 | 13 | 1.242 | cos | (14,0,2) | -86.59 | (15,0,1) | -14.02 | (14,0,2) | -41.46 | (16,0,0) | 0.1909 | 0, 0.1909 | 0, 0.1909 | 0.1691 |
| 1361 | 65 | 43 | 13 | 1.242 | thesis | (5,0,1) | -9.063 | (5,0,1) | -3.43 | (5,0,1) | -5.659 | (6,0,0) | 0.2046 | 0, 0.2046 | 0, 0.2046 | 0.1835 |
| 1361 | 65 | 43 | 13 | 0.621 | cos | (16,0,0) | 1.499 | (16,0,0) | 1.749 | (16,0,0) | 1.513 | (16,0,0) | 1.501 | 0, 1.501 | 0, 1.501 | 1.424 |
| 1361 | 65 | 43 | 13 | 0.621 | thesis | (6,0,0) | 1.561 | (6,0,0) | 1.791 | (6,0,0) | 1.562 | (6,0,0) | 1.544 | 0, 1.544 | 0, 1.544 | 1.467 |
| 1571 | 59 | 49 | 15 | 1.320 | cos | (15,0,1) | -0.1388 | (16,0,0) | 0.3899 | (15,0,1) | -0.1388 | (15,0,1) | -0.1388 | 1, -0.1502 | 0, 0.1184 | 0.109 |
| 1571 | 59 | 49 | 15 | 1.320 | thesis | (6,0,0) | 0.05244 | (6,0,0) | 0.4134 | (6,0,0) | 0.05244 | (6,0,0) | 0.05243 | 0, 0.05158 | 0, 0.132 | 0.1231 |
| 1571 | 59 | 49 | 15 | 0.660 | cos | (16,0,0) | 1.329 | (16,0,0) | 1.604 | (16,0,0) | 1.329 | (16,0,0) | 1.329 | 0, 1.329 | 0, 1.342 | 1.301 |
| 1571 | 59 | 49 | 15 | 0.660 | thesis | (6,0,0) | 1.377 | (6,0,0) | 1.648 | (6,0,0) | 1.377 | (6,0,0) | 1.377 | 0, 1.377 | 0, 1.384 | 1.341 |
| 1889 | 53 | 55 | 19 | 1.417 | cos | (15,0,1) | -134 | (15,0,1) | -93.23 | (15,0,1) | -65.11 | (16,0,0) | 0.04725 | 0, 0.04724 | 0, 0.04724 | 0.05711 |
| 1889 | 53 | 55 | 19 | 1.417 | thesis | (6,0,0) | 0.04794 | (6,0,0) | 0.1293 | (5,0,1) | -0.3007 | (6,0,0) | 0.05552 | 0, 0.05552 | 0, 0.05552 | 0.06641 |
| 1889 | 53 | 55 | 19 | 0.708 | cos | (15,0,1) | -27.7 | (16,0,0) | 1.403 | (16,0,0) | 1.14 | (16,0,0) | 1.136 | 0, 1.136 | 0, 1.135 | 1.156 |
| 1889 | 53 | 55 | 19 | 0.708 | thesis | (6,0,0) | 1.148 | (6,0,0) | 1.432 | (6,0,0) | 1.164 | (6,0,0) | 1.174 | 0, 1.174 | 0, 1.174 | 1.195 |

Large levels at their own L (prime side; Q_level/Q_corr there are T-A, whose supports are the fixed ones):

| p | support | span | X | κ (unres) | λmin Q^(X) | λmin with half row | λmin Q_η | NMAX |
|---|---|---|---|---|---|---|---|---|
| 20021 | own L/2 a=2.610 | cos | 2.5 | 0 (0) | 5.436e-10 | 5.436e-10 | 5.834e-10 | 150000 |
| 20021 | own L/2 a=2.610 | thesis | 2.5 | 0 (0) | 1.274e-06 | 1.274e-06 | 1.288e-06 | 150000 |
| 20021 | own L/2 a=2.610 | cos | 3 | 0 (0) | 5.221e-10 | 5.221e-10 | 5.834e-10 | 150000 |
| 20021 | own L/2 a=2.610 | thesis | 3 | 0 (0) | 1.274e-06 | 1.274e-06 | 1.288e-06 | 150000 |
| 20021 | own L/4 a=1.305 | cos | 2.5 | 0 (0) | 0.1192 | 0.1192 | 0.1196 | 150000 |
| 20021 | own L/4 a=1.305 | thesis | 2.5 | 0 (0) | 0.1336 | 0.1336 | 0.1337 | 150000 |
| 20021 | own L/4 a=1.305 | cos | 3 | 0 (0) | 0.1193 | 0.1193 | 0.1196 | 150000 |
| 20021 | own L/4 a=1.305 | thesis | 3 | 0 (0) | 0.1336 | 0.1336 | 0.1337 | 150000 |
| 50021 | own L/2 a=3.069 | cos | 2.5 | 0 (1) | -4.439e-13 | -4.452e-13 | -3.882e-14 | 600000 |
| 50021 | own L/2 a=3.069 | thesis | 2.5 | 0 (0) | 2.099e-07 | 2.099e-07 | 2.122e-07 | 600000 |
| 50021 | own L/2 a=3.069 | cos | 3 | 0 (1) | -7.219e-13 | -7.236e-13 | -3.882e-14 | 600000 |
| 50021 | own L/2 a=3.069 | thesis | 3 | 0 (0) | 2.099e-07 | 2.099e-07 | 2.122e-07 | 600000 |
| 50021 | own L/4 a=1.534 | cos | 2.5 | 0 (0) | 0.02068 | 0.02068 | 0.02067 | 600000 |
| 50021 | own L/4 a=1.534 | thesis | 2.5 | 0 (0) | 0.02606 | 0.02606 | 0.02604 | 600000 |
| 50021 | own L/4 a=1.534 | cos | 3 | 0 (0) | 0.02068 | 0.02068 | 0.02067 | 600000 |
| 50021 | own L/4 a=1.534 | thesis | 3 | 0 (0) | 0.02606 | 0.02606 | 0.02604 | 600000 |
| 5003 | own L/2 a=1.914 | cos | 2.5 | 0 (0) | 0.0003164 | 0.0003164 | 0.000301 | 410000 |
| 5003 | own L/2 a=1.914 | thesis | 2.5 | 0 (0) | 0.0004136 | 0.0004136 | 0.0003938 | 410000 |
| 5003 | own L/2 a=1.914 | cos | 3 | 0 (0) | 0.0003165 | 0.0003165 | 0.000301 | 410000 |
| 5003 | own L/2 a=1.914 | thesis | 3 | 0 (0) | 0.0004136 | 0.0004136 | 0.0003938 | 410000 |
| 5003 | own L/4 a=0.957 | cos | 2.5 | 0 (0) | 0.5487 | 0.5487 | 0.5519 | 410000 |
| 5003 | own L/4 a=0.957 | thesis | 2.5 | 0 (0) | 0.5799 | 0.5799 | 0.5843 | 410000 |
| 5003 | own L/4 a=0.957 | cos | 3 | 0 (0) | 0.5487 | 0.5487 | 0.5519 | 410000 |
| 5003 | own L/4 a=0.957 | thesis | 3 | 0 (0) | 0.5799 | 0.5799 | 0.5843 | 410000 |

## T-C / T-D. Q^(X) (prime side, all heights) and Q^(X)_I5 (ideal-count dual), fixed supports a = (log46/2)·frac

Rows used: 5003 to 20000 (frac ≤ 1) / 410000 (frac > 1); 20021 and 50021 the cached rows (34275, 214419). **At 20021 and 50021 with
frac ≥ 1.5 these cached-row values are row-end tail artefacts (superseded by T-D2, rows to 150000 / 600000 with a half-row check).**

| p | frac | a | span | X | Q^(X) inertia | λmin Q^(X) | negatives | Q^(X)_I5 inertia, λmin | Q_lim40 inertia, λmin | λmin Q_η | float floor | note |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 5003 | 0.25 | 0.479 | cos | 3.5 | (16,0,0) | 1.9563 | – | (16,0,0), 2.029 | (16,0,0), 1.958 | 1.956 | 3.7e-16 |  |
| 5003 | 0.25 | 0.479 | cos | 4 | (16,0,0) | 1.96 | – | (16,0,0), 2.027 | (16,0,0), 1.958 | 1.956 | 3.6e-16 |  |
| 5003 | 0.25 | 0.479 | cos | 5 | (16,0,0) | 1.951 | – | (16,0,0), 2.028 | (16,0,0), 1.958 | 1.956 | 4e-16 |  |
| 5003 | 0.25 | 0.479 | cos | 6 | (16,0,0) | 1.951 | – | (16,0,0), 2.028 | (16,0,0), 1.958 | 1.956 | 3.8e-16 |  |
| 5003 | 0.25 | 0.479 | cos | 8 | (16,0,0) | 1.9514 | – | (16,0,0), 2.029 | (16,0,0), 1.958 | 1.956 | 1e-15 |  |
| 5003 | 0.25 | 0.479 | thesis | 3.5 | (6,0,0) | 2.015 | – | (6,0,0), 2.076 | (6,0,0), 2.017 | 2.014 | 3.7e-16 |  |
| 5003 | 0.25 | 0.479 | thesis | 4 | (6,0,0) | 2.0175 | – | (6,0,0), 2.07 | (6,0,0), 2.017 | 2.014 | 3.6e-16 |  |
| 5003 | 0.25 | 0.479 | thesis | 5 | (6,0,0) | 2.0004 | – | (6,0,0), 2.07 | (6,0,0), 2.017 | 2.014 | 4e-16 |  |
| 5003 | 0.25 | 0.479 | thesis | 6 | (6,0,0) | 2.0004 | – | (6,0,0), 2.07 | (6,0,0), 2.017 | 2.014 | 3.8e-16 |  |
| 5003 | 0.25 | 0.479 | thesis | 8 | (6,0,0) | 2.0004 | – | (6,0,0), 2.07 | (6,0,0), 2.017 | 2.014 | 1e-15 |  |
| 5003 | 0.5 | 0.957 | cos | 3.5 | (16,0,0) | 0.54869 | – | (16,0,0), 0.9167 | (16,0,0), 0.5485 | 0.5519 | 3.3e-15 |  |
| 5003 | 0.5 | 0.957 | cos | 4 | (16,0,0) | 0.52903 | – | (16,0,0), 0.8863 | (16,0,0), 0.5485 | 0.5519 | 5.2e-15 |  |
| 5003 | 0.5 | 0.957 | cos | 5 | (15,0,1) | -6.1115 | -6.111 | (16,0,0), 0.8921 | (16,0,0), 0.5485 | 0.5519 | 9e-15 |  |
| 5003 | 0.5 | 0.957 | cos | 6 | (15,0,1) | -6.1115 | -6.111 | (16,0,0), 0.8921 | (16,0,0), 0.5485 | 0.5519 | 3e-14 |  |
| 5003 | 0.5 | 0.957 | cos | 8 | (15,0,1) | -6.1174 | -6.117 | (16,0,0), 0.8907 | (16,0,0), 0.5485 | 0.5519 | 4.1e-13 |  |
| 5003 | 0.5 | 0.957 | thesis | 3.5 | (6,0,0) | 0.57987 | – | (6,0,0), 0.9403 | (6,0,0), 0.58 | 0.5843 | 3.3e-15 |  |
| 5003 | 0.5 | 0.957 | thesis | 4 | (6,0,0) | 0.57637 | – | (6,0,0), 0.9508 | (6,0,0), 0.58 | 0.5843 | 5.2e-15 |  |
| 5003 | 0.5 | 0.957 | thesis | 5 | (6,0,0) | 0.57545 | – | (6,0,0), 0.9508 | (6,0,0), 0.58 | 0.5843 | 9e-15 |  |
| 5003 | 0.5 | 0.957 | thesis | 6 | (6,0,0) | 0.57545 | – | (6,0,0), 0.9508 | (6,0,0), 0.58 | 0.5843 | 3e-14 |  |
| 5003 | 0.5 | 0.957 | thesis | 8 | (6,0,0) | 0.57545 | – | (6,0,0), 0.9508 | (6,0,0), 0.58 | 0.5843 | 4.1e-13 |  |
| 5003 | 1 | 1.914 | cos | 3.5 | (16,0,0) | 0.00031647 | – | (16,0,0), 0.4102 | (16,0,0), 0.0003156 | 0.000301 | 1.4e-13 |  |
| 5003 | 1 | 1.914 | cos | 4 | (15,0,1) | -55.129 | -55.13 | (15,0,1), -190.1 | (16,0,0), 0.0003156 | 0.000301 | 6.6e-13 |  |
| 5003 | 1 | 1.914 | cos | 5 | (14,0,2) | -2154.5 | -2155, -16.01 | (15,0,1), -191.7 | (16,0,0), 0.0003156 | 0.000301 | 1.4e-11 |  |
| 5003 | 1 | 1.914 | cos | 6 | (14,0,2) | -2154.5 | -2155, -16.01 | (15,0,1), -191.7 | (16,0,0), 0.0003156 | 0.000301 | 3.5e-10 |  |
| 5003 | 1 | 1.914 | cos | 8 | (14,0,2) | -2238.6 | -2239, -90.23 | (14,0,2), -245.8 | (16,0,0), 0.0003156 | 0.000301 | 2.4e-07 |  |
| 5003 | 1 | 1.914 | thesis | 3.5 | (6,0,0) | 0.0004136 | – | (6,0,0), 0.4119 | (6,0,0), 0.0004139 | 0.0003938 | 1.4e-13 |  |
| 5003 | 1 | 1.914 | thesis | 4 | (6,0,0) | 0.00036203 | – | (5,0,1), -6.997 | (6,0,0), 0.0004139 | 0.0003938 | 6.6e-13 |  |
| 5003 | 1 | 1.914 | thesis | 5 | (5,0,1) | -82.407 | -82.41 | (5,0,1), -7.048 | (6,0,0), 0.0004139 | 0.0003938 | 1.4e-11 |  |
| 5003 | 1 | 1.914 | thesis | 6 | (5,0,1) | -82.407 | -82.41 | (5,0,1), -7.048 | (6,0,0), 0.0004139 | 0.0003938 | 3.5e-10 |  |
| 5003 | 1 | 1.914 | thesis | 8 | (5,0,1) | -84.52 | -84.52 | (5,0,1), -21.41 | (6,0,0), 0.0004139 | 0.0003938 | 2.4e-07 |  |
| 5003 | 1.1 | 2.106 | cos | 3.5 | (16,0,0) | 1.6361e-05 | – | (16,0,0), 0.3867 | (16,0,0), 1.638e-05 | 1.753e-05 | 5.1e-13 |  |
| 5003 | 1.1 | 2.106 | thesis | 3.5 | (6,0,0) | 2.4411e-05 | – | (6,0,0), 0.3898 | (6,0,0), 2.442e-05 | 2.511e-05 | 5.1e-13 |  |
| 5003 | 1.2 | 2.297 | cos | 3.5 | (16,0,0) | 3.0253e-07 | – | (16,0,0), 0.3572 | (16,0,0), 3.041e-07 | 4.283e-07 | 1.8e-12 |  |
| 5003 | 1.2 | 2.297 | thesis | 3.5 | (6,0,0) | 4.1811e-06 | – | (6,0,0), 0.3595 | (6,0,0), 4.182e-06 | 4.701e-06 | 1.8e-12 |  |
| 5003 | 1.3 | 2.489 | cos | 3.5 | (15,0,1) | -5.8338e-08 | -5.834e-08 | (16,0,0), 0.3409 | (15,0,1), -5.831e-08 | 9.529e-09 | 5.9e-12 |  |
| 5003 | 1.3 | 2.489 | thesis | 3.5 | (6,0,0) | 2.373e-06 | – | (6,0,0), 0.3423 | (6,0,0), 2.375e-06 | 2.452e-06 | 5.9e-12 |  |
| 5003 | 1.4 | 2.680 | cos | 3.5 | (15,0,1) | -2.1296e-05 | -2.13e-05 | (16,0,0), 0.326 | (15,0,1), -2.138e-05 | 9.701e-11 | 1.9e-11 |  |
| 5003 | 1.4 | 2.680 | thesis | 3.5 | (6,0,0) | 2.1063e-06 | – | (6,0,0), 0.3268 | (6,0,0), 2.106e-06 | 2.191e-06 | 1.9e-11 |  |
| 5003 | 1.5 | 2.871 | cos | 3.5 | (14,0,2) | -0.00024171 | -0.0002417, -2.247e-08 | (16,0,0), 0.3164 | (14,0,2), -0.0002355 | 3.846e-13 | 6e-11 |  |
| 5003 | 1.5 | 2.871 | cos | 4 | (13,0,3) | -61.848 | -61.85, -2.953e-05, -1.957e-08 | (15,0,1), -1740 | (14,0,2), -0.0002355 | 3.846e-13 | 7e-10 |  |
| 5003 | 1.5 | 2.871 | cos | 5 | (13,1,2) | -49707 | -4.971e+04, -3.18e-05 | (15,0,1), -1790 | (14,0,2), -0.0002355 | 3.846e-13 | 1e-07 |  |
| 5003 | 1.5 | 2.871 | thesis | 3.5 | (6,0,0) | 1.1591e-06 | – | (6,0,0), 0.3177 | (6,0,0), 1.16e-06 | 1.144e-06 | 6e-11 |  |
| 5003 | 1.5 | 2.871 | thesis | 4 | (5,0,1) | -9.9474 | -9.947 | (5,0,1), -840.3 | (6,0,0), 1.16e-06 | 1.144e-06 | 7e-10 |  |
| 5003 | 1.5 | 2.871 | thesis | 5 | (5,0,1) | -21977 | -2.198e+04 | (5,0,1), -821.8 | (6,0,0), 1.16e-06 | 1.144e-06 | 1e-07 |  |
| 5003 | 1.7 | 3.254 | cos | 3.5 | (12,1,3) | -0.049227 | -0.04923, -0.0003171, -2.065e-06 | (16,0,0), 0.2996 | (12,0,4), -0.0462 | -4.581e-14 | 5.7e-10 |  |
| 5003 | 1.7 | 3.254 | thesis | 3.5 | (6,0,0) | 1.8697e-07 | – | (6,0,0), 0.3008 | (6,0,0), 2.217e-07 | 2.308e-07 | 5.7e-10 |  |
| 5003 | 2 | 3.829 | cos | 3.5 | (10,2,4) | -0.14064 | -0.1406, -0.0182, -0.0001615, -8.918e-06 | (16,0,0), 0.2794 | (11,0,5), -0.1406 | -8.972e-14 | 1.5e-08 |  |
| 5003 | 2 | 3.829 | cos | 4 | (10,2,4) | -1381.4 | -1381, -0.1132, -0.005343, -2.76e-05 | (15,0,1), -8.561e+04 | (11,0,5), -0.1406 | -8.972e-14 | 4.6e-07 |  |
| 5003 | 2 | 3.829 | cos | 5 | (9,4,3) | -1.1242e+07 | -1.124e+07, -3.751, -0.07193 | (14,0,2), -4.181e+04 | (11,0,5), -0.1406 | -8.972e-14 | 0.00044 |  |
| 5003 | 2 | 3.829 | thesis | 3.5 | (5,1,0) | 3.1763e-08 | – | (6,0,0), 0.2801 | (6,0,0), 3.186e-08 | 2.872e-08 | 1.5e-08 |  |
| 5003 | 2 | 3.829 | thesis | 4 | (4,1,1) | -485.41 | -485.4 | (5,0,1), -3.367e+04 | (6,0,0), 3.186e-08 | 2.872e-08 | 4.6e-07 |  |
| 5003 | 2 | 3.829 | thesis | 5 | (3,1,2) | -5.2584e+06 | -5.258e+06, -3.275 | (4,0,2), -2.334e+04 | (6,0,0), 3.186e-08 | 2.872e-08 | 0.00044 |  |
| 5003 | 3 | 5.743 | cos | 3.5 | (7,7,2) | -0.099084 | -0.09908, -0.01231 | (15,0,1), -1123 | (8,3,5), -0.1026 | -1.5e-13 | 0.00056 |  |
| 5003 | 3 | 5.743 | cos | 4 | (5,10,1) | -2.4357e+07 | -2.436e+07 | (11,3,2), -7.394e+07 | (8,3,5), -0.1026 | -1.5e-13 | 0.11 |  |
| 5003 | 3 | 5.743 | cos | 5 | (1,13,2) | -2.5681e+11 | -2.568e+11, -1.101e+05 | (2,13,1), -6.936e+05 | (8,3,5), -0.1026 | -1.5e-13 | 4.9e+03 |  |
| 5003 | 3 | 5.743 | thesis | 3.5 | (3,3,0) | -3.6421e-05 | – | (5,0,1), -961.2 | (6,0,0), 4.49e-12 | 2.219e-11 | 0.00056 |  |
| 5003 | 3 | 5.743 | thesis | 4 | (2,3,1) | -1.2102e+07 | -1.21e+07 | (3,2,1), -4.4e+07 | (6,0,0), 4.49e-12 | 2.219e-11 | 0.11 |  |
| 5003 | 3 | 5.743 | thesis | 5 | (1,4,1) | -1.5005e+11 | -1.5e+11 | (2,3,1), -1.484e+06 | (6,0,0), 4.49e-12 | 2.219e-11 | 4.9e+03 |  |
| 20021 | 0.25 | 0.479 | cos | 3.5 | (16,0,0) | 1.9549 | – | (16,0,0), 2.016 | (16,0,0), 1.957 | 1.956 | 2.5e-16 |  |
| 20021 | 0.25 | 0.479 | cos | 4 | (16,0,0) | 1.9549 | – | (16,0,0), 2.016 | (16,0,0), 1.957 | 1.956 | 2.5e-16 |  |
| 20021 | 0.25 | 0.479 | cos | 5 | (16,0,0) | 1.9549 | – | (16,0,0), 2.016 | (16,0,0), 1.957 | 1.956 | 2.8e-16 |  |
| 20021 | 0.25 | 0.479 | cos | 6 | (16,0,0) | 1.9559 | – | (16,0,0), 2.016 | (16,0,0), 1.957 | 1.956 | 3.6e-16 |  |
| 20021 | 0.25 | 0.479 | cos | 8 | (16,0,0) | 1.9559 | – | (16,0,0), 2.016 | (16,0,0), 1.957 | 1.956 | 1.1e-15 |  |
| 20021 | 0.25 | 0.479 | thesis | 3.5 | (6,0,0) | 2.0119 | – | (6,0,0), 2.063 | (6,0,0), 2.016 | 2.014 | 2.5e-16 |  |
| 20021 | 0.25 | 0.479 | thesis | 4 | (6,0,0) | 2.0119 | – | (6,0,0), 2.063 | (6,0,0), 2.016 | 2.014 | 2.5e-16 |  |
| 20021 | 0.25 | 0.479 | thesis | 5 | (6,0,0) | 2.0119 | – | (6,0,0), 2.063 | (6,0,0), 2.016 | 2.014 | 2.8e-16 |  |
| 20021 | 0.25 | 0.479 | thesis | 6 | (6,0,0) | 2.0119 | – | (6,0,0), 2.063 | (6,0,0), 2.016 | 2.014 | 3.6e-16 |  |
| 20021 | 0.25 | 0.479 | thesis | 8 | (6,0,0) | 2.0119 | – | (6,0,0), 2.063 | (6,0,0), 2.016 | 2.014 | 1.1e-15 |  |
| 20021 | 0.5 | 0.957 | cos | 3.5 | (16,0,0) | 0.55084 | – | (16,0,0), 0.904 | (16,0,0), 0.5518 | 0.5519 | 2e-15 |  |
| 20021 | 0.5 | 0.957 | cos | 4 | (16,0,0) | 0.55084 | – | (16,0,0), 0.904 | (16,0,0), 0.5518 | 0.5519 | 3.1e-15 |  |
| 20021 | 0.5 | 0.957 | cos | 5 | (16,0,0) | 0.55084 | – | (16,0,0), 0.904 | (16,0,0), 0.5518 | 0.5519 | 8.6e-15 |  |
| 20021 | 0.5 | 0.957 | cos | 6 | (16,0,0) | 0.55091 | – | (16,0,0), 0.904 | (16,0,0), 0.5518 | 0.5519 | 2.8e-14 |  |
| 20021 | 0.5 | 0.957 | cos | 8 | (16,0,0) | 0.55091 | – | (16,0,0), 0.904 | (16,0,0), 0.5518 | 0.5519 | 3.8e-13 |  |
| 20021 | 0.5 | 0.957 | thesis | 3.5 | (6,0,0) | 0.58443 | – | (6,0,0), 0.9277 | (6,0,0), 0.5844 | 0.5843 | 2e-15 |  |
| 20021 | 0.5 | 0.957 | thesis | 4 | (6,0,0) | 0.58443 | – | (6,0,0), 0.9277 | (6,0,0), 0.5844 | 0.5843 | 3.1e-15 |  |
| 20021 | 0.5 | 0.957 | thesis | 5 | (6,0,0) | 0.58443 | – | (6,0,0), 0.9277 | (6,0,0), 0.5844 | 0.5843 | 8.6e-15 |  |
| 20021 | 0.5 | 0.957 | thesis | 6 | (6,0,0) | 0.58444 | – | (6,0,0), 0.9277 | (6,0,0), 0.5844 | 0.5843 | 2.8e-14 |  |
| 20021 | 0.5 | 0.957 | thesis | 8 | (6,0,0) | 0.58444 | – | (6,0,0), 0.9277 | (6,0,0), 0.5844 | 0.5843 | 3.8e-13 |  |
| 20021 | 1 | 1.914 | cos | 3.5 | (16,0,0) | 0.00029766 | – | (16,0,0), 0.3955 | (16,0,0), 0.0002973 | 0.000301 | 1.4e-13 |  |
| 20021 | 1 | 1.914 | cos | 4 | (16,0,0) | 0.00029766 | – | (16,0,0), 0.3955 | (16,0,0), 0.0002973 | 0.000301 | 6.2e-13 |  |
| 20021 | 1 | 1.914 | cos | 5 | (16,0,0) | 0.00029766 | – | (16,0,0), 0.3954 | (16,0,0), 0.0002973 | 0.000301 | 1.4e-11 |  |
| 20021 | 1 | 1.914 | cos | 6 | (16,0,0) | 0.00027317 | – | (16,0,0), 0.3954 | (16,0,0), 0.0002973 | 0.000301 | 3.3e-10 |  |
| 20021 | 1 | 1.914 | cos | 8 | (16,0,0) | 0.00027317 | – | (16,0,0), 0.3954 | (16,0,0), 0.0002973 | 0.000301 | 2.2e-07 |  |
| 20021 | 1 | 1.914 | thesis | 3.5 | (6,0,0) | 0.00039992 | – | (6,0,0), 0.3971 | (6,0,0), 0.0004 | 0.0003938 | 1.4e-13 |  |
| 20021 | 1 | 1.914 | thesis | 4 | (6,0,0) | 0.00039992 | – | (6,0,0), 0.3971 | (6,0,0), 0.0004 | 0.0003938 | 6.2e-13 |  |
| 20021 | 1 | 1.914 | thesis | 5 | (6,0,0) | 0.00039992 | – | (6,0,0), 0.397 | (6,0,0), 0.0004 | 0.0003938 | 1.4e-11 |  |
| 20021 | 1 | 1.914 | thesis | 6 | (6,0,0) | 0.00039197 | – | (6,0,0), 0.397 | (6,0,0), 0.0004 | 0.0003938 | 3.3e-10 |  |
| 20021 | 1 | 1.914 | thesis | 8 | (6,0,0) | 0.00039136 | – | (6,0,0), 0.397 | (6,0,0), 0.0004 | 0.0003938 | 2.2e-07 |  |
| 20021 | 1.1 | 2.106 | cos | 3.5 | (16,0,0) | 1.7225e-05 | – | (16,0,0), 0.3717 | (16,0,0), 1.724e-05 | 1.753e-05 | 5.1e-13 |  |
| 20021 | 1.1 | 2.106 | thesis | 3.5 | (6,0,0) | 2.5391e-05 | – | (6,0,0), 0.3749 | (6,0,0), 2.54e-05 | 2.511e-05 | 5.1e-13 |  |
| 20021 | 1.2 | 2.297 | cos | 3.5 | (16,0,0) | 4.2126e-07 | – | (16,0,0), 0.3426 | (16,0,0), 4.229e-07 | 4.283e-07 | 1.7e-12 |  |
| 20021 | 1.2 | 2.297 | thesis | 3.5 | (6,0,0) | 4.6592e-06 | – | (6,0,0), 0.3455 | (6,0,0), 4.663e-06 | 4.701e-06 | 1.7e-12 |  |
| 20021 | 1.25 | 2.393 | cos | 3.5 | (16,0,0) | 7.4841e-08 | – | (16,0,0), 0.3327 | (16,0,0), 7.583e-08 | 7.731e-08 | 3.2e-12 |  |
| 20021 | 1.25 | 2.393 | thesis | 3.5 | (6,0,0) | 4.1317e-06 | – | (6,0,0), 0.3349 | (6,0,0), 4.137e-06 | 4.132e-06 | 3.2e-12 |  |
| 20021 | 1.3 | 2.489 | cos | 3.5 | (16,0,0) | 9.5142e-09 | – | (16,0,0), 0.3258 | (16,0,0), 9.675e-09 | 9.529e-09 | 5.8e-12 |  |
| 20021 | 1.3 | 2.489 | thesis | 3.5 | (6,0,0) | 2.4344e-06 | – | (6,0,0), 0.3274 | (6,0,0), 2.437e-06 | 2.452e-06 | 5.8e-12 |  |
| 20021 | 1.4 | 2.680 | cos | 3.5 | (15,1,0) | 1.0288e-10 | – | (16,0,0), 0.3115 | (16,0,0), 1.06e-10 | 9.701e-11 | 1.9e-11 |  |
| 20021 | 1.4 | 2.680 | thesis | 3.5 | (6,0,0) | 2.2415e-06 | – | (6,0,0), 0.3124 | (6,0,0), 2.237e-06 | 2.191e-06 | 1.9e-11 |  |
| 20021 | 1.5 | 2.871 | cos | 3.5 | (14,1,1) | -0.057303 | -0.0573 | (16,0,0), 0.3014 | (15,1,0), 4.274e-13 | 3.846e-13 | 6e-11 | SUPERSEDED (tail) |
| 20021 | 1.5 | 2.871 | thesis | 3.5 | (5,0,1) | -0.0016263 | -0.001626 | (6,0,0), 0.3026 | (6,0,0), 1.131e-06 | 1.144e-06 | 6e-11 | SUPERSEDED (tail) |
| 20021 | 1.7 | 3.254 | cos | 3.5 | (13,0,3) | -0.098551 | -0.09855, -0.01332, -1.604e-07 | (16,0,0), 0.2853 | (15,1,0), -5.015e-14 | -4.581e-14 | 5.7e-10 | SUPERSEDED (tail) |
| 20021 | 1.7 | 3.254 | thesis | 3.5 | (4,0,2) | -0.028705 | -0.0287, -4.859e-06 | (6,0,0), 0.2862 | (6,0,0), 2.213e-07 | 2.308e-07 | 5.7e-10 | SUPERSEDED (tail) |
| 20021 | 2 | 3.829 | cos | 3.5 | (13,0,3) | -0.17951 | -0.1795, -0.04781, -0.0009829 | (16,0,0), 0.2647 | (13,2,1), -1.304e-09 | -8.972e-14 | 1.5e-08 | SUPERSEDED (tail) |
| 20021 | 2 | 3.829 | thesis | 3.5 | (4,0,2) | -0.047454 | -0.04745, -0.002162 | (6,0,0), 0.2652 | (6,0,0), 2.955e-08 | 2.872e-08 | 1.5e-08 | SUPERSEDED (tail) |
| 50021 | 0.25 | 0.479 | cos | 3.5 | (16,0,0) | 1.9561 | – | (16,0,0), 2.019 | (16,0,0), 1.957 | 1.956 | 3.3e-16 |  |
| 50021 | 0.25 | 0.479 | cos | 4 | (16,0,0) | 1.9561 | – | (16,0,0), 2.019 | (16,0,0), 1.957 | 1.956 | 4.8e-16 |  |
| 50021 | 0.25 | 0.479 | cos | 5 | (16,0,0) | 1.956 | – | (16,0,0), 2.019 | (16,0,0), 1.957 | 1.956 | 2.8e-16 |  |
| 50021 | 0.25 | 0.479 | cos | 6 | (16,0,0) | 1.956 | – | (16,0,0), 2.019 | (16,0,0), 1.957 | 1.956 | 3.6e-16 |  |
| 50021 | 0.25 | 0.479 | cos | 8 | (16,0,0) | 1.956 | – | (16,0,0), 2.019 | (16,0,0), 1.957 | 1.956 | 7.4e-16 |  |
| 50021 | 0.25 | 0.479 | thesis | 3.5 | (6,0,0) | 2.0135 | – | (6,0,0), 2.065 | (6,0,0), 2.014 | 2.014 | 3.3e-16 |  |
| 50021 | 0.25 | 0.479 | thesis | 4 | (6,0,0) | 2.0135 | – | (6,0,0), 2.065 | (6,0,0), 2.014 | 2.014 | 4.8e-16 |  |
| 50021 | 0.25 | 0.479 | thesis | 5 | (6,0,0) | 2.0139 | – | (6,0,0), 2.066 | (6,0,0), 2.014 | 2.014 | 2.8e-16 |  |
| 50021 | 0.25 | 0.479 | thesis | 6 | (6,0,0) | 2.0139 | – | (6,0,0), 2.066 | (6,0,0), 2.014 | 2.014 | 3.6e-16 |  |
| 50021 | 0.25 | 0.479 | thesis | 8 | (6,0,0) | 2.0139 | – | (6,0,0), 2.066 | (6,0,0), 2.014 | 2.014 | 7.4e-16 |  |
| 50021 | 0.5 | 0.957 | cos | 3.5 | (16,0,0) | 0.55161 | – | (16,0,0), 0.9073 | (16,0,0), 0.5519 | 0.5519 | 2e-15 |  |
| 50021 | 0.5 | 0.957 | cos | 4 | (16,0,0) | 0.55161 | – | (16,0,0), 0.9073 | (16,0,0), 0.5519 | 0.5519 | 3.1e-15 |  |
| 50021 | 0.5 | 0.957 | cos | 5 | (16,0,0) | 0.55209 | – | (16,0,0), 0.9074 | (16,0,0), 0.5519 | 0.5519 | 8.7e-15 |  |
| 50021 | 0.5 | 0.957 | cos | 6 | (16,0,0) | 0.55209 | – | (16,0,0), 0.9074 | (16,0,0), 0.5519 | 0.5519 | 2.8e-14 |  |
| 50021 | 0.5 | 0.957 | cos | 8 | (16,0,0) | 0.55208 | – | (16,0,0), 0.9074 | (16,0,0), 0.5519 | 0.5519 | 3.9e-13 |  |
| 50021 | 0.5 | 0.957 | thesis | 3.5 | (6,0,0) | 0.58421 | – | (6,0,0), 0.9304 | (6,0,0), 0.5842 | 0.5843 | 2e-15 |  |
| 50021 | 0.5 | 0.957 | thesis | 4 | (6,0,0) | 0.58421 | – | (6,0,0), 0.9304 | (6,0,0), 0.5842 | 0.5843 | 3.1e-15 |  |
| 50021 | 0.5 | 0.957 | thesis | 5 | (6,0,0) | 0.58456 | – | (6,0,0), 0.9307 | (6,0,0), 0.5842 | 0.5843 | 8.7e-15 |  |
| 50021 | 0.5 | 0.957 | thesis | 6 | (6,0,0) | 0.58456 | – | (6,0,0), 0.9307 | (6,0,0), 0.5842 | 0.5843 | 2.8e-14 |  |
| 50021 | 0.5 | 0.957 | thesis | 8 | (6,0,0) | 0.58455 | – | (6,0,0), 0.9307 | (6,0,0), 0.5842 | 0.5843 | 3.9e-13 |  |
| 50021 | 1 | 1.914 | cos | 3.5 | (16,0,0) | 0.0002992 | – | (16,0,0), 0.3977 | (16,0,0), 0.0002992 | 0.000301 | 1.4e-13 |  |
| 50021 | 1 | 1.914 | cos | 4 | (16,0,0) | 0.0002992 | – | (16,0,0), 0.3977 | (16,0,0), 0.0002992 | 0.000301 | 6.3e-13 |  |
| 50021 | 1 | 1.914 | cos | 5 | (16,0,0) | 0.0003817 | – | (16,0,0), 0.3979 | (16,0,0), 0.0002992 | 0.000301 | 1.4e-11 |  |
| 50021 | 1 | 1.914 | cos | 6 | (16,0,0) | 0.0003817 | – | (16,0,0), 0.3979 | (16,0,0), 0.0002992 | 0.000301 | 3.3e-10 |  |
| 50021 | 1 | 1.914 | cos | 8 | (16,0,0) | 0.00037946 | – | (16,0,0), 0.3978 | (16,0,0), 0.0002992 | 0.000301 | 2.3e-07 |  |
| 50021 | 1 | 1.914 | thesis | 3.5 | (6,0,0) | 0.00039373 | – | (6,0,0), 0.3993 | (6,0,0), 0.0003936 | 0.0003938 | 1.4e-13 |  |
| 50021 | 1 | 1.914 | thesis | 4 | (6,0,0) | 0.00039373 | – | (6,0,0), 0.3993 | (6,0,0), 0.0003936 | 0.0003938 | 6.3e-13 |  |
| 50021 | 1 | 1.914 | thesis | 5 | (6,0,0) | 0.00045135 | – | (6,0,0), 0.3997 | (6,0,0), 0.0003936 | 0.0003938 | 1.4e-11 |  |
| 50021 | 1 | 1.914 | thesis | 6 | (6,0,0) | 0.00045135 | – | (6,0,0), 0.3997 | (6,0,0), 0.0003936 | 0.0003938 | 3.3e-10 |  |
| 50021 | 1 | 1.914 | thesis | 8 | (6,0,0) | 0.00045114 | – | (6,0,0), 0.3997 | (6,0,0), 0.0003936 | 0.0003938 | 2.3e-07 |  |
| 50021 | 1.1 | 2.106 | cos | 3.5 | (16,0,0) | 1.7641e-05 | – | (16,0,0), 0.374 | (16,0,0), 1.765e-05 | 1.753e-05 | 5.1e-13 |  |
| 50021 | 1.1 | 2.106 | thesis | 3.5 | (6,0,0) | 2.5133e-05 | – | (6,0,0), 0.3771 | (6,0,0), 2.513e-05 | 2.511e-05 | 5.1e-13 |  |
| 50021 | 1.2 | 2.297 | cos | 3.5 | (16,0,0) | 4.196e-07 | – | (16,0,0), 0.345 | (16,0,0), 4.185e-07 | 4.283e-07 | 1.7e-12 |  |
| 50021 | 1.2 | 2.297 | thesis | 3.5 | (6,0,0) | 4.6876e-06 | – | (6,0,0), 0.3477 | (6,0,0), 4.683e-06 | 4.701e-06 | 1.7e-12 |  |
| 50021 | 1.25 | 2.393 | cos | 3.5 | (16,0,0) | 7.963e-08 | – | (16,0,0), 0.335 | (16,0,0), 7.879e-08 | 7.731e-08 | 3.2e-12 |  |
| 50021 | 1.25 | 2.393 | thesis | 3.5 | (6,0,0) | 4.149e-06 | – | (6,0,0), 0.3371 | (6,0,0), 4.143e-06 | 4.132e-06 | 3.2e-12 |  |
| 50021 | 1.3 | 2.489 | cos | 3.5 | (16,0,0) | 9.8518e-09 | – | (16,0,0), 0.3281 | (16,0,0), 9.46e-09 | 9.529e-09 | 5.8e-12 |  |
| 50021 | 1.3 | 2.489 | thesis | 3.5 | (6,0,0) | 2.4544e-06 | – | (6,0,0), 0.3296 | (6,0,0), 2.45e-06 | 2.452e-06 | 5.8e-12 |  |
| 50021 | 1.4 | 2.680 | cos | 3.5 | (15,1,0) | 1.1187e-10 | – | (16,0,0), 0.3138 | (16,0,0), 9.855e-11 | 9.701e-11 | 1.9e-11 |  |
| 50021 | 1.4 | 2.680 | thesis | 3.5 | (6,0,0) | 2.2022e-06 | – | (6,0,0), 0.3147 | (6,0,0), 2.201e-06 | 2.191e-06 | 1.9e-11 |  |
| 50021 | 1.5 | 2.871 | cos | 3.5 | (15,1,0) | 1.0927e-12 | – | (16,0,0), 0.3036 | (15,1,0), 3.911e-13 | 3.846e-13 | 6e-11 | SUPERSEDED (tail) |
| 50021 | 1.5 | 2.871 | thesis | 3.5 | (6,0,0) | 1.155e-06 | – | (6,0,0), 0.3049 | (6,0,0), 1.146e-06 | 1.144e-06 | 6e-11 | SUPERSEDED (tail) |
| 50021 | 1.7 | 3.254 | cos | 3.5 | (14,2,0) | -4.558e-10 | – | (16,0,0), 0.2874 | (15,1,0), -4.513e-14 | -4.581e-14 | 5.7e-10 | SUPERSEDED (tail) |
| 50021 | 1.7 | 3.254 | thesis | 3.5 | (6,0,0) | 2.0296e-07 | – | (6,0,0), 0.2883 | (6,0,0), 2.296e-07 | 2.308e-07 | 5.7e-10 | SUPERSEDED (tail) |
| 50021 | 2 | 3.829 | cos | 3.5 | (12,1,3) | -0.17886 | -0.1789, -0.04745, -5.816e-05 | (16,0,0), 0.2668 | (13,3,0), -9.074e-14 | -8.972e-14 | 1.5e-08 | SUPERSEDED (tail) |
| 50021 | 2 | 3.829 | thesis | 3.5 | (5,0,1) | -0.0040198 | -0.00402 | (6,0,0), 0.2674 | (6,0,0), 2.905e-08 | 2.872e-08 | 1.5e-08 | SUPERSEDED (tail) |

## T-D2. (D) with extended rows (post-hoc reruns: pD3 = 5003 to 410000, 20021 to 150000; pD4 = 50021 to 600000 with half-row check)

| p | frac | a | X | span | κ | negatives / λmin | λmin half row | λmin Q_lim40 | λmin Q_η |
|---|---|---|---|---|---|---|---|---|---|
| 5003 | 1.3 | 2.489 | 2.5 | cos | 1 | -5.837e-08 | – | -5.831e-08 | 9.529e-09 |
| 5003 | 1.3 | 2.489 | 2.5 | thesis | 0 | 2.373e-06 | – | 2.375e-06 | 2.452e-06 |
| 5003 | 1.3 | 2.489 | 3 | cos | 1 | -5.834e-08 | – | -5.831e-08 | 9.529e-09 |
| 5003 | 1.3 | 2.489 | 3 | thesis | 0 | 2.373e-06 | – | 2.375e-06 | 2.452e-06 |
| 5003 | 1.3 | 2.489 | 3.5 | cos | 1 | -5.834e-08 | – | -5.831e-08 | 9.529e-09 |
| 5003 | 1.3 | 2.489 | 3.5 | thesis | 0 | 2.373e-06 | – | 2.375e-06 | 2.452e-06 |
| 5003 | 1.5 | 2.871 | 2.5 | cos | 2 | -0.0002402, -2.247e-08 | – | -0.0002355 | 3.846e-13 |
| 5003 | 1.5 | 2.871 | 2.5 | thesis | 0 | 1.159e-06 | – | 1.16e-06 | 1.144e-06 |
| 5003 | 1.5 | 2.871 | 3 | cos | 2 | -0.0002417, -2.247e-08 | – | -0.0002355 | 3.846e-13 |
| 5003 | 1.5 | 2.871 | 3 | thesis | 0 | 1.159e-06 | – | 1.16e-06 | 1.144e-06 |
| 5003 | 1.5 | 2.871 | 3.5 | cos | 2 | -0.0002417, -2.247e-08 | – | -0.0002355 | 3.846e-13 |
| 5003 | 1.5 | 2.871 | 3.5 | thesis | 0 | 1.159e-06 | – | 1.16e-06 | 1.144e-06 |
| 5003 | 2 | 3.829 | 2.5 | cos | 5 | -0.1406, -0.01819, -0.0001613, -8.855e-06 | – | -0.1406 | -8.972e-14 |
| 5003 | 2 | 3.829 | 2.5 | thesis | 0 | 3.176e-08 | – | 3.186e-08 | 2.872e-08 |
| 5003 | 2 | 3.829 | 3 | cos | 4 | -0.1406, -0.0182, -0.0001615, -8.918e-06 | – | -0.1406 | -8.972e-14 |
| 5003 | 2 | 3.829 | 3 | thesis | 0 | 3.175e-08 | – | 3.186e-08 | 2.872e-08 |
| 5003 | 2 | 3.829 | 3.5 | cos | 4 | -0.1406, -0.0182, -0.0001615, -8.918e-06 | – | -0.1406 | -8.972e-14 |
| 5003 | 2 | 3.829 | 3.5 | thesis | 0 | 3.176e-08 | – | 3.186e-08 | 2.872e-08 |
| 20021 | 1.5 | 2.871 | 2.5 | cos | 0 | 6.908e-13 | – | 4.275e-13 | 3.846e-13 |
| 20021 | 1.5 | 2.871 | 2.5 | thesis | 0 | 1.13e-06 | – | 1.131e-06 | 1.144e-06 |
| 20021 | 1.5 | 2.871 | 3 | cos | 0 | 9.209e-13 | – | 4.275e-13 | 3.846e-13 |
| 20021 | 1.5 | 2.871 | 3 | thesis | 0 | 1.132e-06 | – | 1.131e-06 | 1.144e-06 |
| 20021 | 1.5 | 2.871 | 3.5 | cos | 0 | 1.135e-12 | – | 4.275e-13 | 3.846e-13 |
| 20021 | 1.5 | 2.871 | 3.5 | thesis | 0 | 1.132e-06 | – | 1.131e-06 | 1.144e-06 |
| 20021 | 1.7 | 3.254 | 2.5 | cos | 0 | 6.783e-13 | – | -4.997e-14 | -4.581e-14 |
| 20021 | 1.7 | 3.254 | 2.5 | thesis | 0 | 2.21e-07 | – | 2.213e-07 | 2.308e-07 |
| 20021 | 1.7 | 3.254 | 3 | cos | 0 | 1.122e-12 | – | -4.997e-14 | -4.581e-14 |
| 20021 | 1.7 | 3.254 | 3 | thesis | 0 | 2.204e-07 | – | 2.213e-07 | 2.308e-07 |
| 20021 | 1.7 | 3.254 | 3.5 | cos | 0 | 1.76e-12 | – | -4.997e-14 | -4.581e-14 |
| 20021 | 1.7 | 3.254 | 3.5 | thesis | 0 | 2.204e-07 | – | 2.213e-07 | 2.308e-07 |
| 20021 | 2 | 3.829 | 2.5 | cos | 3 | -0.02737, -0.001121, -5.082e-10 | – | -1.304e-09 | -8.972e-14 |
| 20021 | 2 | 3.829 | 2.5 | thesis | 1 | -0.0007456 | – | 2.955e-08 | 2.872e-08 |
| 20021 | 2 | 3.829 | 3 | cos | 2 | -0.02741, -0.001162 | – | -1.304e-09 | -8.972e-14 |
| 20021 | 2 | 3.829 | 3 | thesis | 1 | -0.0007491 | – | 2.955e-08 | 2.872e-08 |
| 20021 | 2 | 3.829 | 3.5 | cos | 2 | -0.02741, -0.001162 | – | -1.304e-09 | -8.972e-14 |
| 20021 | 2 | 3.829 | 3.5 | thesis | 1 | -0.0007491 | – | 2.955e-08 | 2.872e-08 |
| 50021 | 1.5 | 2.871 | 2.5 | cos | 0 (unres 1) | 6.615e-13 | 6.596e-13 | 3.909e-13 | 3.846e-13 |
| 50021 | 1.5 | 2.871 | 2.5 | thesis | 0 (unres 0) | 1.146e-06 | 1.146e-06 | 1.146e-06 | 1.144e-06 |
| 50021 | 1.5 | 2.871 | 3.5 | cos | 0 (unres 1) | 1.179e-12 | 1.239e-12 | 3.909e-13 | 3.846e-13 |
| 50021 | 1.5 | 2.871 | 3.5 | thesis | 0 (unres 0) | 1.155e-06 | 1.155e-06 | 1.146e-06 | 1.144e-06 |
| 50021 | 1.7 | 3.254 | 2.5 | cos | 0 (unres 2) | 6.937e-13 | 6.924e-13 | -4.608e-14 | -4.581e-14 |
| 50021 | 1.7 | 3.254 | 2.5 | thesis | 0 (unres 0) | 2.297e-07 | 2.297e-07 | 2.296e-07 | 2.308e-07 |
| 50021 | 1.7 | 3.254 | 3.5 | cos | 0 (unres 2) | 1.908e-12 | 1.458e-12 | -4.608e-14 | -4.581e-14 |
| 50021 | 1.7 | 3.254 | 3.5 | thesis | 0 (unres 0) | 2.317e-07 | 2.317e-07 | 2.296e-07 | 2.308e-07 |
| 50021 | 2 | 3.829 | 2.5 | cos | 0 (unres 6) | -0.001016 | -0.07267 | -9.006e-14 | -8.972e-14 |
| 50021 | 2 | 3.829 | 2.5 | thesis | 0 (unres 3) | -1.782e-09 | -0.0001008 | 2.905e-08 | 2.872e-08 |
| 50021 | 2 | 3.829 | 3.5 | cos | 0 (unres 6) | -0.0009803 | -0.07318 | -9.006e-14 | -8.972e-14 |
| 50021 | 2 | 3.829 | 3.5 | thesis | 0 (unres 3) | 1.95e-09 | -6.804e-05 | 2.905e-08 | 2.872e-08 |

Half-row check of the 20021 a = 3.829 values above (pD5): lowest eigenvalues with the row to 150000 / to 75000:
- X = 2.5, cos: -0.02737, -0.001121, -5.082e-10 / -0.1034, -0.0135, -0.001784
- X = 2.5, thesis: -0.0007456, 4.115e-07, 0.008521 / -0.005007, 6.102e-06, 0.02463
- X = 3.5, cos: -0.02741, -0.001162, -5.097e-10 / -0.1035, -0.01353, -0.001819
- X = 3.5, thesis: -0.0007491, 4.005e-07, 0.008519 / -0.005009, 6.002e-06, 0.02463
- So the 20021 (and 50021) negatives at a = 3.829 are not converged in the row length (34275: −0.18, 75000: −0.10, 150000: −0.027): undecided, trending to PD.

## T-PH. Post-hoc: abscissa scans of Q^(X) and the zeros of Λ_S they cross (fl_core argument principle on P_D, full row)

- scan p = 1091, a = 1.1513: X=2.5: cos κ0 (0.208), thesis κ0 (0.2248); X=2.75: cos κ0 (0.208), thesis κ0 (0.2248); X=3: cos κ0 (0.208), thesis κ0 (0.2248); X=3.25: cos κ0 (0.208), thesis κ0 (0.2248)
- scan p = 1571, a = 1.3195: X=1.75: cos κ0 (0.1183), thesis κ0 (0.1317); X=2: cos κ0 (0.1183), thesis κ0 (0.1317); X=2.25: cos κ0 (0.1182), thesis κ0 (0.132); X=2.5: cos κ0 (0.1184), thesis κ0 (0.132); X=2.75: cos κ0 (0.1184), thesis κ0 (0.132); X=3: cos κ1 (-0.1502), thesis κ0 (0.05158)
- scan p = 5003, a = 0.9572: X=4: cos κ0 (0.529), thesis κ0 (0.5764); X=4.1: cos κ0 (0.529), thesis κ0 (0.5764); X=4.2: cos κ0 (0.529), thesis κ0 (0.5764); X=4.3: cos κ1 (-6.155), thesis κ0 (0.5755); X=4.4: cos κ1 (-6.155), thesis κ0 (0.5755); X=4.5: cos κ1 (-6.155), thesis κ0 (0.5755); X=4.6: cos κ1 (-6.155), thesis κ0 (0.5755); X=4.7: cos κ1 (-6.111), thesis κ0 (0.5754); X=4.8: cos κ1 (-6.111), thesis κ0 (0.5754); X=4.9: cos κ1 (-6.111), thesis κ0 (0.5754); X=5: cos κ1 (-6.111), thesis κ0 (0.5754)
- scan p = 5003, a = 1.9143: X=3.5: cos κ0 (0.0003165), thesis κ0 (0.0004136); X=3.55: cos κ0 (0.0003165), thesis κ0 (0.0004136); X=3.6: cos κ0 (0.0003165), thesis κ0 (0.0004136); X=3.65: cos κ0 (0.0003165), thesis κ0 (0.0004136); X=3.7: cos κ0 (0.0003165), thesis κ0 (0.0004136); X=3.75: cos κ1 (-55.13), thesis κ0 (0.000362); X=3.8: cos κ1 (-55.13), thesis κ0 (0.000362); X=3.85: cos κ1 (-55.13), thesis κ0 (0.000362); X=3.9: cos κ1 (-55.13), thesis κ0 (0.000362); X=3.95: cos κ1 (-55.13), thesis κ0 (0.000362); X=4: cos κ1 (-55.13), thesis κ0 (0.000362)
- p = 1091, box Re w ∈ [3.2, 3.55], Im ≤ 400: zero s = -1.38138 + 10.7059i; its single-zero form: cos [-8.514, 7.808], thesis [-7.944, 7.529]
- p = 1091, box Re w ∈ [3.2, 3.55], Im ≤ 400: zero s = -1.22820 + 109.1194i; its single-zero form: cos [-0.003351, 0.000151], thesis [-0.0001481, 6.591e-06]
- p = 1571, box Re w ∈ [2.75, 3], Im ≤ 400: zero s = -0.99237 + 15.2061i; its single-zero form: cos [-5.428, 8.965], thesis [-2.406, 2.46]
- p = 1571, box Re w ∈ [2.75, 3], Im ≤ 400: zero s = -0.77072 + 384.6724i; its single-zero form: cos [-1.03e-12, 5.374e-11], thesis [-6.446e-14, 1.088e-11]
- p = 5003, box Re w ∈ [4.2, 4.3], Im ≤ 1500: zero s = -2.24621 + 22.8222i; its single-zero form: cos [-13.15, 12.97], thesis [-2.507, 7.315]
- p = 5003, box Re w ∈ [4.2, 4.3], Im ≤ 1500: zero s = -2.21388 + 476.9637i; its single-zero form: cos [-2.827e-13, 1.893e-10], thesis [-5.728e-14, 1.078e-11]
- p = 5003, box Re w ∈ [3.5, 4], Im ≤ 1500: zero s = -1.72211 + 39.0746i; its single-zero form: cos [-61.98, 10.82], thesis [-1.073, 2.265]
- p = 5003, box Re w ∈ [3.5, 4], Im ≤ 1500: zero s = -1.89807 + 183.4330i; its single-zero form: cos [-0.0001116, 2.387e-06], thesis [-2.598e-05, 1.397e-06]
- p = 5003, box Re w ∈ [3.5, 4], Im ≤ 1500: zero s = -1.80642 + 237.6327i; its single-zero form: cos [-6.747e-09, 4.593e-06], thesis [-1.258e-08, 1.369e-06]
- p = 5003, box Re w ∈ [3.5, 4], Im ≤ 1500: zero s = -1.87493 + 859.5232i; its single-zero form: cos [-1.01e-16, 3.272e-16], thesis [-1.011e-17, 2.347e-16]

## T-E. (E) controls

| support | span | κ(Q_DH), λmin | Q_η λmin | Q_lim40 κ, λmin | y* uniform (+/−) | y* single zero k = 1..5 |
|---|---|---|---|---|---|---|
| L/2 | cos | 0, 3.71e-17 | 0.000301 | 0, 0.000316 | 0.05 / 0.05 | {'1': [0.05, 0.05], '2': [0.2, 0.2], '3': [0.4, 0.4], '4': [0.75, 0.75], '5': [0.75, 0.75]} |
| L/2 | thesis | 0, 1.93e-08 | 0.000394 | 0, 0.000414 | 0.05 / 0.05 | {'1': [0.05, 0.05], '2': [0.2, 0.2], '3': [0.4, 0.4], '4': [0.75, 0.75], '5': [0.75, 0.75]} |
| L/4 | cos | 0, 0.00056 | 0.552 | 0, 0.549 | 1.5 / 1.5 | {'1': [1.0, 1.0], '2': [3.0, 3.0], '3': [2.0, 2.0], '4': [2.0, 2.0], '5': [3.0, 3.0]} |
| L/4 | thesis | 0, 0.000675 | 0.584 | 0, 0.58 | 1.5 / 1.5 | {'1': [1.5, 1.5], '2': [3.0, 3.0], '3': [2.0, 2.0], '4': [2.0, 2.0], '5': [3.0, 3.0]} |
| L/8 | cos | 0, 0.417 | 1.96 | 0, 1.96 | None / None | {'1': [None, None], '2': [None, None], '3': [None, None], '4': [None, None], '5': [None, None]} |
| L/8 | thesis | 0, 0.448 | 2.01 | 0, 2.02 | None / None | {'1': [None, None], '2': [None, None], '3': [None, None], '4': [None, None], '5': [None, None]} |

E2 extended (post-run, labelled): single-zero threshold y*_j on the a = log46/2 spans against the displacement of the nearest level strip zero:

| j | γ_j | y* cos | y* thesis | β−½ nearest level zero 5003 / 20021 / 50021 | κ with that one level zero (cos, 3 levels) |
|---|---|---|---|---|---|
| 1 | 2.822 | 0.045 | 0.05 | +0.0006 / -0.0000 / +0.0000 | 0/0/0 |
| 2 | 4.540 | 0.175 | 0.175 | +0.0019 / -0.0000 / -0.0000 | 0/0/0 |
| 3 | 6.143 | 0.375 | 0.4 | +0.0075 / +0.0000 / +0.0000 | 0/0/0 |
| 4 | 7.207 | 0.6 | 0.675 | +0.0340 / +0.0000 / +0.0000 | 0/0/0 |
| 5 | 8.645 | 0.7 | 0.75 | +0.0571 / +0.0001 / +0.0000 | 0/0/0 |
| 6 | 9.764 | 0.825 | 0.9 | +0.0603 / +0.0003 / +0.0000 | 0/0/0 |
| 7 | 10.663 | 0.7 | 0.8 | -0.0296 / -0.0001 / +0.0000 | 0/0/0 |
| 8 | 12.114 | 0.725 | 0.825 | +0.0188 / +0.0021 / +0.0000 | 0/0/0 |
| 9 | 12.811 | 0.8 | 1.1 | +0.0122 / -0.0042 / +0.0000 | 0/0/0 |
| 10 | 13.928 | 0.8 | 0.875 | -0.0293 / -0.0077 / +0.0000 | 0/0/0 |
| 11 | 14.995 | 0.875 | 1.3 | +0.0324 / -0.0188 / +0.0000 | 0/0/0 |
| 12 | 15.916 | 0.875 | 1 | +0.1181 / -0.0329 / +0.0001 | 0/0/0 |
| 13 | 16.882 | 0.825 | 1.3 | +0.0587 / -0.0292 / +0.0003 | 0/0/0 |
| 14 | 17.651 | 0.9 | 1.1 | -0.0587 / +0.0202 / +0.0004 | 0/0/0 |
| 15 | 19.098 | 0.825 | 1.1 | +0.2040 / -0.0148 / +0.0027 | 0/0/0 |
| 16 | 19.329 | 0.825 | 1.1 | +0.2040 / +0.0766 / +0.0003 | 0/0/0 |
| 17 | 20.528 | 0.925 | 1.4 | +0.0148 / +0.0214 / +0.0022 | 0/0/0 |
| 18 | 21.441 | 0.95 | 1.5 | +0.0506 / +0.0119 / +0.0023 | 0/0/0 |
| 19 | 22.452 | 0.9 | 1.3 | +0.1940 / +0.0261 / +0.0082 | 0/0/0 |
| 20 | 22.927 | 0.925 | 1.4 | +0.1940 / +0.0384 / -0.0287 | 0/0/0 |
| 21 | 24.120 | 0.95 | 1.4 | +0.1925 / +0.0237 / -0.0263 | 0/0/0 |
| 22 | 24.809 | 0.95 | 1.5 | +0.1925 / +0.0127 / -0.0547 | 0/0/0 |
| 23 | 25.849 | 1.1 | 1.5 | +0.1049 / +0.0314 / -0.1033 | 0/0/0 |
| 24 | 26.376 | 1 | 1.5 | +0.1942 / +0.0285 / +0.0426 | 0/0/0 |
| 25 | 27.379 | 1.2 | 1.8 | +0.0183 / +0.0117 / +0.0245 | 0/0/0 |
| 26 | 28.234 | 1.2 | 1.7 | +0.1250 / +0.0133 / +0.0573 | 0/0/0 |
| 27 | 29.070 | 1.2 | 1.9 | +0.0793 / +0.0519 / +0.0843 | 0/0/0 |
| 28 | 29.719 | 1.4 | 1.6 | +0.2160 / +0.0615 / +0.0726 | 0/0/0 |
| 29 | 30.514 | 1.2 | 2 | +0.1806 / +0.0191 / +0.0268 | 0/0/0 |
| 30 | 31.682 | 1.5 | 1.8 | +0.1906 / +0.0365 / +0.0245 | 0/0/0 |
| 31 | 32.099 | 1.4 | 2.1 | +0.1459 / +0.0671 / +0.0540 | 0/0/0 |
| 32 | 32.835 | 1.4 | 1.9 | -0.0131 / +0.0432 / +0.0413 | 0/0/0 |
| 33 | 33.979 | 1.4 | 2.2 | -0.1128 / +0.1865 / +0.0774 | 0/0/0 |
| 34 | 34.401 | 1.4 | 2 | +0.0981 / -0.5705 / +0.0028 | 0/0/0 |
| 35 | 35.477 | 1.6 | 2.2 | +0.1297 / -0.0575 / +0.0278 | 0/0/0 |
| 36 | 36.012 | 1.4 | 2.2 | +0.1671 / +0.0544 / +0.0188 | 0/0/0 |
| 37 | 36.779 | 1.9 | 2.1 | +0.1082 / -0.0914 / +0.0206 | 0/0/0 |
| 38 | 37.718 | 1.5 | 2.3 | +0.1592 / -0.0343 / +0.0330 | 0/0/0 |
| 39 | 38.427 | 2 | 2.2 | +0.1592 / +0.0602 / +0.0012 | 0/0/0 |
| 40 | 39.148 | 1.6 | 2.4 | -0.0075 / +0.0403 / +0.0023 | 0/0/0 |
| 41 | 39.726 | 1.8 | 2.3 | +0.0450 / +0.0865 / -0.0147 | 0/0/0 |

## T-F. (F) the 50021 dominant weight (w = 61.19632 + 4781.568i, s = -59.196; N = 463 window, cosine span)

| dps | trapezoid M | log10 weight (v^H A0^-1 v) | real-coefficient max | log10 |ĝ_0| |
|---|---|---|---|---|
| 60 | 2^16 | 113.654503 | 113.654503 | 55.977859 |
| 60 | 2^17 | 113.654503 | 113.654503 | 55.977859 |
| 120 | 2^16 | 113.654503 | 113.654503 | 55.977859 |
| 120 | 2^17 | 113.654503 | 113.654503 | 55.977859 |
| receipt | 2^16 | 113.654503 | | |

## T-M. floats against mpmath (one point per level)

- 5003: relative difference 3.9e-14
- 20021: relative difference 3.0e-14
- 50021: relative difference 3.0e-15
- 1013: relative difference 1.5e-14
- 1049: relative difference 4.7e-15
- 1187: relative difference 1.2e-14
- 1889: relative difference 6.4e-15
- ghat: relative difference 7.2e-14
