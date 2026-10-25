# Four-loop class-split test: hand-over (2026-10-18)

Status: search-stage check (reframed 2026-10-18 at Tom's word: the 2026-10-06 entry was a search for a rule, not a claimed rule). The class-level numbers rule out the simplest extensions of the three-loop match; rules on finer structure (sectors, gauge sets, other operators) are untouched; C4's own assembly is unfinished. The report's section 4 lists the class values as constraints on candidate rules.
Four-loop findings marked provisional (Tom, 2026-10-18) until the thesis's own C4 assembly is finished; the three unfinished parts (own assembly, sector split, Laporta's six elliptic constants) are in the report's status line.

- Report: thesis_final/review_checks_2026-10-18/class_split_4loop_test.md
- Declaration: thesis_final/review_checks_2026-10-18/class_split_4loop_candidates.json, SHA-256 9e6dae74b220b948bfa4b2595399936dbe6798a06db0f1e5e73713b1e3e32e9f (written 03:42:35 -0400, before the comparison script)
- Scripts and outputs: checks/class_split_4loop_{eigs.sage, eigs_check.py, declare.py, test.py} with _out.txt / .json beside them. Nothing committed.

Key numbers [C]:
- C4^open/C3^open = -2.40543193 (Laporta 2017 eq. 5 / receipt C3 at n_det=0). Nearest candidate -2.43034757 (B2(167) deg-12), rel. gap 1.04e-2, chance 0.266. 9.3% from lambda* = -2.62911166 (the three-loop hit). AKN 2012 Group V gives 12.3 sigma from nearest, 105 sigma from lambda*.
- C4^open/C2^open = 6.3250 (outside spectrum; lambda*^2 = 6.912 at 9.3%; nearest square 6.497 at p 0.68). C5^open/C4^open = -3.12 (Volkov 2019, AHHN 2024), outside spectrum.
- Coverage: within tau = 1.408e-4 of some candidate, 0.23% of the hull; p <= 0.05 covers 4.9%. Three-loop hit family-wise: counting only ratios inside [-2*sqrt2, 3], 1.1% (N=5) / 1.4% (N=6) rel.-gap metric, 4.5% / 5.4% thread metric; counting all, 6.3% (N=7) / 8.9% (N=10) thread metric. (Corrected 10:20: the earlier 1.6%/2.2% mixed conventions.)
- Published values in the test script diffed against the PDF texts and raw arXiv abstracts: checks/class_split_4loop_typed_diff.py, 57 items, 0 mismatches.
- Class split of the golden relation [C]: C4 + phi*C3 = -0.712579 (open) + 0.711622 (closed) = -0.000957 (total). Neither class carries C4 ~ -phi*C3; it is a 0.13% cancellation between them. Now in the report §3, computed in section I of class_split_4loop_test.py; reproduces cn_ratio_spectra.json r4 to 2e-9.
- Precision note on the 2026-10-06 receipt: Sage .n(k) takes bits, so its JSON carries ~12 digits (parts, .n(40)), ~9 (ratios, .n(30)), ~2 (chances, .n(6)). Not used as inputs here.
- Not blind: the receipt's JSON already listed open C4/C3 = -2.4054319, p 0.27 on 2026-10-06. The four-loop step had been run; the thread prose only said "the other six ratios have chance >= 27%".
- All eight receipt ratios reproduce; Sage eigenvalues match the pure-Python ch5_checks.py rebuild to 1e-59.
