# Laporta U-term masters (C81a..C83c): working note (session "U-term masters", 2026-10-18)

Folder: thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/u_term_masters/ (nothing committed).

- Step 1 done: INTEGRALS.md. The six integrals read from the arXiv TeX picture comments (the repo HTML overlays
  the Fig. 3 diagrams). f = 9 lines: main line 3 massive, bubble A=B 2 massive, photons P1-A, P3-A, P2-B, P4-B.
  g = 9 lines: one main-line massive line L-R, photons L-TL, L-BL, R-TR, R-BR, crossed electron box
  TL-TR-BL-BR. dogtag drawn-vs-family IDENTITY-PASS for both. Numerator routing (which k in p.k) is not fixed by the
  figure; candidates tested against Table 3.
- Kira plain reduction (r9 s2 d0): lap81 154,481 eqs / 87 masters / 0.29 GiB / 48 s; lap83 167,229 eqs / 86 masters /
  0.36 GiB / 66 s.
- AMFlow.cpp footguns hit (RUNLOG.md): (1) default blackbox ibp_rank = 5 seeds rank-5 over all subsectors of a
  9-line 4-loop family -> >18 GiB in 25 s; set ibp_rank to the targets' rank. (2) AMFlow starts Kira in its own
  process group, so killpg on amflow_cli orphans Kira; my guard.py now kills every recorded descendant.
- Using ending_schemes [Tradition, Cutkosky, SingleMass] after the C4-assembly session's leafvac check
  (vp_classes/amflow/leafvac_check_g30.json, SingleMass reproduces the one-mass 4-loop vacuum to 29-52 digits).
- 19:48 STOPPED at Tom's prompt, before any value. Pilots (goal 12): memory fits (peaks 8.93 / 11.57 GiB, shared 18 GiB
  budget via guard.py --others); time does not: the f pilot spent 72 min on its top node (eta-DE pass 1 = 46 min
  two-variable FireFly, degrees 57/52, then a closure pass started). No C value, no Table-3 check, closed-form scan
  declared only. Evaluation: u_term_masters/README.md; numbers: MEASUREMENT.md; failures: RUNLOG.md.
  IBP caches kept (rerunning the same job.json reuses them).
