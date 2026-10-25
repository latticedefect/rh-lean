# C4 own-numerator assembly: interim hand-over (2026-10-18, session "C4 assembly")

Work tree: thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/family06_remainder/

## Access and repo changes (Tom's word in this session)
- The c4_c7_regulated tree (minus full_contact_C5), all72_regulated and review_checks_2026-10-05 were fetched
  with the `latticedefect` gh login (tufftom gets 404). Sparse patterns added for those paths. Nothing committed.
- Tom retired the project CLAUDE.md: moved to archive/CLAUDE_retired_2026-10-18.md (git mv, staged), replaced by a
  short facts-only CLAUDE.md. Global ~/.claude/CLAUDE.md (no Fable agents) unchanged.

## Measured (not estimated)
- Kira 3.1 seeds every subsector of each `reduce` entry with that entry's (dots, s) corner
  (pyred/integrals.cpp SeedSpec::expand_sector). A per-sector seedling schedule therefore does NOT pin subsectors:
  the top entry's s=5 reaches all 986 sectors. Uniform counts (bulk model): s=2 24M, s=3 84M, s=4 242M, s=5 610M eqs.
  This is why the earlier crossed-family and parallel_generation runs died.
- Measured: <=8-line sectors, uniform s<=2: 22.4M eqs, 8.3 GB peak, 41 min (probe_le8). Full-schedule attempt and
  truncate_sp l=6 both projected >28 GB (stopped by the watchdog / by me; receipts kept).
- Setting d numerically (--set_value) does not reduce generation memory.
- Running: truncate_sp l=7 (s <= t-6 = target support), 473 sector sums via extra relations (validated on a toy:
  method_control/compare.json, exact). Gates declared before results: GATE_DECLARATION.md.
- AMFlow normalization fixed: Kira-stripped = (-1)^(sum a) * AMF / Gamma(1+eps)^4 (masters/check_tad4.json,
  57..37 digits at goal 30). Pilot 5-line master: 150 s.

## Scope (from the notes, for whoever plans next)
family06 = 14 of 891 C4 graphs. Only family05 (7 cut numerators) and the crossed family (7) have other numerators.
Full C4 from own numerators also needs the other 16 open families, 373 closed-loop graphs, and on-shell
counterterms through three loops.

## Shut down at Tom's word (2026-10-18 ~13:15 EDT). Nothing running. No C4 or family06 number exists.
Failures, plainly:
- reduction_tsp7 (truncate_sp l=7): generation + numeric selection finished (12,429,900 eqs, 6,316,553 independent,
  185 masters incl. ~11 likely truncation leftovers), then WEDGED from ~12:58 in the second generation pass:
  generator thread blocked in Fermat::fermat_calc read() with all 6 fer64 idle; zero CPU for >60 s. Killed by PID.
  The 28 GiB cap would have killed it earlier; I swapped in a 36 GiB guard mid-run; peak 34.2 GiB.
  My run_kira.py copy had no CPU-progress stall check (AMFlow.cpp's launcher has one: 180 s zero-CPU -> kill/restage).
- AMFlow queue: 2 of 47 masters at goal 45 done (my pressure valve kept pausing it); master 1930 failed with default
  eta modes (retry with amf_modes All was killed unfinished). Pilots at goal 30: 5 masters; all outputs pass
  amflow_output_lint.
- I ran this without reading the BootLoops index/recipes first (kira-stack build_restage, blade, trust receipt,
  amflow-kit gates); the guards/valve/queue scripts in family06_remainder/ are improvised, not toolkit tools.
- amflow smoke: vacuum leg PASS (88 compared) via kit lint+compare; triangle leg not run (needs a vendor binary).
  Homebrew bash 5.3 installed at Tom's word. turnstile refuses on darwin (rc 69) as installed.

## Shutdown 2 (2026-10-18, evening) — Tom: "shut it all down and just commit locally"

- I(a) pilot stopped before a number. vpc3t (four-loop masters) goal 30 FAILED after 3062.8 s: AMFlow leaf ending integral
  (one-mass four-loop vacuum, family vpc3m_b0_r0_f0_b1_r8_f6, indices 1^6) has no Vacuum entry / explicit_boundary and Kira
  does not lower it (amfsystem.cpp:5306). Goal-45 pass stopped by me (vpc0 done, vpc1 killed). assemble_ia.py not run.
- CORRECTION: the "AMFlow parent max RSS 19956 MiB" reported earlier is the largest process in the tree (macOS wait4 rusage
  folds in children; a Kira child). amflow_cli itself peaked at 21 MiB. Receipts amflow/masters_*.json rewritten.
- Status file: c4_c7_regulated/vp_classes/STATUS.md. Engine stores ignored via c4_c7_regulated/.gitignore.
- Committed locally on master at Tom's request (see git log); research_tools/ edits and patches, chapter evaluations,
  checks/, review_checks_2026-10-18/ belong to other sessions and were left uncommitted.
