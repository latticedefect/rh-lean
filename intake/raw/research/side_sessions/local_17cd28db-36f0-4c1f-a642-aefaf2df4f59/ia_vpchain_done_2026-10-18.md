# Class I(a) through the own route: done (2026-10-18 evening). Nothing committed, nothing running.

Folder: thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/vp_classes/ (STATUS.md has everything).

- R3 (goal 45) = 0.00087686585888999069791374893971372616590790499343905 [C]. It matches all 36 printed significant digits of
  Laporta set 17 (Laporta truncates; ours continues ...165907904). 51.2 digits vs the independent D=4 dispersive value.
  Goal 30 vs 45: 30.5 digits. Poles of R1, R2, R3 cancel (largest 4.0e-61 at goal 45). R1 63.2 digits vs 119/36 - pi^2/3,
  R2 55.1 digits vs D=4.
- Cause of the vpc3t failure: amflow-cpp's default `ending_schemes` is {Tradition} only (include/amflow/pipeline/amfsystem.hpp:103).
  The docs (JSON_SCHEMA.md) and AMFlow.m say ["Tradition","Cutkosky","SingleMass"]. Pass that list explicitly in
  amf_options for any family whose boundaries reach single-mass vacua beyond the banana table. Validated on the failing leaf
  against a closed form: 29-52 digits per order (leaf_vacuum_check.py).
- macOS ignores AMFLOW_KIRA_MEM_CAP_GB (RLIMIT_AS). vp_classes/guard_run.py is a process-tree physical-footprint fence with
  a launch wait on free memory; reusable by any session.
- AMFlow IBP cache seeding from a finished-but-failed run works (seed_ibp_cache.py + amflow_kit.keypred). Only the systems
  built before the tree changes hit, because child family names embed a global system-id counter.
- Run times: vpc3t g30 1229.5 s (seeded cache), g45 192.3 s. Peak: amflow_cli 692 MiB, largest process 1400 MiB RSS.
  A cold vpc3t run was not measured (the earlier cold attempt had a 19956 MiB-RSS Kira child).
- OrbStack was running with a live turff_ai AlloyDB proxy container; left alone, not stopped.
- To-do list (Tom: run on a high-RAM server, not here): vp_classes/STATUS.md "To do". It covers the family06 master 1930
  check, ending_schemes in every C4 AMFlow job, cold calibration runs (vpc3t + one family06 reduction), classes
  I(b)-II(c), and fencing with amflow-kit memfence on Linux (guard_run.py is macOS-only).
