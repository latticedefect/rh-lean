# jitterbug_heegner -- RUN (2026-11-03)

Interpreter: `/usr/local/bin/sage -python` (Sage 10.9, numpy/scipy float64), as `2026-10-30_jitterbug`. Machine: 15 cores, runs 12-14 in parallel.
Code: `compute/sage/jitterbug/jb_core.py` and `jitterbug.py` (read end to end, imported/run **unmodified**; `t = 1`, `c` = the new parameter, so
`Q = x^2 + x y + c y^2`, `D = 1 - 4c`); new scripts in `compute/sage/jitterbug_heegner/`: `make_jobs.py` (tiers S, B, O), `validate.py` (VH1-VH4),
`tabulate.py` (registered criteria C1-C4), `make_jobs_post.py`, `tabulate_post.py`, `c1_exponent.py` (post-hoc, not registered).

## Commands (repository root)
    R=compute/receipts/2026-11-03_jitterbug_heegner; S=compute/sage/jitterbug_heegner; J=compute/sage/jitterbug/jitterbug.py
    python3 $S/make_jobs.py $R S > $R/data/jobs_S.txt            # 96 jobs  (registered tier S)
    python3 $S/make_jobs.py $R B > $R/data/jobs_B.txt            # 355 jobs (registered tier B)
    python3 $S/make_jobs.py $R O > $R/data/jobs_O.txt            # 77 jobs  (registered tier O)
    xargs -L1 -P 14 sage -python $J < $R/data/jobs_S.txt > $R/data/log_S.txt
    sage -python $S/validate.py $R $R/data/validate.txt          # VH1-VH4 (VH1 reads tier-S c = 1, 2 and the old receipt)
    xargs -L1 -P 12 sage -python $J < $R/data/jobs_B.txt > $R/data_band/log.txt ;  same for jobs_O.txt -> data_onset/
    sage -python $S/tabulate.py $R > $R/tables.md
    # post-hoc, NOT registered (written after tiers S, B, O were read):
    python3 $S/make_jobs_post.py $R > $R/data/jobs_post.txt      # 900 jobs -> data_post/;  plus jobs_post_ctl.txt, jobs_post_ctl2.txt, jobs_post_ctl3.txt (Heegner controls at a = 3.5 ... 5; c = 41.5, 41.8 at a = 5)
    sage -python $S/tabulate_post.py $R > $R/tables_post.md
    python3 $S/c1_exponent.py $R > $R/tables_c1_exponent.md

Wall clock (EST, 2026-11-03): proposal.md written 09:06; tier S 09:07:38 - 09:08:34 (96 runs, 2-5 s each); validation 09:09 - 09:10;
tiers B + O 09:09 - 09:13:19 (432 runs); post-hoc 09:18 - 09:30. About 25 minutes in all (cap 75), before the main tier-S run its first two jobs (c = 1, a = 1 and 1.5) were run once on their own as a smoke test; they are the same jobs as in the full run (outputs overwritten, identical).
Probes: four scratch timing probes before the post-hoc batch ((c, a) = (5.01, 3.5), (41.5, 3.5), (41.5, 4), (1.5, 3.5)), deleted; their values reappear in the post-hoc
files or were not used. No implementation repair; no registered number was seen before `proposal.md` was written.
Script bug fixed during tabulation (not in the computation): `tabulate.py` first took the delta list from files present (KeyError), then did not handle the one missing file (below);
both fixed before the tables were read.
Anomalies in the data: `c = 1.005, a = 3` (tier B) overflowed float64 (`ValueError: array must not contain infs or NaNs`; no JSON); the entry is "no eigenvalue".
Layout: `data/` tier S (+ `validate.txt`, job lists, logs), `data_band/` tier B, `data_onset/` tier O, `data_post/` post-hoc; each JSON = `lambda_min` and the first
four eigenvalues per J, Gram condition, ground-state Fourier zeros, |U|, |V|. All files < 2 MB (receipt folder 6 MB); all to be committed.
