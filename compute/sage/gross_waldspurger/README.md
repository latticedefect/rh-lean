# compute/sage/gross_waldspurger/ -- the agent's scripts for the Gross-Waldspurger experiment (hint C5 / H42, H58, with H57; Tom's involution and golden-twist question)

Receipt: `compute/receipts/2026-10-26_gross_waldspurger/`. The exact part is the driver `compute/sage/gross_waldspurger.sage` one level up: it is `ga_exact.sage` (below) with five marked edits
and a rule for the exact identities. It was RERUN at packaging at p = 167 and 197 (the json equal to the agent's except `seconds`). Everything else here is the agent's scripts, packaged without
rerunning (except `ga_cached_rows_check.py`, written at packaging, and run).

Every file here except `ga_cached_rows_check.py` and this `README.md` is **byte-identical** to the agent's scratch copy (sha256 in the receipt's `RUN.md`; `cmp` at packaging); none was edited.
The agent's `*.sage.py` (the preparsed copies Sage writes beside a `.sage` file) are not kept.

The scripts were run by hand, one by one, in ONE scratch folder `exp_gross_waldspurger/` (cwd), and they read and write next to themselves; two of them read sibling scratch folders by relative path
(`../exp_hecke_generator/`, `../exp_sector_split/`). **Run each with cwd = a work folder that holds a copy of these scripts**, with those two sibling folders present (below). `sage` runs the `.sage`
files; `sage -python` (or the Sage-side `python3`) runs the `.py` files (numpy, mpmath of Sage 10.9). No script reads anything from `new-physics`.

## PARI precision (read before running `ga_lvals.sage`)
`ga_lvals.sage p [DIGITS]` sets PARI's real precision to `DIGITS` (default **10**). The first run at p = 167 used 19 digits: `lfuncost` then asks for 322,385 coefficients of the degree-4 L-function
L(f x rho, s) (conductor 108^2 p^2), `mfcoefs` stalled and the run was killed (`ga_lvals_167_prec19_killed.log`, kept). At 10 digits it needs 121,401 coefficients at 167 and finished (about 5.7 min
at 167; 197 took 14 min). Accuracy reached: the Gross-Waldspurger ratios agree to 1.6e-7 (167) and 1.3e-5 (197; 3.9e-8 without the one form with w = 7e-5). PARI prints `lfuncheckfeq: Warning:
#an = 121401 < 216230, results may be imprecise` for the degree-4 and Sym^2 functions at 10 digits; the functional-equation checks still come out at -17 or below (log10 of the defect), and the
warnings are in `log.txt`. A 19-digit rerun would need the 322k coefficients per orbit and was not done.
`ga_lvals.sage` ends with a `json.dump` that failed on a Sage Integer after every value had been printed (the `ga_lvals_{167,197}_truncated.json` in `data/` are the broken 31-byte dumps);
`ga_gw_ratio.py` therefore parses the 12-digit lines of `ga_lvals_<p>.log`. The `ga_lvals.sage` kept here is the file as it stood at 10:07:49, **after** both runs had started (167 at 10:00:19, 197 at
10:00:19, the logs end at 10:05:59 and 10:14:31): its last `json.dump` has `default=float`, which the call shown in the logs' traceback (`log.txt`) does not have (the TypeError is Sage Integer in `deg4`); the version that produced the logs is not kept, so
the edit is known from that difference and the file time, and other edits cannot be excluded. Rerun at packaging (167), the file on disk reproduces the agent's log line for line and writes the json.

## Run order (the agent's; commands are the scripts' `Usage:` lines and the file times; the logs record no command line)
1. `sage ga_exact.sage p [QV]` for p = 167, 197 (QV = 61 by default) -> `ga_exact_<p>.json/.log` (Hecke orbits over Q, exact weights of P_eta, P_0 and x_1, W masses, I1, I2, I6, S(n), D(n), the CM block of B(n);
   the driver `compute/sage/gross_waldspurger.sage p` does this step and adds the rule). 09:43-09:44.
2. `sage ga_survey.sage OUT.jsonl p1 p2 ...` four times, in parallel, with the four lines of `survey_groups.txt` (data/) as the prime lists: `survey_1.jsonl` ... `survey_4.jsonl` (+ `.log`); 174 primes
   p = 2 mod 3, 167 <= p <= 2591 (the 150 < p < 2600 of the proposal), N0 = floor(p/108) + 1; only the 3 x 3 CM block of M(n) = T(n)U for n <= N0 + 6. 09:50-09:51 (70 s).
3. `sage ga_survey_fit.sage` (cwd with `survey_*.jsonl`) -> `ga_survey_fit.log`: I5 at all 174 primes (k = 1 domain 1073 / 1073 for D and for S; the all-k extension fails 1180 / 1218 for D); also prints the
   table of (r_K(m), a_eta(m)) at N0. 09:54.
4. `sage ga_dh.sage 800 NCPU` -> `ga_dh_5003.json/.log/.npz` (NB = 800, read off the log; NCPU is not recorded): the 5003 eigenbasis from the cached B_q (q <= 43), the masses by W, the checks sum_f S_f = S etc.,
   and the term distribution t_f = w_f Lambda(f, s) at the four off-line strip zeros, the three on-line zeros below the front, 20 random strip points, two points on Re s = 1. 09:55-10:00.
   **Inputs (not in this repository):** `../exp_hecke_generator/level_5003.npz` (keys `H`, `u`, `CM`, `Wperm`, `B<q>`, `primes`; built by `compute/sage/hecke_generator/build_level.sage`; sha256 in the receipt's RUN.md)
   and `../exp_sector_split/zeros_5003.json` (the zeros of Lambda_S at 5003; `compute/receipts/2026-10-26_sector_split/data/zeros_5003.json` on branch `exp/sector-split`, sha256 in RUN.md).
5. `sage ga_orbits5003.sage` (reads `ga_dh_5003.npz` and the level cache) -> `ga_orbits5003.log/.json`: **superseded, wrong** (it matched float roots of the degree-194 / 220 factors to eigenforms and got mixed W signs per
   factor). `sage ga_orbits5003c.sage` (exact power sums p1, p2, p3 of the factors) and `sage -python ga_orbits5003b.py` (assignment by W and the exact power sums of the W = -1 block; masses by orbit; the cubic
   orbit's components; I2 at 5003) are the ones RESULTS.md uses. 10:01-10:05. Input: the level cache.
6. `sage ga_lvals.sage p` for p = 167, 197 (PARI, 10 digits; above) -> `ga_lvals_<p>.log`. 10:00:19-10:14:31 (the two levels ran in parallel with each other and with steps 5 and 7).
7. `python3 ga_gw_ratio.py p` for p = 167, 197 (cwd with `ga_exact_<p>.json` and `ga_lvals_<p>.log`) -> `ga_gw_ratio_<p>.json/.log`: R_eta = w_eta L(Sym^2 f, 2)/L(f x rho, 1) and R_1 = w_x1 L(Sym^2 f, 2)/(L(f,1) L(f x chi_-3, 1))
   for every embedding of every cuspidal orbit, matched to the exact orbits by a_2. 10:08, 10:14.
8. `python3 ga_tables.py` -> `tables.md` (reads the json above and `survey_*.jsonl`). 10:15.
9. `sage -python compute/sage/gross_waldspurger/ga_cached_rows_check.py > ga_cached_rows_check.json` -- **written at packaging, not the agent's.** The agent's RESULTS.md says I5 holds in the cached rows at 5003, 20021 and 50021,
   but none of its saved scripts or logs reads them. This script reads, read-only, the cached rows of `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (or the folder in
   `$NP_ROWS`) and compares S(N0) and |D(N0)| with 6 a_eta(N0) + 2 a_eta(m) and 2 r_K(m), m = 108 N0 - p: 5003 (m = 73), 20021 (m = 67), 50021 (m = 91): all agree (`data/ga_cached_rows_check.json`).

## Inputs read from outside this repository
- `../exp_hecke_generator/level_5003.npz` (step 4, 5; regenerable, `compute/sage/hecke_generator/build_level.sage`) and `../exp_sector_split/zeros_5003.json` (step 4; in the sector_split receipt on `exp/sector-split`).
- `new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_{5003,20021,50021}.npz` (step 9 only, read-only; nothing copied; the agent's RESULTS.md also lists them as read).
- `new-physics/thesis_final/09_strong_yangmills_qed_precision/review_checks_2026-10-18/defect_picture/README.md` l.14-22, l.36-49 and `thesis_final/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage` l.6-9, l.20-23 were READ
  by the agent (the first for what the lost 10-18 measurement was, the second for the "time mirror = place swap" claim); no script reads them.
At 167, 197 and in the survey the Brandt modules are rebuilt from `BrandtModule(p)`; nothing else is needed.
