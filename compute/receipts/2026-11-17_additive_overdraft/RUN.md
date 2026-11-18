# additive_overdraft — run

- QUESTION: on rh-lean's exact Legendre form (both parities, `J = 40, 60`, 60 digits), do the thesis's receipt-033 claims hold: per-prime-power squares leave a residual positive off the pole plane at one prime (`x = 5/2`), an overdraft `≈ 1.8·e^L` from two primes on, and is it refunded when each prime enters as its whole Euler factor (the sections kernel `Ex`)? And what photon weight can a completion of `Ex` carry? (hint H105; orchestrator's brief on Tom's "see if there is any number theory and stuff I had worked out for RH that could be useful that got flattened or disproved in thesis final", "yeah make tasks for all of these and get them in")
- NODES: none edited. Context: RH_Stitch_TransferStep_widen_core_ge_three (open); RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon, RH_Hammer_WeilCohnElkies_photon_reads_pole, RH_Hammer_WeilCohnElkies_poissonK_le, RH_Hammer_WeilCohnElkies_Ex_zero (sealed); intake RH.Sections.pfLevel_of_grass_completion, RH.Sections.weilForm_ge_of_grass_completion (`intake/raw/plans_2026-11-17/additive_overdraft/PoleWeight.lean`)

## Proposal
`proposal.md`, committed in 702f394cd (2026-11-17) with the script `compute/sage/additive_overdraft/additive_overdraft.py`,
before the registered run; its amendment (H6, H7) committed in 48f7ea2f3 while the registered run was going and before its
quantities were computed at `J = 60`. Seen before registration: the scratch run of `intake/raw/plans_2026-11-17/additive_overdraft/scratch/`
(`J ≤ 40`), disclosed in the proposal; a smoke run of every stage on a separate eight-term cache (not registered values).

## Environment
Sage 10.9 (`sage -python`: Python 3.14, mpmath 1.4.1, numpy, scipy), macOS 26.5 arm64; 4 processes.

## Commands (repository root; `$S = intake/raw/plans_2026-11-17/additive_overdraft/scratch`, `$P` the script, `$R` this folder)
    sage -python $P polys 60 0 $S/ao_cache60_even.json                                   # 18:58–19:10
    sage -python $P polys 60 1 $S/ao_cache60_odd.json                                    # –19:20
    sage -python $P run $S/ao_cache60_even.json $S/ao_cache60_odd.json $R/data/run.jsonl 40,60 5/2,3,4,9/2,5,6,7,8,9,19/2,10,16,36,100 60
    sage -python $P run $S/ao_cache60_even.json $S/ao_cache60_odd.json $R/data/run.jsonl 40 5/2,3,4,9/2,5,6,7,8,9,19/2,10,16,36,100 40
    sage -python $P kappa $S/ao_cache60_even.json $S/ao_cache60_odd.json $R/data/kappa.jsonl 40,60 2,5/2,3,4,5,6,7 80
    sage -python $P thresh $S/ao_cache60_even.json $S/ao_cache60_odd.json $R/data/thresh.jsonl 60 60
    sage -python $P control $S/ao_cache60_even.json $S/ao_cache60_odd.json compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl $R/data/control.json
    sage -python $P offpole $S/ao_cache60_even.json $S/ao_cache60_odd.json $R/data/offpole.jsonl 40,60 5/2,3,4,9/2,5,6,7,8,9,19/2,10,16,36,100 60   # the amendment
    python3 $P report $R/data/run.jsonl $R/data/kappa.jsonl $R/data/thresh.jsonl $R/data/control.json $R/data/tables.md $R/data/results.json
Run: 2026-11-17 18:58:16–19:26:48 EST (the registered stages), 19:32:30 (the amendment's stage).

## Files
* `log.txt`; `data/run.jsonl` (84 rows: level × parity × (`J`, digits)), `data/kappa.jsonl` (14), `data/thresh.jsonl` (2),
  `data/control.json`, `data/offpole.jsonl` (56, the amendment), `data/tables.md` and `data/results.json` (the report and the
  registered rule).
* Not in git (regenerable by the two `polys` commands, about 22 minutes on 4 processes): `$S/ao_cache60_even.json`,
  `$S/ao_cache60_odd.json` (exact data over `ℚ`, written with sorted keys).

## Differences from the proposal
* **Control C2 fails as registered, and the tolerance was mine.** The photon-free minima at `J = 60` are `9.4532792944·10⁻⁴`
  (level 3) and `9.8777454962·10⁻⁸` (level 4): equal to every printed digit to `widen_budget.jsonl`'s own `J = 60`, 150-digit
  rows (`0.00094532792943942873`, `0.00000009877745496205`), but `2.4·10⁻⁴` and `2.3·10⁻³` from its `J = 80` rows, against
  the registered `10⁻³`. The basis at `J = 60` is not converged to `10⁻³` at level 4 for that quantity; the pipeline is the
  same. By the registered rule a failed control makes the verdict INCONCLUSIVE.
* `2026-11-16_ward_completion` (the Ward counterterm is `2·photonK` plus a tail beyond `log x`) was not in the proposal's list
  of earlier runs; found while writing up.
* The threshold stage ran serially (its two-process pool crashed at interpreter exit after writing its rows in the smoke run).
