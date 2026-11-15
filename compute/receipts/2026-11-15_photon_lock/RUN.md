# photon_lock — run

- QUESTION: at high precision (the method of `widen_budget`: Legendre basis, exact autocorrelation polynomials, 150 digits), at the integer levels `3 … 12`, is the photon-free minimum of the Weil form divided by the full form's second eigenvalue within `0.002` of `0.640` wherever it is resolved, and is it `16/25`? (Tom: "we're excepting a level of quantization here as well", "Yes, test the lock")
- NODES: none edited. Context: RH_Stitch_TransferStep_widen_core_ge_three (open), RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon (sealed)

## Proposal
`proposal.md`, committed in 3cfa9087 (2026-11-15) before any computation of the registered quantities. The script was
committed in 596186de before the run; its only earlier execution was a smoke run at level 2, `J = 6`, 30 digits on a separate
six-term cache (not registered values).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, mpmath 1.4.1), macOS 26.5.1 arm64, 15 cores.

## Commands (repository root; `$S` a scratch folder)
    sage -python compute/sage/widen_budget/widen_budget.py polys 80 $S/wb_cache80.json                # 1083 s, started before the registration
    sage -python compute/sage/photon_lock/photon_lock.py run $S/wb_cache80.json compute/receipts/2026-11-15_photon_lock/data/photon_lock.jsonl 3,4,5,6,7,8,9,10,11,12 60,80 150 300
    sage -python compute/sage/photon_lock/photon_lock.py run $S/wb_cache80.json compute/receipts/2026-11-15_photon_lock/data/photon_lock.jsonl 3,4,5,6,7,8,9,10,11,12 60 100 300
    sage -python compute/sage/photon_lock/photon_lock.py report compute/receipts/2026-11-15_photon_lock/data/photon_lock.jsonl compute/receipts/2026-11-01_widen_budget/data/widen_budget.jsonl compute/receipts/2026-11-15_photon_lock/data/results.json
Run: 2026-11-15 00:59:49–01:00:28 EST (39 s wall, 30 rows, 16 to 19 s each on 12 processes).

## Files
* `log.txt`; `data/photon_lock.jsonl` (30 rows: per level, `J`, digits: the full form's three lowest eigenvalues, the
  photon-free minimum and the next one, the pole moments `c₀, c₁`, `q`, the two-level value, `‖c‖²`, 40 digits each);
  `data/results.json` (the report: resolved levels, H1–H3, C2–C4).
* Not in git (47 MB, regenerable by the first command): `wb_cache80.json`, sha256 of this regeneration
  `57a5b01f646502b501dbc6de4a472fb6b2bb7ef3bf558fd422febd655c3c8d5b`.

## Differences from the proposal
* **Control C1 fails, and cannot pass as written.** The cache is written by a parallel pool in the order the workers finish,
  so its bytes differ from one regeneration to the next; the recorded hash (`1606f386…`) is of another ordering of the same
  3,240 exact entries. The content is checked by C2 (the photon-free minima equal `widen_budget`'s to 30 digits). By the
  registered rule a failed control makes the verdict INCONCLUSIVE.
