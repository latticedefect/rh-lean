# secondDiff_primes — run

## Proposal
- QUESTION: On prime powers up to 10⁸, for one pole-free piece (a = 1/8, and a = 1/16): are |Q(S)| ≤ Q(0) and the second differences of the far pairing Q along 2 log 2 (against D = 2(Q(0) − Q(2 log 2))) and along 2 log 3, 1, 0.5, 0.1 (against 4Q(0)) within the bounds RH gives, with band maxima that do not grow in S; does run a reproduce the quick test; and does a planted off-line term show as growth? (Tom: "Measure on primes", "Make it a receipt"; the input of RH.SecondDiffDoor.rh_iff_secondDiff)
- HYPOTHESIS: registered in `proposal.md` (commit cffbb4339, before this run; the quick test it repeats disclosed there): every ratio ≤ 1 in runs a, b, c; per step the band maximum past S = 11 at most that on [0, 6); run a reproduces the quick test to 3 digits; in control d the 2 log 2 band maximum past S = 11 more than twice that on [0, 6).
- NODES: none (the door RH.SecondDiffDoor.rh_iff_secondDiff is sealed whole, not a frozen statement)

## Environment
SageMath version 10.9, Release Date: 2026-05-04; `sage -python` (numpy, scipy). Repository commit at the run: cffbb4339 (the proposal). Script:
`compute/sage/secondDiff_primes/secondDiff_primes.py` (written after the proposal commit, before the runs, unchanged since; sha256
prefix e93a99d90f5dc829; committed with this receipt). Deterministic (no randomness).

## Commands (repository root)
    sage -python compute/sage/secondDiff_primes/secondDiff_primes.py run 1 8 30000000 compute/receipts/2026-11-19_secondDiff_primes/data/run_a.json                # 72 s
    sage -python compute/sage/secondDiff_primes/secondDiff_primes.py run 1 8 100000000 compute/receipts/2026-11-19_secondDiff_primes/data/run_b.json 0.1,20,0.05   # 90 s (b and control d)
    sage -python compute/sage/secondDiff_primes/secondDiff_primes.py run 1 16 100000000 compute/receipts/2026-11-19_secondDiff_primes/data/run_c.json              # 74 s

## Files
`data/run_a.json`, `data/run_b.json` (with `control`), `data/run_c.json`, their `.log`; `log.txt` (all stdout). Wall clock (EST):
2026-11-19 21:12:42 – 21:17:44.
