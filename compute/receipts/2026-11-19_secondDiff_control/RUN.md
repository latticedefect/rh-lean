# secondDiff_control — run

## Proposal
- QUESTION: With an off-line-shaped term 0.05·Q(0)·e^{δS} cos(γS) planted in ζ's far pairing (a = 1/8, prime powers up to 10⁸), does the second difference along 2 log 2 show growth (G > 1) in every configuration whose planted term alone grows at least 2.5 times (G_P ≥ 2.5: δ ≥ 0.10, γ = 20, 30), and not at δ = 0? (Tom: "Yes, rerun the control"; deciding the control of 2026-11-19_secondDiff_primes)
- HYPOTHESIS: registered in `proposal.md` (commit 3e45ce24b, before this run; planted-only G_P computed there with no primes): G ≤ 1 at δ = 0; G > 1 wherever G_P ≥ 2.5; G does not decrease with δ.
- NODES: none (the door RH.SecondDiffDoor.rh_iff_secondDiff is sealed whole, not a frozen statement)

## Environment
SageMath version 10.9, Release Date: 2026-05-04; `sage -python` (numpy, scipy). Repository commit at the run: 3e45ce24b (the proposal). Script:
`compute/sage/secondDiff_control/secondDiff_control.py` (written after the proposal commit, before the run, unchanged since;
sha256 prefix 66a02043c5fe0a53; committed with this receipt), importing `compute/sage/secondDiff_primes/secondDiff_primes.py` unchanged
(committed at 87fad5d8e). Deterministic.

## Commands (repository root)
    sage -python compute/sage/secondDiff_control/secondDiff_control.py 1 8 100000000 compute/receipts/2026-11-19_secondDiff_control/data/control.json   # 65 s

## Files
`data/control.json` (ζ alone and all twelve configurations), `log.txt`. Wall clock (EST): 2026-11-19 21:28:36 – 21:29:42.
