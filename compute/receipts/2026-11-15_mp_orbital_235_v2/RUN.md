# mp_orbital_235_v2 — run

- QUESTION: the dimension map of `mp_orbital_235` again with my guard removed: dimension by dimension (4 to 11, equal spins also 16 and 24), where are the frequencies of a circular orbit of a Myers–Perry black hole real, where are `log 2, log 3, log 5` matched exactly, and how close is each extremal equal-spin cell? (Tom: "Yes, rerun")
- NODES: none edited. Context: intake `RH.KerrComplexTime` (`myersPerry_at_most_one_horizon`), intake `thesis_lean_framework` `myers_perry_spin_rank`

## Proposal
`proposal.md`, committed in 55f15aee (2026-11-15) before any computation of its quantities; the map itself is as registered
in 313cd023. The script was committed in be2ff483 before the run; its only earlier execution was a smoke run (`d = 12`;
`d = 4` with the target `log 2, log 3, log 7`, where it lists the same two solutions as a brute-force solve of the Kerr
closed forms, one of them where `∂g_φφ/∂r < 0`; a direct integration at `a/M = 1.3`, `r/M = 0.947`).

## Environment
Sage 10.9 (`sage -python`: Python 3.14.3, sympy 1.14.0, scipy 1.17.1, mpmath 1.4.1, numpy 2.4.4), macOS 26.5.1 arm64.

## Commands (repository root)
    sage -python compute/sage/mp_orbital_235/mp_orbital_235_v2.py compute/receipts/2026-11-15_mp_orbital_235_v2/data
    sage -python compute/sage/mp_orbital_235/mp_posthoc_v2.py compute/receipts/2026-11-15_mp_orbital_235_v2/data/posthoc.json     # after the run
Run: 2026-11-15 08:28:45–08:53:19 EST (1,400 s; 23 minutes of it the direct integrations of C3 and C6). Seed 20261115.

## Files
* `log.txt` (moved out of `data/`); `data/results.json` (controls C1–C4, C6; M1 per dimension, case and direction; M2, the
  123 exact matches, each with its direction, stability and `∂g_φφ/∂r`; M3, every choice at each extremal cell).
* `data/posthoc.json` and `compute/sage/mp_orbital_235/mp_posthoc_v2.py`: after the run, not registered: the chance rate
  of the near-misses at the extremal cells of `d = 4, 6, 16`.
* Units: `μ = 1`; at `d = 4`, `M = ½`.

## Differences from the proposal
* C6 integrates 12 periods (C3 integrates 40): the integration is slow near the ring; set in the script before its commit.
* The chance rate of F1 was not computed by the run (no extremal cell reached `10⁻³`); the post hoc script computes it for
  the near-misses.
* The largest deviation of the dropped equal-spin frequency from `Ω` is `3·10⁻¹⁰` (below the `10⁻⁶` of the proposal).
