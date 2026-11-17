# golden_four_magicW — run

- QUESTION: is there a weighted dual certificate for the golden form at level 4 (kernel K_G = 2 archKernel + log 5, photon Π_{log 4}, frequencies above log 4), (τ² + ¼)²(K_G + cΠ) + Σ d_j cos(τ s_j) ≥ 0 on τ > 0, with a positive normalised margin and coefficients small enough for a Lean check?
- NODES: none (context: intake `RH.Bootstrap.GoldenChain.PFLevelG`; sealed `RH.ZQSwitch.GoldenRH.goldenWeilForm_le_four`)

## Proposal
Registered in `proposal.md` (commit 5f6a241fe) before any computation; the script was committed before its run (the repository commit below contains it).

## Run
- command: `sage -python compute/sage/golden_four_magicW/golden_four_magicW.py` (Python 3.14.3, numpy 2.4.4, mpmath 1.4.1; macOS-26.5.1-arm64-arm-64bit-Mach-O; 14 worker processes)
- repo commit at the run: fb9772996b683d7cb596aba279e1aeffc4eb3aa7
- started 2026-11-17T05:56:59Z; wall time: 43.5 s
- data: `data/tables.npz` (LP-grid kernel tables), `data/rows.json` (every LP, its certificate, rechecks, the Q(i) control), `data/certificate_<n>.json` (the sparse certificates: active frequencies and coefficients)

## Notes
- The generator was committed in fb9772996 before the run; no smoke test was run.
- The disclosure's guess was margins up to about `1.28`; the largest LP margin is `1.041` (the measured minimum of the
  form is `1.30077`; for `ℚ(i)` the same search reached `1.415` of `1.44`). The search family is less tight for this
  kernel; the registered hypothesis asks only for `0.05`.
- Six certificates meet H (five LP rows and one sparse); the sparse one, `data/certificate_0.json`: 7 frequencies, `Σ|d| = 241.41`, `c = −2.1082`, fine-grid
  normalised minimum `0.5205` at `τ = 0.8925`, tail bound `4.33` on `τ ≥ 40`, `F(0) = 0.0325`. `certificate_1.json`
  (4 frequencies) has `Σ|d| = 2253`, above the registered `1000`.
- `log.txt` is written by the script; its stdout was not kept.
