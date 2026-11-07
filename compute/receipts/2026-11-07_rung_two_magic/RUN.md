# rung_two_magic — run

## Proposal
- QUESTION: does a finite RungMagic 2 certificate (K₂ + far cosines at frequency ≥ log 3 + c·photonK(log 3) ≥ ε on τ > 0) exist, and what margin ε does an LP search find, verified on a 10× finer grid? (the n = 2 rung of widen_core)
- HYPOTHESIS: registered in `proposal.md` before any computation: ε > 0 verified, ε ≤ 9.451e−4, the prime-2 × 1.01 control negative.
- NODES: RH_ZQSwitch_Rung_widen_core_of_rungMagic, RH_Stitch_TransferStep_widen_core, RH_Hammer_WidenTwoTail_K2_tail (context only; no statement edited)

## Environment
Command: `sage -python compute/sage/rung_two_magic/rung_two_magic.py compute/receipts/2026-11-07_rung_two_magic`
Python 3.14.3, scipy 1.17.1, numpy 2.4.4, mpmath 1.4.1 (mp.dps = 30)
Machine: macOS-26.5.1-arm64-arm-64bit-Mach-O
Repository commit at the run: 09bc9c87
Sizes (h_tau, T, h_s, S_max): {"S1": [0.04, 40.0, 0.1, 8.0], "S2": [0.02, 60.0, 0.05, 12.0], "S3": [0.01, 80.0, 0.025, 16.0]}
Wall time: 194.3 s
