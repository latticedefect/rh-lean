# hecke_angle_law — 2026-12-14

Tom, 2026-12-14: "Put it all in" (the Hecke angle law as an SU(2) class law with one adjoint letter, its decay at spin
k/2, and the comparison with the one-link Wilson law of `RH.ClassGaugeBridge`).

The Lean is `Vendor/Whole/Dec14/HeckeAngleLaw/HeckeAngleLaw.lean` (`RH.HeckeAngleLaw`). This run checks its statements
numerically and compares three ratios at spin k/2. Earlier runs of the idea: `2026-12-13_class_gauge_bridge` (β*(q) and
r1, k = 1 only; `decayRatio k` for k ≥ 2 never compared with the Hecke side), `2026-11-12_breathing_ladder_2` (Brandt Hecke
angles at p ≤ 13 against the p-adic Plancherel measure and Sato–Tate), `2026-10-30_deep_bridge` (Kesten–McKay random
spectra as a control), `2026-11-12_odd_prime_two_cert` (a Plancherel control). None computed the moments of the Plancherel
law against χ_k or the Wilson ratio beyond spin ½.

## Proposal (written before the run)
- QUESTION: For q = 2, 3, 5, 7 and k = 1..6, compare (a) the one-link Wilson ratio `decayRatio k` at β*(q) (`r1(β*) = sech(½ log q)`), (b) the Hecke edge ratio `(k + 1)/B_k(η)` (matter at the Ramanujan edge over the vacuum at range k, `B_k` the boost character of `RH.BoostRotation`), (c) the Plancherel average `e^{−kη}/(k + 1)` for even k, 0 for odd k (`RH.HeckeAngleLaw.plancherel_decay`). Does Wilson match Hecke beyond spin ½? Where do the earlier reader's q = 2 pairs (0.855, 0.857) at "k = 2" and (0.392, 0.441) at "k = 3" sit in the table? (e) As q → 1 (q = 1.01, 1.1, 1.5, 2), how does the Wilson − Hecke gap scale with η?
- HYPOTHESIS: (a) = (b) at every k ≤ 6 (the bridge holds at every spin), to 1e−9. Context, not the claim: both expand as `1 − k(k + 2)η²/6 + O(η⁴)`, so a gap, if any, should scale as η⁴.
- REFUTES: any (q, k ≥ 2) with |(a) − (b)| > 1e−9. Stop (a Lean statement contradicted): at k = 1, (a) ≠ (b) beyond 1e−25; the quadrature moments `∫ χ_k dμ_q` differ from `q^{−k/2}` (even k) or 0 (odd k) beyond 1e−25, or `∫ a_{p^k} dμ_q` from 1 / 0; the mass differs from 1; the averages of `cos nθ` differ from 0 (odd n) or `−(q − 1)/(2q^{n/2})` (even n); the Hecke edge by Hecke's recursion differs from `(k + 1)/B_k(η)`; the cosh form of `μ_q` differs from its definition.
- NODES: (none)

## Run
- command: `sage -python compute/sage/hecke_angle_law/hecke_angle_law.py > compute/receipts/2026-12-14_hecke_angle_law/log.txt`
- python: Sage's Python 3.14.3 with mpmath 1.4.1 (SageMath 10.9, 2026-05-04); `/usr/bin/python3` has no mpmath
- machine: Darwin arm64
- repo commit: 6654c92686e3443195b23f5ab2b7347d7a64da9c (script, Lean module and this file uncommitted at the run)
- parameters: mpmath at 40 digits; Wilson ratio as `I_{k+1}(2β)/I₁(2β)` and, at q = 2, 3, 5, 7, also by its defining
  integrals (`mp.quad`); β*(q) by 220 bisection steps on `r1` (strictly increasing, `r1_strictMono`); the Plancherel
  integrals by `mp.quad` on `[0, π]` split at quarters; k = 0..8 for the moment checks, n = 1..8 for the cos averages
- wall time: 5.0 s (5.6 s with Python start-up)
- log: log.txt. The script was run twice. After the first run a post-hoc block (marked in the script and the log) was
  added to check the q → 1 gap against a closed form read off the first run's q = 1.01 row; the second run is the log
  here, and its proposal-time output is identical to the first run's.
