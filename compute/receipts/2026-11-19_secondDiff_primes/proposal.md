# secondDiff_primes — proposal (registered 2026-11-19, before this run)

Tom: "Measure on primes", then "Make it a receipt". The input of the sealed door `RH.SecondDiffDoor.rh_iff_secondDiff`
(`Vendor/Whole/Nov19/SecondDiffDoor.lean`): for one step `h > 0`, the far pairing `Q(S) = weilSB p (shift S p)` of a short
symmetric pole-free piece has `Q(S + h) + Q(S − h) − 2Q(S)` bounded above beyond some distance. Under RH
(`abs_pairAt_le_of_rh`, `RH.BoundGivesHeat.pairAt_secondDiff_le`): `|Q(S)| ≤ Q(0)` for `S > a`, the second difference along
`2 log 2` is at most `D = 2(Q(0) − Q(2 log 2))`, and along any step at most `4Q(0)`.

## Disclosure
Earlier runs of the idea (pairings of translates of one piece on prime data): `2026-11-04_weil_levinson`,
`2026-11-13_prime_innovation` (Levinson's recursion on translates of a B-spline). A quick test of exactly run a was made before
registering this (`intake/raw/plans_2026-11-19/heat_step/scratch/secondDiff_primes.py`, `.out`): `a = 1/8`, prime powers up to
`3·10⁷`, `S ≤ 14.88`: `Q(0) = 1058392.503251`, `Q(2 log 2) = −113651.649606`, `max |Q|/Q(0)` by band 0.2209, 0.2864, 0.1729,
0.1690, 0.1453, 0.1563; step `2 log 2`: `max/D = 0.2882` at `S = 2.95`, bands 0.288, 0.199, 0.173; steps `2 log 3`, 1, 0.5, 0.1:
`max/4Q(0)` = 0.1480, 0.1207, 0.1525, 0.1675. Also the day's detection tests (`plans_2026-11-19/detection_height/scratch/`).

## Method
Piece `φ(w) = exp(1 − (a/2)²/(w(a − w)))` on `[0, a]`, `p = φ″ − φ/4` (second difference on 2¹⁴ + 1 points), `A` its
autocorrelation. For `S > a`, by the sealed kernel formula (`RH.CrossPairing.weilSB_of_disjoint_kernel`; the pole part
vanishes for a pole-free piece): `Q(S) = −∫ A(y − S) e^{−5y/2}/(1 − e^{−2y}) dy − Σ_n Λ(n) n^{−1/2} A(log n − S)`, the sum over
every prime power `n ≤ N`. `Q(0) = (1/π)∫₀^∞ |p̂(τ)|² k(τ) dτ`, `k(τ) = Re ψ(¼ + iτ/2) − ln π` (no prime power has
`log n ≤ a`). `S` on a grid of step 0.01 from `a + 0.02` to `log N − a − 2 log 3 − 0.01`; steps `h = 2 log 2, 2 log 3, 1, 0.5, 0.1`;
bands of `S`: `[0, 6)`, `[6, 11)`, `[11, ·)`.
- run a: `a = 1/8`, `N = 3·10⁷` (the quick test repeated);
- run b: `a = 1/8`, `N = 10⁸`;
- run c: `a = 1/16`, `N = 10⁸`;
- control d: run b's `Q` plus a planted term `0.05·Q(0)·e^{δS} cos(γS)`, `δ = 0.1`, `γ = 20` (the shape an off-line zero at
  `β = 0.6` adds; its amplitude is set by hand, not computed from a zero).

## QUESTION
On prime powers up to `10⁸`, for one pole-free piece (`a = 1/8`, and `a = 1/16`): are `|Q(S)| ≤ Q(0)` and the second differences
of `Q` along `2 log 2` (against `D`) and along `2 log 3, 1, 0.5, 0.1` (against `4Q(0)`) within the bounds RH gives, with band
maxima that do not grow in `S`; does run a reproduce the quick test; and does the planted off-line term show as growth?

## HYPOTHESIS
H: in runs a, b, c every ratio is at most 1 and, for each step, the band maximum past `S = 11` is at most the band maximum on
`[0, 6)`; run a reproduces the quick test's printed `Q(0)`, `Q(2 log 2)` and ratios to 3 significant digits; in control d the
band maximum of the second difference along `2 log 2` past `S = 11` is more than twice that on `[0, 6)`.

## WHAT WOULD REFUTE IT
Any ratio above 1 in runs a, b, c (a second difference or a pairing beyond the bound RH gives, on the data).

## Verdict rule
positive: H. negative: the refutation. inconclusive: anything else.

## Scope
A positive is numerical, on prime powers up to `10⁸` (`S ≤ 15.9`, `x ≤ 8·10⁶`), for two pieces; it is consistent with RH and
says nothing beyond that range. It is not a proof of `SecondDiffBounded` for any step.

## NODES
none (the door `RH.SecondDiffDoor.rh_iff_secondDiff` is sealed whole, not a frozen statement; no statement edited).
