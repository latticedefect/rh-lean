# secondDiff_control — proposal (registered 2026-11-19, before this run)

Tom: "Yes, rerun the control". The receipt `2026-11-19_secondDiff_primes` was inconclusive by its rule: on `ζ`'s data up to
`10⁸` every ratio was at most 0.29 of the bound RH gives with no band growth, but its planted off-line control
(`0.05·Q(0)·e^{0.1S} cos(20S)`) grew the step-`2 log 2` band maximum 1.58 times against a registered factor 2 set by hand. This
run decides the control: does the measurement see growth wherever a planted off-line term clearly grows, with the threshold
fixed from the planted term alone before the run?

## Disclosure
Earlier runs of the idea: `2026-11-19_secondDiff_primes` (this session; the measurement and the first control),
`2026-11-04_weil_levinson`, `2026-11-13_prime_innovation`. Planted-only predictions made before registering this, with no
primes (`intake/raw/plans_2026-11-19/heat_step/scratch/control_predict.py`): for `P(S) = e^{δS} cos(γS)` on this run's grid
(`a = 1/8`, `N = 10⁸`, second differences along `h = 2 log 2` at `S ∈ [1.53, 16.09]`), `G_P` = band maximum on `[11, ·)` over
band maximum on `[·, 6)`:

| δ | 0 | 0.05 | 0.10 | 0.15 | 0.20 | 0.30 |
|---|---:|---:|---:|---:|---:|---:|
| γ = 20 | 1.000 | 1.654 | 2.730 | 4.508 | 7.441 | 20.408 |
| γ = 30 | 1.000 | 1.650 | 2.714 | 4.479 | 7.422 | 20.377 |

## Method
`ζ`'s far pairing `Q(S)` of the piece `a = 1/8` from every prime power up to `10⁸`, exactly as
`compute/sage/secondDiff_primes/secondDiff_primes.py` (imported unchanged: `piece`, `q_zero`, `prime_powers`), evaluated once at
the grid points `S` and `S ± 2 log 2`. For each configuration `(γ, δ)`, `γ ∈ {20, 30}`, `δ ∈ {0, 0.05, 0.10, 0.15, 0.20, 0.30}`,
the planted term `0.05·Q(0)·e^{δS} cos(γS)` (amplitude set by hand, as in the first control) is added to `Q`;
`D = 2(Q(0) − Q(2 log 2))` from the planted `Q`; the statistic `G` = band maximum of the second difference along `2 log 2` over
`D` on `[11, ·)` divided by that on `[·, 6)`. `δ = 0` adds `0.05·Q(0) cos(γS)` (an on-line-like term).

## QUESTION
With an off-line-shaped term `0.05·Q(0)·e^{δS} cos(γS)` planted in `ζ`'s far pairing (`a = 1/8`, prime powers up to `10⁸`), does the
second difference along `2 log 2` show growth (`G > 1`) in every configuration whose planted term alone grows at least 2.5 times
(`G_P ≥ 2.5`: `δ ≥ 0.10`, both `γ`), and not at `δ = 0`?

## HYPOTHESIS
H: (1) at `δ = 0`, `G ≤ 1` for both `γ`; (2) `G > 1` in every configuration with `G_P ≥ 2.5`; (3) for each `γ`, `G` does not
decrease as `δ` increases.

## WHAT WOULD REFUTE IT
A configuration with `G_P ≥ 2.5` and `G ≤ 1` (a clearly growing off-line-shaped term the measurement misses), or `G > 1` at
`δ = 0`.

## Verdict rule
positive: H. negative: the refutation. inconclusive: anything else.

## Scope
A positive says the band-growth reading of `2026-11-19_secondDiff_primes` would see an off-line-shaped term of this amplitude with
`δ ≥ 0.10` (`β ≥ 0.6`) on this range; the amplitude is set by hand, not computed from a zero, and nothing is said about zeros
whose terms are smaller. `δ = 0.05` is reported without a prediction.

## NODES
none (the door `RH.SecondDiffDoor.rh_iff_secondDiff` is sealed whole, not a frozen statement; no statement edited).
