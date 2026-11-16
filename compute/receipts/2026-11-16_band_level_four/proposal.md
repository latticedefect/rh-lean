# band_level_four — proposal (registered 2026-11-16, before any computation)

Tom: "the live step hasn't moved an inch you can try now", "do you not look at 3-4 things". The thesis band certificate
(`compute/sage/thesis_band/265_lean_hypotheses_certificate.sage`, 259 nested; both read end to end for `thesis_band_rerun`) proved
`0 ≤ W_x(g)` on every window at every level `x ∈ (1, 7/2]` (sealed: `RH.LevelThree.Band.Wire.weilForm_nonneg_of_le_seven_halves`).
At `x₁ = 4` the same five hypotheses would give the whole form at every level `≤ 4`, hence `PFLevel 4`, which is `widen_core` at
`n = 3`: the first instance of the one open statement `RH.Stitch.TransferStep.widen_core_ge_three`. The primes in play are the
same (`2, 3`; `n = 4` sits at the edge of the autocorrelation support); only the window widens.

## Disclosure
Earlier runs of the idea: `2026-11-08_thesis_band_rerun` (7/2, T = J = 70, N = 160: certified, `λ_cert = 8.649e−11`; 299/100 with
N = 64: not certified), `2026-10-30_band_sweep` (x₀ = 2.99: margin ≈ 1e−8, feasible from T = 35; "Not tested: the margin as a function
of x₀"), `2026-11-12_breathing_ladder` (photon-free form along the ladder to x = 4, no certificate). No certificate has been run at
any `x₁ > 7/2`. Nothing of this run has been computed.

## QUESTION
For `x₁ ∈ {15/4, 4, 9/2}` at `T = J = 70, prec 200, N = 160` (mp eigenvectors), and `x₁ = 4` at `T = J = 90, N = 200`: does 265
report all five hypotheses true, and what is `λ_cert`?

## HYPOTHESIS
H: `x₁ = 4` is certified at one of the two settings (`all_hypotheses = true`), with `λ_cert > 0` smaller than at 7/2.

## WHAT WOULD REFUTE IT
Both `x₁ = 4` runs report `hlam` false with the block's lowest eigenvalue interval entirely below 0 (the form indefinite in the basis).

## Verdict rule
positive: H. negative: the refutation. inconclusive: anything else (e.g. not certified only because the balls are too wide).

## Scope
A positive is arb, not kernel: it says a Lean certificate block at `x₁ = 4` (as `hK_kernel` at 7/2) is worth generating. The 15/4 and
9/2 runs only locate where the margin ends.

## NODES
RH_Stitch_TransferStep_widen_core_ge_three (context only; no statement edited).
