# deep_occupation — 2026-12-14

Tom: "run the deep occupation test at p = 2, 3". This follows `2026-12-14_multi_tag` (PARTIAL). There, the shortcut
`θ^n = exp(nπ(t − t^p))` (one phase raised to the `n`-th power) passed the `n`-tag test at `p = 2, 3` on a grid with
`a ≥ 0.5`, where few quanta are occupied. Its asymptotic slope said it gives one tag.

The models and the pressures are those of `multi_tag` (its `RUN.md`), per copy, temperature `T = 1`:
- geometric with `n` tags: `G(a + nμ_p)`, `μ_p = λ(p−1)/p² log p`;
- separated product: valuation `n·v(λ_d)`;
- shortcut: exact `v(λ_d^{(n)})` of `θ^n`.

Deep occupation means small energy `a` and small `λ`, so the mean quantum number `⟨d⟩` under the local weights is far
above `p²`.

Slopes from `multi_tag` (3), `min_{k ≤ 20p²} v/k` of `θ^n`, against `n d_p`:

| p | n | slope of θ^n | n d_p |
|---|---|---|---|
| 2 | 2 | 0.5156 | 0.50 |
| 2 | 3 | 0.2656 | 0.75 |
| 2 | 4 | 1.0156 | 1.00 |
| 3 | 2 | 0.2284 | 0.44 |
| 3 | 3 | 0.3395 | 0.67 |
| 3 | 4 | 0.2284 | 0.89 |

## Proposal (written before the run)
- QUESTION:
  - At deep occupation (`a ∈ {0.5, 0.1, 0.03, 0.01, 0.003, 0.001}`, `λ ∈ {1, 0.1, 0.01}`), does the shortcut `θ^n` at
    `p = 2, 3` fail the `n`-tag test (`L_shared > G(a + nμ_p)`) wherever its slope is below `n d_p`, that is at
    `(p, n) = (2, 3), (3, 2), (3, 3), (3, 4)`?
  - Does it pass wherever its slope is at least `n d_p`, at `(2, 2), (2, 4)`?
  - Does the separated product stay below `G(a + nμ_p)` at every point?
  - At what mean quantum number `⟨d⟩` do the failures begin?
- HYPOTHESIS:
  - Yes. At `(2, 3)`, `(3, 2)`, `(3, 3)`, `(3, 4)` the shortcut fails once `⟨d⟩` is well above `p²`, and the excess
    `L_shared − G(a + nμ_p)` grows as `a` and `λ` shrink and then settles.
  - `(2, 2)` and `(2, 4)` pass at every point.
  - The separated product passes at every point.
- REFUTES:
  - the shortcut passing at every grid point at a `(p, n)` whose slope is below `n d_p` (a power of one phase would then
    carry `n` tags at depth);
  - `(2, 2)` or `(2, 4)` failing;
  - the separated product failing anywhere (contradicts `RH.TensorPhysics.local_le_shifted_tags`: a stop).
- NODES: (none)

## Run
- command: `sage compute/sage/deep_occupation/deep_occupation.sage > compute/receipts/2026-12-14_deep_occupation/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `8f7756cb11723ff95b321e60ebdaff2df6186935`
- wall time 19.9 s; peak resident memory 0.29 GB
- parameters: `p = 2, 3`, `n = 1…4`, `a ∈ {0.5, 0.1, 0.03, 0.01, 0.003, 0.001}`, `λ ∈ {1, 0.1, 0.01}`, `T = 1`; sums to
  `D = 60/(a + λ d_p log p) + 10` (at most 21965) at 100 bits; valuations of `θ^n` exact to `D_max`
- log: `log.txt`
