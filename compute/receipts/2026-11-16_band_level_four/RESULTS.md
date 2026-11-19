# band_level_four — results

VERDICT: inconclusive

| run | x₁ | T | J | N | teeth | μ = k(T) − 2S | block | λ_cert | hJ | hJh | hlam | hδ | hS | all |
|---|---|---:|---:|---:|---|---:|---|---:|---|---|---|---|---|---|
| a | 15/4 | 70 | 70 | 160 | 2, 3 | 0.16178 | CERTIFIED | 2.885e−12 | ✓ | ✓ | ✓ | ✓ | ✗ | ✗ |
| b | 4 | 70 | 70 | 160 | 2, 3, 4 | −0.53136 | not computed (μ ≤ 0) | 0 | ✓ | ✓ | ✗ | ✗ | ✗ | ✗ |
| c | 9/2 | 70 | 70 | 160 | 2, 3, 4 | −0.53136 | not computed (μ ≤ 0) | 0 | ✓ | ✓ | ✗ | ✗ | ✗ | ✗ |
| d | 4 | 90 | 90 | 200 | 2, 3, 4 | −0.28005 | not computed (μ ≤ 0) | 0 | ✓ | ✓ | ✗ | ✗ | ✗ | ✗ |

Neither `x₁ = 4` run certified (not H), and neither found the block indefinite (the block was never formed: not the refutation).

## Reading (written after the run; the verdict above is the registered rule's)
- At `x₁ = 4` the far floor `μ = k(T) − 2S` is negative at `T = 70` and `T = 90`: `S = Σ_{2 ≤ n ≤ ⌊x₁⌋} Λ(n) n^{−1/2} = 1.47099`
  now carries the tooth `n = 4` (`log 2 / 2 = 0.34657`), which 7/2 and 15/4 do not (`S = 1.12441`). `μ > 0` needs `k(T) > 2.94197`,
  i.e. `T ≳ 120`. The tooth `n = 4` sits at the edge of a level-4 window's autocorrelation support, where `A_g(log 4) = 0`; the
  crude bound counts it anyway.
- At 15/4 the block certifies (`λ_cert = 2.885e−12`) but the Schur budget `hS` fails at `J = 70` (`C² = 2.117e−11` against
  `λ(μ − δ) = 4.667e−13`): `J` too small for the tail, not the block.
- 9/2 has the same `S` as 4 (⌊9/2⌋ = 4), so the same `μ`.
- Rerun at `T = 130, J = 150` (and 15/4 at `J = 76`): `2026-11-18_band_level_four_t130`.
