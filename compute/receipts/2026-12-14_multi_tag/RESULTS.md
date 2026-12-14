# multi_tag — results (2026-12-14)

VERDICT: PARTIAL

**What held:**
- (1) The separated product's `n`-tag pressure inequality held at every point.
- (4) The cap `m d_p < 1` held at every `X`.

**What was refuted:**
- (1)'s "exactly `n`": additivity is exact at the band primes only.
- (2) at `p = 2, 3` on this grid: the shortcut passed the `n`-tag test there, at low occupation.
- (2)/(3)'s claim for `p ∣ n`.

No stop: nothing contradicts their theorem.

`n` tags are proved in Lean as `n` times the chemical potential: `RH.TensorPhysics.local_le_shifted_tags`, on OpenAI's
`potential`, standard axioms.

## (1) The separated product: `n` tags, `n` chemical potentials

Grid: `p ∈ {2, 3, 5, 7, 1009, 10007}`, `n = 1…4`, `a ∈ {0.5, 1, 2}`, `λ ∈ {0.1, 1}`; 144 points.

The separated local pressure is below `G(a + nμ_p)` at all 144.

`μ_sep/(n·μ_eff(1))` (the ratio of the effective chemical potentials):
- **`1.000000000000` at the band primes 1009 and 10007, at every `n`, `a`, `λ`.** Every contributing degree there is
  below `p`, so `v = d/(p−1)` and the effective chemical potential is linear in the valuations.
- **`0.97 … 1.04` at `p = 2, 3, 5, 7`.** Adding valuations gives `L_sep(λ) = L_1(nλ)`, and `μ_eff` is not linear in `λ`
  once degrees `d ≥ p` contribute. The hypothesis said "exactly"; that holds only at the band primes.

## (2) The shortcut: one phase raised to the `n`-th power

At `p ∤ n`, `θ^n` carries the chemical potential of one tag, not `n`:
- **At the band primes:** `μ_sh/μ_p = 1.00199` (`p = 1009`) and `1.00020` (`p = 10007`) at every `n`. That is the one-tag
  value `p²/(p−1)²·μ_p` from `tag_pressure`, so `μ_sh/(nμ_p) = 0.50, 0.33, 0.25` for `n = 2, 3, 4`.
- **At `p = 5, 7`:** `μ_sh/μ_p` is `1.56–1.65` (`p = 5`) and `1.36–1.42` (`p = 7`) at every `n`, near the one-tag values.

So at those primes the shortcut fails the `n`-tag test at every point (`0/6` per `n`) and passes the one-tag test at every
point.

**Exceptions** (where the hypothesis is refuted on this grid):

| p | n | below G(a + nμ_p) | why |
|---|---|---|---|
| 2 | 3 | 6/6 | low occupation: `v = d/(p−1) = d ≥ 3 d d_p` for `d < p` |
| 3 | 2 | 6/6 | `d/(p−1) = d/2 ≥ 2 d d_p = 4d/9` for `d < p` |
| 2 | 2, 4 | 6/6 | `p ∣ n` |
| 3 | 3 | 6/6 | `p ∣ n` |
| 3 | 4 | 0/6 | `4 > p²/(p−1)² = 2.25` |

At `a ≥ 0.5` few quanta are occupied, and for `n ≤ p²/(p−1)²` (4 at `p = 2`, 2.25 at `p = 3`) the low-degree valuations
`d/(p−1)` already exceed `n d d_p`. The grid did not reach the deep occupation where the slope decides. Part (3) shows that
asymptotically these give one tag.

## (3) Slopes (`K = 20p²`)

| p | d_p | θ^1 | θ^2 | θ^3 | θ^4 | separated n = 2, 3, 4 |
|---|---|---|---|---|---|---|
| 2 | 0.2500 | 0.265625 | 0.515625 | 0.265625 | 1.015625 | 0.531, 0.797, 1.063 |
| 3 | 0.2222 | 0.228395 | 0.228395 | 0.339506 | 0.228395 | 0.457, 0.685, 0.914 |
| 5 | 0.1600 | 0.162000 | 0.162000 | 0.162000 | 0.162000 | 0.324, 0.486, 0.648 |
| 7 | 0.1224 | 0.122935 | 0.122935 | 0.122935 | 0.122935 | 0.246, 0.369, 0.492 |
| 11 | 0.0826 | 0.082720 | 0.082720 | 0.082720 | 0.082720 | 0.165, 0.248, 0.331 |
| 13 | 0.0710 | 0.071044 | 0.071044 | 0.071044 | 0.071044 | 0.142, 0.213, 0.284 |

- **For `p ∤ n` the shortcut's slope is the one-tag slope, identical to six digits.** Multiplying `π` by a unit does not
  move the minimum along `k = p^j`.
- **The separated slope is `n` times the one-factor slope**, and is `≥ n d_p` at every `p`.
- **The hypothesis for `p ∣ n` ("slope ≥ 1") is refuted.** `θ²` at `p = 2` has slope `0.516`, and `θ³` at `p = 3` has
  `0.340`, which is below `3 d_p = 0.667`. The `t^p` term of `exp(nπ(t − t^p))` sets the slope.
  - So raising the phase to a power divisible by `p` is not the paper's multiple-of-`p` rule. That rule is about the
    signal `x` being divisible by `p` (l. 5263–5265), and it was not modelled here.

## (4) The cap

| X | m | m d_p at the bottom of the band | 1/√X |
|---|---|---|---|
| 10⁴ | 81 | 8.09e−3 | 1.00e−2 |
| 10⁶ | 729 | 7.29e−4 | 1.00e−3 |
| 10⁸ | 6561 | 6.56e−5 | 1.00e−4 |

`m d_p < 1` everywhere, about `0.8/√X`. All `m` tags fit under the cap, and a multiple of `p` would supply them.

## Reading

Tags add only when the factors are separated. `n` separated factors, locked to the same power, give `n` times the
chemical potential (proved, `local_le_shifted_tags`; measured, exactly `n` at band primes). One signal raised to the
`n`-th power gives one tag at every prime `p ≥ 5` and asymptotically at every prime.

This is the paper's reason for the separation identity (r:separatephases) and for the slope sectors (l. 1301–1400): the
same lesson as `F(X) = 1 + pX + X²`, now as a pressure.

## Not computed

- The paired-rows system of (r:separatephases) itself (Lemma r:pairrows).
- The momentum splittings of the product rule.
- The multiple-of-`p` rule for a signal `x ∈ pR`.
- Deep occupation (`a < 0.5`) at `p = 2, 3` for the shortcut.
