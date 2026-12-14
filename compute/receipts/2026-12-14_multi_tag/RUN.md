# multi_tag — 2026-12-14

Tom: "Yes, multi-tag" (after `2026-12-14_tag_pressure`, which computed the one-tag pressure and left the `n`-tag local
pressure uncomputed).

**Their rule** (paper Definition r:tagrules, l. 5031–5050):
- Tags add on products: tag-`a` times tag-`b` gives tag-`(a + b)` when every splitting of the momentum leaves each factor
  its share (the third entry of (r:twotag)).
- In the pressure proof the product's single phase `e(S^{a+b}xyη)` is separated into one phase per factor, by
  (r:separatephases), l. 5312–5322, with paired auxiliary rows (Lemma r:pairrows). Each factor's phase is then reduced to
  Dwork's `exp(π(Z − Z^p))` (l. 5266–5296).
- A multiple of `p` gives every tag at once: "the term of degree `nj` in the phase has valuation at least `j`, which gives
  (r:dworkgain) since `n d_p ≤ m d_p < 1`" (l. 5263–5265).
- The paper's warning about shortcuts: raising one quantity to a power does not add multiplicity (l. 407–410, 1308–1330,
  `F(X) = 1 + pX + X²`).

**The models computed**, per copy, one wire (energy `a`, temperature `T = 1`), local price `λ log|c|_p`:
- **separated:** `n` factors, each with its own Dwork phase, locked to the same power `k` by the product. The
  coefficient of the `k`-th power is `λ_k^n`, so its valuation is `n·v(λ_k)`. This is the product after separation.
- **shared:** one signal with the phase raised to the `n`-th power, `θ(t)^n = exp(nπ(t − t^p))`, coefficients
  `λ_k^{(n)}` exact. This is the shortcut.

Both are compared with the geometric pressures `G(a + nμ_p)` (`n` tags) and `G(a + μ_p)` (one tag),
`μ_p = λ(p−1)/p² log p`.

Earlier runs of the idea: `2026-12-14_tag_pressure` (one tag; `local_le_shifted` in Lean). None on several tags
(searched `compute/INDEX.md` for tag, multi, product rule).

## Proposal (written before the run)
- QUESTION:
  - (1) For `n = 1 … 4` tags, does the separated product keep its local pressure below `G(a + nμ_p)` at every grid point
    (`p ∈ {2, 3, 5, 7, 1009, 10007}`, `a ∈ {0.5, 1, 2}`, `λ ∈ {0.1, 1}`)? Is its effective chemical potential `n` times
    the one-tag value?
  - (2) Does the shared phase `θ^n` give only one tag when `p ∤ n`, so that its local pressure exceeds `G(a + nμ_p)` for
    `n ≥ 2` while staying below `G(a + μ_p)`? Does it give at least `n` tags when `p ∣ n` (the multiple-of-`p` rule)?
  - (3) What are the exact slopes `min_k v/k` of `θ^n` against `d_p` and `n d_p` (`p ≤ 13`, `K = 20p²`)?
  - (4) Does their cap `m d_p < 1` hold at every band prime for `X = 10⁴ … 10⁸` (`q = 3`, `m` as in `tensor_watch`)?
- HYPOTHESIS:
  - (1) Yes at every point, with `μ_eff(n) = n·μ_eff(1)` exactly, since the valuations add.
  - (2) For `p ∤ n` the shared phase has slope about `d_p`, so its pressure lies between `G(a + nμ_p)` and
    `G(a + μ_p)`: one tag, not `n`. For `p ∣ n` the slope is at least 1, more than `n d_p`, so `n` tags hold.
  - (3) The shared slope is `≈ d_p` for `p ∤ n` and `≥ 1` for `p ∣ n`; the separated slope is exactly `n` times the
    one-factor slope.
  - (4) `m d_p ≤ m/X < 1` everywhere, about `X^{−1/2}`.
- REFUTES:
  - (1) any separated `L > G(a + nμ_p)`: would contradict the product rule's pressure inequality, a stop;
  - (2) a shared `θ^n`, `p ∤ n`, `n ≥ 2`, staying below `G(a + nμ_p)` at every point: a power of one signal would then add
    tags, contradicting the paper's reason for separation;
  - (4) any band prime with `m d_p ≥ 1`.
- NODES: (none)

## Run
- command: `sage compute/sage/multi_tag/multi_tag.sage > compute/receipts/2026-12-14_multi_tag/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `257dedf25d6eeeb0ee0e9002e62062b77b31bc81`
- wall time 5.0 s; peak resident memory 0.29 GB
- parameters: slopes at `p ≤ 13`, `K = 20p²`, `n = 1…4`; pressures at `T = 1`, `p ∈ {2, 3, 5, 7, 1009, 10007}`,
  `n = 1…4`, `a ∈ {0.5, 1, 2}`, `λ ∈ {0.1, 1}` (144 points), sums to `d ≤ 70/a + 10` at 200 bits; cap at
  `X = 10⁴ … 10⁸`, `q = 3`
- log: `log.txt`. Headers containing `_sage_const_` are Sage's preparser rewriting text inside f-string braces
  (`1/sqrt X`, `m d_p < 1`); the numbers are unaffected.
