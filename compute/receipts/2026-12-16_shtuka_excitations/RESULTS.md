# shtuka_excitations — results (2026-12-16)

VERDICT: negative

No rule of the pre-registered grammar (`PREREG.md`: 1209 values, 4836 comparisons) gives mμ/mₑ and mτ/mₑ together
within 0.1%, and none gives α⁻¹ within 0.01%. There is one hit at 1% and none at 0.1%. Both nulls expect more chance
hits than were seen: Null A (log-uniform spectra, Sato–Tate Frobenius data) expects 2.05 at 1% and 0.20 at 0.1%; Null B
(random signs of the true spectrum, permuted brackets) expects 1.68 at 1% and 0 at 0.1%.

## The spectra used (exact, from the tree; every cross-check in `log.txt` §2 passes)

| block | excitations | eigenvalues | source |
|---|---|---|---|
| rank 16, p = 2 | 1: `Δ⊗[4] ⊕ [7] ⊕ [1]` | photon 32895, matter 1800, gap 31095 = 3²·5·691 | `ExchangeCoupling.lean` l.95–115; `Rank24Ladder.lean` l.232 |
| rank 16, p = 3 | 1 | photon 7176640, matter 100800, gap 7075840 = 2¹¹·5·691 | `ExchangeCoupling.lean` l.116–117; `Rank24Ladder.lean` l.249 |
| rank 24, p = 2 | 23 | Nebe–Venkov's 24 eigenvalues; gaps 4197825 … 8488935 | `ShtukaMassLaw.lean` l.575; spectrum of `nbr24TwoL` (`ShtukaThree.lean` l.73, l.178) |
| rank 24, p = 3 | 2 of 23 | `Sym²Δ₁₁ ⊕ [21]`, gap 31381350400; `Δ₁₁[12]`, gap 47004805120 | `sym2Mode`, `deltaMode` (`Rank24Ladder.lean` l.123, l.83) at τ(3) = 252 |

Frobenius data: Δ at 2 and 3, `E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` at 2 (a = −24, 252, 216, −528, 456, −288; `LeechLock.lean` l.529,
l.533, `Rank24Ladder.lean` l.494–518, recomputed from q-expansions), with `D∓ = det(1 ∓ Frob_p) = 1 + p^{w−1} ∓ a` and the
Satake angle θ. Six of the 23 rank-24 excitations at 2, and the rank-16 one at 2 and 3, factor as `[k]_p · D⁻` (checked).

The cross-checks against the tree's theorems: row sums 8390655, reciprocity for all 576 pairs with the `|Aut|` of
`RH.Rank24Ladder.niemeier`, Σ1/|Aut| = Siegel's mass (also from Bernoulli numbers), the 24 eigenvectors, the
characteristic polynomial, trace 17924625, determinant, cusp determinant = ∏ gaps and divisible by the mass numerator
`131·283·593·617·691²·3617·43867`, the seven tree-identified modes, the rank-16 eigenvalues, reciprocity, mass and 691,
`gaps_two`, `gaps_three`, τ(n) for n < 12 and a_w(2).

## Closest values per target

| target | closest value | rule | error |
|---|---|---|---|
| mμ/mₑ = 206.7682830 | 202.358 | R1: gap(`Δ₂₁[2]…`, rank 24) / gap(rank 16), p = 2 | −2.13% |
| mτ/mₑ = 3477.23 | 3696.74 | R2: gap(`Sym²Δ`, rank 24, p = 3) / gap(`Δ₁₁[12]`, rank 24, p = 2) | +6.31% |
| mτ/mμ = 16.8170 | 16.5227 | R1 √: √(8488935/31095) = √273, p = 2 | −1.75% |
| α⁻¹ = 137.035999177 | 138.2 = 691/5 | F1: D⁻(Δ, 2)/[4]₂ = 2073/15 | +0.849% (the only hit at 1%) |

Best in each family (full list in `log.txt` §5): for α⁻¹, R1 gives 135 (−1.49%), R2 105.8 (−22.8%), F2 65.0 (−52.6%); for
mμ/mₑ, R2 227.6 (+10.1%), F2 252.7 (+22.2%), F1 138.2 (−33.2%); for mτ/mₑ, R1 4435 (+27.5%), F1 4422.4 (+27.2%); for mτ/mμ,
F2 16.289 (−3.14%). R3 (photon over gap, all in [1.0, 2.0]) and F3 (Satake angles, all below 3.4) reach no target, as
expected.

## Null models (20000 draws each, seed 20261216)

| | expected hits at 1% | at 0.1% | α⁻¹ at 0.01% | P(S1) | P(S2) |
|---|---|---|---|---|---|
| observed | 1 | 0 | 0 | not met | not met |
| Null A, log-uniform spectra, Sato–Tate Frobenius | 2.047 (99th pct 6) | 0.198 (99th pct 2) | 0.0099 | 0.0000 | 0.0098 |
| Null B, random signs, permuted brackets | 1.678 (99th pct 5) | 0.000 | 0.000 | 0.0000 | 0.0000 |

P(null ≥ observed hits at 1%): 0.86 (A), 0.78 (B). The true spectrum hits no more often than a random one of the same
shape (slightly less, not significantly).

## Why it fails, structurally

At p = 2 the excitation gaps fill two narrow windows: the rank-24 gaps lie in [4197825, 8488935] (ratios ≤ 2.02), and
every rank-24 gap over the rank-16 gap lies in `[D⁺(Δ,2)/[4]₂, [12]₂/[4]₂] = [135, 273]`. That window contains 137.04 and
206.77, so the grammar was bound to land near both; the nulls measure how near by chance (Null A expects 0.34 hits at 1%
for mμ/mₑ and 0.90 for α⁻¹ over the whole grammar). At p = 3 the same ratios are 4435 and 6643, and cross-prime ratios jump
by powers of p. The Frobenius determinants scale as `p^{w−1}` (Ramanujan–Deligne keeps every `D∓` in
`[(p^{(w−1)/2} − 1)², (p^{(w−1)/2} + 1)²]`), so their ratios sit close to powers of `p²` (`D⁻(E₄²Δ)/D⁻(Δ) = 252.7 ≈ 2⁸`),
while none of the three lepton ratios is within 5% of a power of 2 or 3. The lepton hierarchy needs the triple (e, μ, τ) in
one rule with a shared denominator; no such triple comes within 1%, let alone 0.1%.

## Post hoc, not counted

* The one 1% hit is `D⁻(Δ, 2)/[4]₂ = 2073/15 = 691/5 = 138.2`: Ramanujan's 691 over 5. α⁻¹ = 137.036 sits between it and
  the Sym² ratio `D⁺(Δ, 2)/[4]₂ = 2025/15 = 135`. Their arithmetic mean `(1 + 2¹¹)/15 = 136.6` (−0.318%) and geometric mean
  `√4197825/15 = 136.59` (−0.325%) are both near `2¹¹/[4]₂ = 136.53` (−0.367%): the value is p = 2's `p¹¹/(1 + p + p² + p³)`,
  not a constant of the shtuka. At p = 3 the same expressions give 4422.4, 4435 and 4428.7. Neither mean is in the
  grammar (the geometric mean was noted before the run, `PREREG.md`), and both miss the 0.01% α criterion by a factor of
  about 30.
* The rank-24 and rank-16 gaps at 2 share 691 (`Sym²` gap `3⁵·5²·691`, `Δ₁₁[12]` gap `3³·5·7·13·691`, NV#22's gap
  `3²·23·59·691`); the mass law and the mass congruence of the tree explain the 691s, and they carry no lepton or α
  information here.

## What was not done, and why

* Rank 24 at p = 3: only the two modes whose trace the tree has (as a formula in τ(3)). Chenevier–Lannes' full tables at
  3 ≤ p ≤ 31 sit in the `2026-12-14_shtuka_three` receipt, not in the tree, so the brief's "only what the tree has
  exactly" kept them out. a_w(3) for w = 16 … 22 is not in the tree either.
* No products of several gaps beyond what the spectrum already contains (the Sym² gap is `D⁻·D⁺`). The previous receipt
  showed products grow with the number of factors, not with anything mass-like; a product family would have to be fixed
  in advance in a new pre-registration.
* Ranks 8 (no excitation) and 32 (no spectrum in the tree) give nothing to test.
* The α construction of `RH.AlphaDigits` (from `B₂(167)`, a level picture) was read as guidance and not used.
