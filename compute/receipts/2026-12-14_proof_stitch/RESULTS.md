# proof_stitch — results (2026-12-14)

VERDICT: POSITIVE

All three parts came out as the proposal said. No refutation, no stop.

The archimedean facts the run checks numerically are proved in Lean in `RH.ProofStitch` (standard axioms):
- `norm_gaussSum_sq`: `‖g(χ, ψ)‖² = p`;
- `gaussSum_eq_satake`: `g = √p e^{iθ}`;
- `gaussSum_on_spin_circle`: `‖g‖ = 2·rungSpin (p + 1)`, `ḡ = p/g`, and `g = p^s` with `Re s = ½`.

## (1) OpenAI's tag value is an additive character

| p | terms | accuracy of θ(1) in `v_π` | `v_π(θ(1) − 1)` | `(θ(1) − 1)/π mod π` | `v_π(θ(1)^p − 1)` |
|---|---|---|---|---|---|
| 3 | 111 | 49 | 1 | 1 | 59 |
| 5 | 155 | 99 | 1 | 1 | 108 |
| 7 | 203 | 149 | 1 | 1 | 162 |
| 11 | 302 | 250 | 1 | 1 | 273 |
| 13 | 351 | 299 | 1 | 1 | 316 |

Read with `v_π(π) = 1`, `v_p = v_π/(p−1)`:
- `θ(1) ≠ 1`;
- `θ(1) ≡ 1 + π mod π²`;
- `θ(1)^p = 1` beyond the accuracy at which `θ(1)` was summed.

So OpenAI's tag, evaluated at `1`, is a primitive `p`-th root of unity `ζ`. The map `x ↦ ζ^x` is the additive character of
`F_p` that a Gauss sum, and so the Weil representation, is built on.

## (2) Gross–Koblitz with OpenAI's `π`: Alpöge's Gauss sums are powers of the tag unit

| p | every `v_π(G_a) = a` | min `v_π(G_a + π^a Γ_p(a/(p−1)))` | accuracy | with `ω^{+a}` (max off the quadratic `a`) |
|---|---|---|---|---|
| 3 | yes | 57 | 49 | — (only `a = 1`) |
| 5 | yes | 104 | 99 | 1 |
| 7 | yes | 156 | 149 | 2 |
| 11 | yes | 263 | 250 | 4 |
| 13 | yes | 304 | 299 | 5 |

- Every Gauss sum `G_a = Σ_{x ∈ F_p^×} ω(x)^{−a} ζ^x`, `1 ≤ a ≤ p − 2`, equals `−π^a Γ_p(a/(p−1))` beyond the
  accuracy of `θ(1)`. The difference's valuation is `(min) + (a − 1)` at every `a`, so the residue is a multiple of
  `θ(1)`'s truncation error.
- The convention that fits is `ω^{−a}`. With `ω^{+a}` the difference has valuation `≤ 5`, except at the quadratic `a`,
  where the two characters are the same.
- Stickelberger: `v_p(G_a) = a/(p−1)` exactly, at every `(p, a)`. The valuations of Alpöge's Gauss sums are the multiples
  of OpenAI's tag unit `v_p(π) = 1/(p−1)`.
- The quadratic character, `a = (p−1)/2`, has `v_p(G) = ½` at every `p`. The Weil index's Gauss sum has p-adic
  valuation `½` as well as absolute value `√p`.
- `Γ_p(½)² = (−1)^{(p+1)/2}` to `p^{32}` at every `p` (`+1` at `p = 3, 7, 11`; `−1` at `p = 5, 13`).

## (3) Archimedean

- `g(Legendre)/√p` is `1` for `p ≡ 1 mod 4` and `i` for `p ≡ 3 mod 4`. That holds at all 167 primes `3 ≤ p ≤ 1000`, worst
  residual `9.7e−16`. This is the sign that grh-compact's `eq_one_of_orbits` (`Lib.Weil.Construction.GaussSumSign`)
  fixes modulo 4.
- `|g(χ)|² = p` for all 406 nontrivial characters mod `p`, `3 ≤ p ≤ 60`, worst relative residual `5.8e−14`
  (`RH.ProofStitch.norm_gaussSum_sq`).

## What this stitches

| | archimedean side | p-adic side |
|---|---|---|
| object | the Gauss sum on the spin circle of rung `p + 1` | the Gauss sum at OpenAI's tag |
| value | `‖g‖ = √p` | `g = −π^a Γ_p(a/(p−1))` |
| quadratic `a` | `g = p^s`, `Re s = ½` | `v_p(g) = ½` |

OpenAI's tags price a monomial by powers of Dwork's `π`. Alpöge's Weil representation is built on an additive character
`x ↦ ζ^x` (complex, in grh-compact) and its Gauss sums. `θ(1)` is such a `ζ` in `ℚ_p(π)`, so under any isomorphism
`ℚ̄_p ≅ ℂ` it is his character up to the choice of root, which Galois moves. Gross–Koblitz writes each such Gauss sum as a power of `π` times a p-adic unit. So the
tag slope and the Gauss sums' Stickelberger valuations are one scale. On both completions the Gauss sum of the Weil index
sits at `½`.
