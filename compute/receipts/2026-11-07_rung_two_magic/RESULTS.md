# rung_two_magic — results

VERDICT: negative

| size | kernel | J | n_tau | eps_LP | eps_ver (10x finer) | argmin | c | sum abs d | tail slack | s |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| S1 | zeta | 70 | 1001 | -3.8272e-01 | -3.8278e-01 | 2.980 | 2.385369 | 1.1149 | -3.331e-16 | 0.1 |
| S1 | control | 70 | 1001 | -3.8662e-01 | -3.8668e-01 | 2.980 | 2.397789 | 1.1083 | -2.220e-16 | 0.1 |
| S2 | zeta | 219 | 3001 | -2.8093e-01 | -2.8094e-01 | 4.412 | 2.305902 | 1.4680 | 2.709e-14 | 3.3 |
| S2 | control | 219 | 3001 | -2.8454e-01 | -2.8454e-01 | 4.350 | 2.302667 | 1.4619 | -3.952e-14 | 1.8 |
| S3 | zeta | 597 | 8001 | -2.2839e-01 | -2.2840e-01 | 16.535 | 2.293075 | 1.7259 | -3.221e-11 | 123.7 |
| S3 | control | 597 | 8001 | -2.3140e-01 | -2.3140e-01 | 2.425 | 2.298942 | 1.7189 | 1.372e-13 | 50.8 |

## Reading (written after the run; the verdict above is the registered rule's)
- No size gives ε > 0: ε_LP = −0.383, −0.281, −0.228 at T = 40, 60, 80; the 10× finer grid agrees to 1e−5, so the
  solutions are not grid artefacts.
- The control (prime-2 weight × 1.01) is within 1.3 % of ζ at every size (−0.387, −0.285, −0.231): the search does not
  see the prime weight at this resolution. Whatever decides ε here is not the arithmetic.
- The tail constraint `Σ|dⱼ| + |c|·P(T) + ε ≤ k(T) − √2 log 2` is active at every size (slack ≤ 3·10⁻¹¹). A finite cosine
  sum does not decay, so its ℓ¹ mass is capped by the kernel's logarithmic growth at T: Σ|dⱼ| = 1.11, 1.47, 1.73, rising
  about log 2 per doubling of T, and ε rises with it (+0.10, then +0.05). The photon term carries the lift at τ = 0
  (c ≈ 2.3, cΠ(0) ≈ 5.3 against K₂(0) ≈ −6.35).
- So the negative is about this formulation (finitely many cosines, ℓ¹ tail bound), not about the rung: by duality the
  best possible margin is at most λ(3) = 9.451·10⁻⁴, and this search is capped far below zero by its own tail bound.
- Next form, to be registered separately: a cosine density that decays in τ (the sealed `WeilMagicD` /
  `pfLevel_of_magicD` family, a Laplace-type density on t > log x) so the tail needs no ℓ¹ cap, or constraints carried
  to much larger T.
