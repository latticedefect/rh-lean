# turyn — results (2026-12-14)

VERDICT: positive

Every check holds (34 of 34, no stop). Golay is Turyn's glue of three copies of `H` with the inversion twist; Leech is
the same glue of three E8s.

## Part 1: codes

| quantity | value |
|---|---|
| `π` = inversion on `F₂[α]/(α³ + α + 1)` on the 8 points by bits | `[0, 1, 5, 6, 7, 2, 3, 4]` = Lean `inv8` |
| `H ∩ π(H)` | `{0, 𝟙}` |
| `H` / `π(H)` as extended cyclic codes (position `αⁱ`, parity at `0`) | `1 + x + x³` / `1 + x² + x³` |
| APN (2-flat form; derivative at most 2-to-1) | yes; yes |
| Walsh spectrum of `π`, rows `u ≠ 0` | `{0, ±4}`, each row 4 nonzero values, Parseval 64 |
| affine maps (`|AGL(3,2)| = 1344`) | all send `H` onto `H`; every Walsh row a single `±8` |
| `π` affine? | no (`π(H) ≠ H`) |
| `T` dimension, weights | 12; `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24`; self-dual |
| `turynSigma` (Golay letter `i` = `T` letter `σ i`) | `[0, 1, 2, 3, 4, 8, 22, 5, 12, 21, 7, 23, 6, 19, 11, 13, 14, 10, 18, 15, 17, 16, 20, 9]` |
| `{w ∘ σ : w ∈ T}` | `= ⟨golayGen⟩`; `T` also permutation-equivalent to Sage's `GolayCode(GF(2))` |
| control, no twist | `1, 42, 591, 2828, 591, 42, 1` at `0, 4, …, 24`: `Hamming³`, 42 words of weight 4 |

The Weil side (cited in the Lean, checked here). With `u·y = Tr(λ_u y)`, the Walsh coefficient of `π` is the Kloosterman
sum `W(u, v) = K(λ_u λ_v)`, `K(a) = Σ_{x ∈ F₈} (−1)^{Tr(x⁻¹ + ax)}`. For the seven curves `E_a : y² + xy = x³ + a` over
`F₈`, `#E_a(F₈) = 8 + K(a)` (Lachaud–Wolfmann): `(#E_a, K(a)) = (8, 0)` three times, `(12, 4)` three times, `(4, −4)` once
(`a = 1`). Hasse, `|#E_a − 9| ≤ 2√8 ≈ 5.66`, holds for all seven; with `4 ∣ K(a)` it forces `K(a) ∈ {−4, 0, 4}`, the
almost-bent spectrum.

## Part 2: lattices

| quantity | value |
|---|---|
| `rootB rootBᵀ` | `2 E₈` (Cartan) |
| `A = had(E8)`, `B = w(A)`, `w = s₀s₁s₃s₅` (rootB coordinates) | similarities of norm 2; `A/2E`, `B/2E` 4-dimensional, meeting in 0 |
| shortest word in simple reflections moving `A` off itself | `(0, 1, 3, 5)`, length 4 |
| Turyn basis `(Aᵢ, 0, Aᵢ)`, `(0, Aᵢ, Aᵢ)`, `(Bᵢ, Bᵢ, Bᵢ)` | dot products divisible by 4; Gram `¼` determinant 1, even |
| adding `(0, 0, 2E8)` to the generators | index 1: the literal `(a + x, b + x, a + b + x)` is already the whole lattice |
| vectors of norm 2 / 4 / 6 | 0 / 196560 / 16773120 |
| Sage's Leech (√8-scaled, from `GolayCode(GF(2))`) | determinant 1, 196560 minimal vectors |
| isometry (`qfisom`, 3.2 s) | `G = Xᵀ G_Leech X`, `det X = ±1` |

Read: the Turyn lattice is the Leech lattice. In the Lean, evenness, `A ∩ B = 2E8`, rank 24, unimodularity and the
absence of roots are proved; that "even unimodular rank 24 without roots" means Leech is Conway's theorem, cited, and this
run gives an explicit isometry. The norm-6 count 16773120 matches the Leech theta series `1 + 196560q² + 16773120q³ + ⋯`.
