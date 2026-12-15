# prime_ladder — results (2026-12-14)

VERDICT: positive

Every statement of `RH.PrimeLadder` checked here holds, for every prime p ≡ 7 (mod 8) below 200 (twelve primes), and
the Lean literals check. 156 checks, no failure, no stop.

| check | result |
|---|---|
| (a) `|Q| = (p − 1)/2`, `−1 ∉ Q`, `2 ∈ Q`; `|Q ∩ (Q − d)|` over all `d ≠ 0` | all twelve primes; the difference count takes the single value `(p − 3)/4` (1, 5, 7, 11, 17, 19, 25, 31, 37, 41, 47, 49) |
| (b) row weights; `G Gᵀ = 0` | every row has weight `(p + 1)/2` (4, 12, 16, 24, …, 100), divisible by 4; `G Gᵀ = 0` for all twelve |
| (c) dimension; self-dual; `⟨Q + k⟩ + ⟨N + k⟩ = F₂^p` with equal dimensions | dim `(p + 1)/2` (4, 12, 16, 24, 36, 40, 52, 64, 76, 84, 96, 100); self-dual; the two shift codes have rank `(p + 1)/2` each and together span `F₂^p` |
| (d) Construction A, `½ x·y` | rank `p + 1`, integral, even, det 1, for all twelve (ranks 8 to 200) |
| (e) words of weight 2 and 4 | `A₂ = 0` for all; `A₄ = 14` at p = 7, `A₄ = 0` for every p ≥ 23; so `x·x = 4` vectors: 240 at p = 7, `2(p + 1)` after (48, 64, 96, …, 400) |
| (e) minimum distance, weight distribution (p ≤ 47) | p = 7: `d = 4`, `1, 14, 1`; p = 23: `d = 8`, `1, 759, 2576, 759, 1`; p = 31: `d = 8`, `1, 620, 13888, 36518, 13888, 620, 1`; p = 47: `d = 12`, `1, 17296, 535095, 3995376, 7681680, …` (all weights divisible by 4) |
| (f) span of the shifts against the QR code `∏_{i∈Q}(x − αⁱ)` | equal for all twelve, directly or after `x ↦ −x` (which of the two depends on Sage's choice of `α`); Sage's library `QuadraticResidueCode` / `ExtendedQuadraticResidueCode` agree where they run (p = 7, 23, 31, 127, 151) and raise a Sage `TypeError` at the other seven |
| (g) Lean literals | `tau7`, `tau23`, `rho`, ym_gap's `sigma` are permutations; QR(7)^ relabelled by `tau7` spans the Lean `hamGen` code; QR(23)^ relabelled by `tau23` spans the Lean `golayGen` code; `sigma ∘ rho = tau23`; the tree's `qrGenF` (Rung32 formula) spans the code of `extQRGen 31` |
| (h) rank 32: QR(31)^ against `RM(2, 5)` | same weight distribution `1, 620, 13888, 36518, 13888, 620, 1` at `0, 8, …, 32`; `is_permutation_equivalent = False` |
| (i) controls, p < 60, p ≢ 7 (mod 8) | not self-orthogonal at every one (p = 2, 3, 5, 11, 13, 17, 19, 29, 37, 41, 43, 53, 59) |

Read: the general theorem (`qr_evenUnimodular`: self-dual, doubly even, dimension `(p + 1)/2`, Construction A even
unimodular of rank `p + 1`) is confirmed at every p ≡ 7 (mod 8) below 200 by an independent construction, and the
condition p ≡ 7 (mod 8) is needed for the construction as written (every other residue class fails self-orthogonality
already at the rows). The span of the shifts is the quadratic-residue code of the textbooks (up to `x ↦ −x`), which
the Lean cites rather than proves. The prime ladder's rungs at 24 and 32 have only the frame roots `±2eᵢ` (48, 64), as
do all later rungs below 200 (`A₄ = 0`); the rung at 8 has E8's 240. At rank 32 the prime and hole codes share their
weight distribution (so their lattices share a theta series) but are not permutation equivalent: Sage's answer here
agrees with the tree's Lean (`rank32_codes_differ`, `rank32_lattices_not_isometric`, used by `rung32_not_isometric`).
Minimum distances beyond p = 47 were not computed.
