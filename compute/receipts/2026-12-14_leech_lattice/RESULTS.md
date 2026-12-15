# leech_lattice — results (2026-12-14)

VERDICT: positive

Every part of the hypothesis holds, and each Lean statement it supports is now proved in
`Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean` (`RH.LeechLattice`), so the receipt is a cross-check, not the proof.

| quantity | value | Lean |
|---|---|---|
| `det M` | `2³⁶` | (port: `leechGeneratorMatrixInt_detR`) |
| `G = M Mᵀ / 8` | integral, symmetric, positive definite | `leech_gram` |
| `det G` | `1` | `leech_gram_inv` (integral inverse) |
| even | all diagonal entries even | `leech_gram_U`, `leech_even_unimodular` |
| nonzero vectors of norm ≤ 2 | 0 | `leech_no_roots` |
| minimum norm | 4 | `leech_min_norm` |
| vectors of norm 4 | 196560 (98280 pairs) | `leech_shell_two`, `leechMin_ncard` |
| by shape in `√8 Λ` | `(∓3, ±1²³)`: 98304; `(±2⁸, 0¹⁶)`: 97152; `(±4², 0²²)`: 1104 | `oddVec`, `octVec`, `fourVec` |
| Sage's own Leech lattice (Conway's construction from `codes.GolayCode(GF(2))`) | det 1, even, 196560 vectors of norm 4; PARI `qfisom` finds an isometry with `G` (3 s) | cited, not in Lean |
| code `x/2 mod 2` of the all-even vectors | `[24, 12, 8]`, weights `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24` | `leechCode_eq`, `golayLeech_wcount`, `leechCode_isGolay` |
| permutation equivalent to `rowCode golayGen` | yes, `σ = [0, 1, 2, 3, 4, 7, 12, 10, 5, 23, 17, 14, 8, 15, 16, 19, 11, 6, 9, 22, 13, 18, 20, 21]` (`golayLeech i j = golayGen i (σ j)`) | `golayLeech_eq` (`decide +kernel`) |
| `N = 8 M⁻¹` | integral, `M N = N M = 8 I`, entries ≤ 13 | `leechM_mul_N`, `leechN_mul_M` |
| `N = P A + 4K`, `P = N B + 4K'` (`P = [2 G'ᵀ ∣ 𝟙]`) | integer certificates exist (entries ≤ 13) | `leechN_eq`, `leechP_eq` |
| random control of `2y ∈ √8Λ ⟺ y mod 2 ∈ C' ∧ 4 ∣ Σy` | 22000 of 22000 agree | `two_smul_mem_leechInt_iff` |

Read: the integer generator matrix of the Sphere-Packing corpus gives an even unimodular lattice of rank 24 with no roots
and 196560 minimal vectors, isometric to a Leech lattice built in Sage from Sage's own Golay code. Its even part is twice
the index-2 sublattice `{y ∈ constrA(golayGen ∘ σ) : Σ y ≡ 0 mod 4}` of Construction A of the tree's Golay code; the
same permutation `σ` carries the tree's `golayGen` to the code read off the even vectors.
