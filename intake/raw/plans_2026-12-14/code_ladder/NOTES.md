# code_ladder: the shtuka's rungs at every dimension 8k, from binary codes (2026-12-14)

Tom, 2026-12-14: "Yes, build both" (the code ladder; "put it all in the tree").

The Lean is in the tree, not here: `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`, module
`Vendor.Whole.Dec14.CodeLadder.CodeLadder`, namespace `RH.CodeLadder`. It imports Mathlib and, from the tree,
`Vendor.Whole.Dec12.OpenaiErh.ConstructionA` (`constrA`, `rowCode`, `constrA_iso`, `gram_even`, `det_isUnit`),
`Vendor.Whole.Dec12.OpenaiErh.ConstructionE8` (`rmCode`, `cA`, `rootB`, `e8Inv`, `gram_rootB`, `constructionA_e8`),
`Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily` (`Shtuka`, `photonCount_compress`, `matterBlock_boost`) and
`Vendor.Whole.Dec14.HorizonHecke.HorizonHecke` (`hecke`, `degree`, `hecke_min`, `hecke_one`). Pin: rh-lean's (Lean
v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.CodeLadder.CodeLadder` (43 s). `Axioms.lean` here prints the axioms of all 135 theorems
into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`. No `sorry`, `axiom`, `native_decide` or
`ofReduceBool`; the finite checks are `decide +kernel`. Not yet imported by `Vendor.lean` (a shared file; the parent
session adds the line).

Every statement and proof is written fresh. The old Duursma file `intake/raw/plans_2026-11-22/hecke_touch/CodesLight.lean`
was read as a reference only; nothing from it is imported or copied. Its Duursma numbers were re-derived in Sage
before they were stated (receipt below), and its proofs were not reused: the circle lemma (`circle_of_hecke`) is
proved from the real and imaginary parts, not from `RH.EsTower`; the Golay root count uses a six-element root set
against degree 5; `Hamming³`'s zero is found on `P` itself, not on its `μ`-reduction.

## Sources

- Thesis Ch 4, `np/thesis_final/04_substrate/chapter.md` l.1034–1044: the Leech lattice in the integral model from the
  extended Golay code `[24, 12, 8]`, 4096 words, weight enumerator `{0:1, 8:759, 12:2576, 16:759, 24:1}`,
  `|Aut(Golay)| = 244823040 = |M₂₄|`. Here: the Golay code, its distribution, its Construction A (the Niemeier lattice
  with roots `A₁²⁴`, rung 24). The Leech lattice itself (with the mod-4/mod-8 twist) is not built.
- Thesis Ch 4 l.1352: `N₋ = 2, 6, 5, 11` across the tower, sum 24, "the Golay code of §12.4.1b". An identification in
  the thesis; not formalised here (the only provable content would be `2 + 6 + 5 + 11 = 24`).
- Construction A, the certified-basis isometry and E8 from `RM(1, 3)`: the tree's `ConstructionA.lean`,
  `ConstructionE8.lean`, `Rung32.lean` (Dec12/OpenaiErh). The shtuka family at every `8k`: `ShtukaFamily.lean`
  (Dec13/ShtukaRungs); `e8_rung_on_genus` (ShtukaRungs.lean) is the `k = 1` class.
- Standard results used as definitions or cited: Construction A (Conway–Sloane Ch 7), Gleason's theorem, the
  Broué–Enguehard theta map, Duursma's zeta polynomial (Duursma 1999, 2001), the MDS weight distribution
  (MacWilliams–Sloane Ch 11 Thm 6).

## Theorems

| Theorem | Statement |
|---|---|
| `dot_self_sub_wt` | `y · y ≡ wt (y mod 2) (mod 4)` for every integer vector |
| `wt_add_mod_four`, `doublyEven_of_rows` | orthogonal words add weights mod 4; pairwise orthogonal generators of weight `≡ 0 (mod 4)` give a doubly-even code |
| `constrA_even_of_doublyEven` | Construction A of a doubly-even code has `4 ∣ y · y` (even in the `½`-form) |
| `rowCode_le_ker`, `finrank_rowCode`, `finrank_ker`, `rowCode_eq_ker` | with `gen genᵀ = 0`, a right inverse `gen R = 1` and `n = 2k`, the code equals its dual (by dimension) |
| `constrA_dual_eq` | then Construction A is its own dual under `½ x · y`: `L^# = L`, unimodular |
| `constrA_index` | `[ℤⁿ : constrA gen] = 2^{n−k}` |
| `even_unimodular_of_code` | **the general criterion**: integral, even, self-dual, index `2^k` |
| `blockGen_mul`, `blockGen_transpose`, `blockGen_one`, `det_blockGen`, … | block-diagonal identities, for any number of blocks |
| `constrA_blockGen_iff`, `dotProduct_blk` | **Construction A of a direct sum is the orthogonal sum of the Construction A's** |
| `rowCode_hamGen`, `constrA_hamGen` | the Hamming code is the tree's `RM(1, 3)`; its Construction A is `cA` (E8, `constructionA_e8`) |
| `constrA_hamPow_iff` | Construction A of `k` Hamming blocks is `E8^k`, block by block |
| `e8Pow_lattice` | **a rung at every `8k`**: for every `k`, isometric to `ℤ^{8k}` with `E₈ ⊕ ⋯ ⊕ E₈`, even, determinant `1`; general `k` |
| `hamPow_even_unimodular` | the criterion at every `k`: self-dual, index `2^{4k}` |
| `rung16` | rung 16: `E8 ⊕ E8`, both blocks in `cA` |
| `maskWord_spanMask`, `wt_maskWord`, `card_filter_maskGen`, `wcount_eq_of_masks` | words counted by bit masks are the words of the matrix code |
| `golay_wcount` | Golay weight distribution `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24`, nothing else (all 4096 words) |
| `golay_card`, `golay_doublyEven`, `golay_minWeight` | 4096 words; doubly even; minimum weight 8 |
| `golay_even_unimodular`, `golay_lattice` | rung 24: even unimodular, by the criterion and by a certified basis (Gram `golayG`, `det = ±1`) |
| `norm4_iff`, `golay_roots` | minimum weight ≥ 5 makes the norm-2 vectors exactly `±2eᵢ`; Golay: exactly 48, `A₁²⁴` |
| `d16_even_unimodular` | the second rung-16 class, `d₁₆⁺`: even unimodular by the criterion |
| `wEnum_eq_sum`, `wEnum_blockGen` | the enumerator from the counts; **the enumerator of a direct sum is the product** |
| `wEnum_ham`, `wEnum_golay` | `W(Hamming) = x⁸ + 14x⁴y⁴ + y⁸`; `W(Golay) = x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`, from the words |
| `wEnum_hamPow`, `wEnum_hamPow_succ` | `W(H^k) = W₈^k`: a Hamming block multiplies by `W₈` |
| `gleason_16`, `gleason_24` | `W(H²) = W(d₁₆⁺) = W₈²`; `W(H³) = W₈³`, `W(Golay) = W₈³ − 42φ₂₄`, `φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴` |
| `binom_eq_choose`, `IsDuursma`, `duursma_unique` | Duursma's polynomial defined by `A = Σ pᵢ M_{n,d+i}` with the formal MDS counts; unique (triangular system) |
| `ham_duursma`, `ham2_duursma`, `golay_duursma`, `ham3_duursma` | the four zeta polynomials, over `5`, `65`, `12597`, `3187041`, certified against the counted weights |
| `circle_iff_line`, `codeRH_line` | at `T = 2^{−s}`, `|T|² = ½ ↔ Re s = ½` |
| `circle_of_hecke` | a root of `2T² − λT + 1` with real `λ`, `λ² ≤ 8`, has `|T|² = ½` |
| `ham_codeRH`, `ham2_codeRH`, `golay_codeRH` | **code RH** for Hamming, Hamming ⊕ Hamming, Golay |
| `golay_hecke_real` | every Golay zero has real `λ = 1/T + 2T ∈ (−14/5, 1)` |
| `not_ham3_codeRH`, `ham3_zero_in_band` | code RH fails for Hamming³ (`E8³`): a zero at `T = 2^{−σ}`, `½ < σ < 1` |
| `code_photon_touch` | the photon `(1 − T)(1 − 2T)` vanishes at `T = 2^{−σ}` iff `|(σ − ½) log 2|` = the rapidity `½ log 2`; Hecke value `3 = hecke 4 1 = 2√2 cosh η` (Hawking–Page, `AdS₅`); coldest hole `2√2` |
| `golay_matter_below_coldest` | Golay's matter `|λ| ≤ 2√2 = hecke 4 (1/√2)` (`hecke_min`) |
| `ham3_mode_in_window` | Hamming³'s real mode has `2√2 < λ < 3`: in the window between the coldest hole and Hawking–Page |
| `eps4_step` | the code step `W(H^{k+1}) = W₈ W(H^k)` beside `photonCount_compress` and `matterBlock_boost` |
| `rung_on_family` | for every member `S : Shtuka k`, `S.G.rank = 8k` and Construction A of `k` Hamming blocks is even unimodular of that rank |

## Proved, cited, identified

Proved: everything in the table, for general `k` where `k` appears (the block-diagonal Gram matrix and its determinant
are general, not `decide`); the finite facts about specific codes (orthogonality, distributions, certificates, Duursma
decompositions) are kernel computations.

Cited, not proved:
- that Construction A of Golay is the Niemeier lattice `N(A₁²⁴)` (the 48-root count is proved), and of `d₁₆⁺` the lattice
  `D₁₆⁺`; that `E8 ⊕ E8` and `D₁₆⁺` are not isometric (not attempted);
- `|Aut(Golay)| = |M₂₄| = 244823040`;
- the theta map `Θ_L(τ) = W_C(θ₃(2τ), θ₂(2τ))`, `Θ_{E8} = E₄`, `φ₂₄ ↦ 16Δ`, `W(Golay) ↦ E₄³ − 672Δ`: checked numerically
  to `q^30` in the receipt, not proved;
- Gleason's theorem (`ℂ[W₈, φ₂₄]` is the ring of enumerators of doubly-even self-dual codes) and its image `ℂ[E₄, Δ]`;
- Duursma's theory: here `IsDuursma` (the MDS decomposition) is the definition, and its uniqueness is proved; the
  equivalence with Duursma's generating-function definition and the functional equation in general are cited (the
  functional equation is checked for the four codes in the receipt).

Identifications (words, not theorems): the code step `× W₈` is the theta step `× E₄`, weight `+4`, read as the `ε⁴`
twist of `RH.ShtukaFamily` that carries rung `8k` to `8(k + 1)` (`eps4_step` only puts the three proved statements side
by side); the code photon `q + 1 = 3` at `q = 2` read as the Hawking–Page point of the `AdS₅` hole (`code_photon_touch`
proves the equalities; the reading is the identification).

Not done: the Leech lattice from Golay with the twist (l.1034, optional). It needs its own membership model (all
`xᵢ ≡ m mod 2`, the `m + 2 mod 4` set a Golay word, `Σ xᵢ ≡ 4m mod 8`) and its own certified-basis isometry; that
is not a variant of `constrA_iso`, so it was left out rather than half done.

## Numerical receipt

`compute/receipts/2026-12-14_code_ladder/` (`RUN.md`, `RESULTS.md`, `log.txt`), script
`compute/sage/code_ladder/code_ladder.py`, run with `sage -python`. VERDICT: positive. It reads the Lean file's
literals and re-derives, in Sage: all five weight distributions, the four Duursma polynomials (Sage's
`zeta_polynomial()`), the MDS decompositions, the zeros (`|T|² = ½` for Hamming, Hamming², Golay; Hamming³'s two real
zeros `T = 0.518699`, `0.963951`, `λ = 2.965299`), the `μ`-reductions and Golay's root brackets, the Construction A
determinants and root counts (240k for `E8^k`, 480 for `d₁₆⁺`, 48 for Golay), the Golay certificate, and the theta map
to `q^30`.

From a session scratchpad, 2026-12-17: `gen_lean.sage` and `d16.sage` generated the Lean certificates of this folder.
