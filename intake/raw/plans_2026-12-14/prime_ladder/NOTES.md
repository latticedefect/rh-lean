# prime_ladder: even unimodular lattices from the quadratic residues, at every rank p + 1, p ≡ 7 (mod 8) (2026-12-14)

Tom, 2026-12-14: "Yes, build them" (the prime ladder, the third ladder of even unimodular lattices); "we should have it
just needs to be wired". Standing direction: put it all in the tree.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/PrimeLadder/PrimeLadder.lean`, module
`Vendor.Whole.Dec14.PrimeLadder.PrimeLadder`, namespace `RH.PrimeLadder` (1185 lines). It imports Mathlib,
`Vendor.Whole.Dec14.CodeLadder.CodeLadder`, `Vendor.Whole.Dec14.CodeDescent.CodeDescent` and
`Vendor.Whole.Dec12.OpenaiErh.Isometry32`. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.PrimeLadder.PrimeLadder` (21 s). `Axioms.lean` here prints the axioms of all 109
theorems into `axioms.out`: 108 use `[propext, Classical.choice, Quot.sound]`, `res_surjective` uses
`[propext, Quot.sound]`. No `sorry`, no `axiom`, no `native_decide`, no `ofReduceBool`; the finite checks are
`decide +kernel`. Not yet imported by `Vendor.lean` (a shared file; the parent session adds the line).

Receipt: `compute/receipts/2026-12-14_prime_ladder/` (script `compute/sage/prime_ladder/prime_ladder.py`), see the end.

## Sources

- ym_gap's QR(23) (the sister project, not the thesis): `intake/raw/plans_2026-11-19/ym_gap_codes/YMGap/GolayQR.lean`
  l.46 (`qrSet`), l.49 (`qrSet_eq_squares`), l.54 (`qrShift`), l.58 (`qrCode`), l.62 (`extendFun`), l.66
  (`extendL`), l.78 (`sigma`), l.82 (`sigma_bijective`), l.86 (`phiFun`), l.90 (`phi`), l.93 (`phi_apply`), l.96
  (`extQRCode`); its `NOTES.md` in the same folder. **Ported raw** (definitions, `qrSet_eq_squares`,
  `sigma_bijective`, `phi_apply`, with their docstrings) under `RH.PrimeLadder.YMGap.GolayQR`; the one-line
  `BinWord` abbreviation is written fresh. **Not ported:** `GolayCode.lean` and the five GolayQR theorems that compare
  with it (`shift_mem`, `basis_eq`, `extQRCode_eq_golay`, `golay_eq_extendedQR`, `isExtendedBinaryGolayCode_extQR`,
  with `encodeL`, `range_encodeL`). `GolayCode.lean`'s own docstring says it is a copy of rh-lean
  `intake/raw/thesis_rh/lean_rh_final/SpherePacking/.../CodingTheory/` (thesis-folder Lean, which the rules exclude), so
  it was read only as far as its header and not used. In its place the ported code is wired to the tree's Golay code
  `RH.CodeLadder.golayGen` (`extQRCode_eq_golayGen`).
- The tree (read, used by name): `Vendor/Whole/Dec12/OpenaiErh/ConstructionA.lean` l.30 (`rowCode`), l.37 (`constrA`),
  l.50 (`constrA_even_dot`); `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` l.148 (`doublyEven_of_rows`), l.174
  (`constrA_even_of_doublyEven`), l.185 (`rowCode_le_ker`), l.199 (`finrank_rowCode`), l.237 (`constrA_dual_eq`, whose
  proof is reused with self-duality as the hypothesis), l.283 (`constrA_index`, likewise), l.303
  (`even_unimodular_of_code`), l.429 (`hamGen`), l.479 (`constrA_hamGen`), l.537 (`hamPow_even_unimodular`), l.663
  (`golayGen`), l.735 (`golay_R`), l.764 (`golay_minWeight`), l.983 (`golay_roots`), l.1685 (`rung_on_family`);
  `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean` l.341 (`rm_middle_even_unimodular`), l.1108 (`units_tower`),
  l.1123 (`roots_count`), l.1303 (`ham_minWeight`), l.2026 (`constrA_monGen_two_five`), l.2032
  (`constrA_monGen_one_three`); `Vendor/Whole/Dec12/OpenaiErh/Rung32.lean` l.45 (`qrGenF`), l.487 (`qr_lattice`);
  `Isometry32.lean` l.151 (`qr_no_weight4`), l.244 (`rank32_lattices_not_isometric`); `Split32.lean` l.25 (`wtF`),
  l.311 (`rank32_codes_differ`).
- Mathlib: `ZMod.exists_sq_eq_neg_one_iff` (`NumberTheory/LegendreSymbol/Basic.lean` l.285), `ZMod.exists_sq_eq_two_iff`
  (`QuadraticReciprocity.lean` l.74), `quadraticChar_one_iff_isSquare`, `quadraticChar_dichotomy`
  (`QuadraticChar/Basic.lean` l.134, l.149), `Matrix.rank_eq_finrank_span_row` (`LinearAlgebra/Matrix/Rank.lean`
  l.569).
- The classical proof (MacWilliams–Sloane Ch. 16; Conway–Sloane Ch. 7) is followed in outline; the dimension argument
  (the square and nonsquare codes fill `F₂^p` and have equal dimension) is the elementary one, with no cyclotomic
  polynomials. The relabellings `tau7`, `tau23`, `rho` were found by Sage (`is_permutation_equivalent`) and are checked
  by the kernel.

## Theorems

§1. Self-dual codes without a basis (general `k`, `n`).

| Theorem | Statement |
|---|---|
| `rank_eq_finrank_rowCode`, `finrank_ker_eq` | `rank gen = dim C`; the dual `{v : gen v = 0}` has dimension `n − dim C` |
| `two_mul_finrank_le`, `rowCode_eq_ker_of_finrank` | a self-orthogonal code has `2 dim C ≤ n`; at `2 dim C = n` it is self-dual |
| `constrA_dual_eq_of_selfDual`, `constrA_index_eq` | self-dual code ⇒ Construction A is its own dual under `½ x·y`; `[ℤⁿ : constrA] = 2^{n − dim C}` |
| `EvenUnimodular` (def), `evenUnimodular_of_finrank`, `evenUnimodular_of_code` | the predicate (integral, even, own dual); the criterion from orthogonal rows of weight `≡ 0 (4)` and `2 dim C = n`, index `2^{dim C}` |
| `row_mem`, `rowCode_mul_le`, `rowCode_of_map` | rows are words; `⟨A g⟩ ≤ ⟨g⟩`; the code of `f(rows)` is `f(code)` |

§2. Squares and the difference set (every prime `p`; the conditions are in the statements).

| Theorem | Statement |
|---|---|
| `res_injective`, `res_surjective`, `sum_res` | `Fin p ≃ ZMod p` by `j ↦ j mod p` |
| `mem_qr`, `mem_nqr`, `zero_notMem_qr`, `zero_notMem_nqr` | `qr p` (image of `x ↦ x²` on `x ≠ 0`) is the set of nonzero squares |
| `isSquare_mul_iff` | for `u, x ≠ 0`: `ux` square ⇔ (`u` square ⇔ `x` square) (Legendre multiplicativity) |
| `neg_one_not_square` | `p ≡ 3 (4)` ⇒ `−1` not a square |
| `two_isSquare`, `two_mul_mem_qr_iff` | `p ≡ 7 (8)` ⇒ `2` a square, `2Q = Q` |
| `mul_mem_qr_iff`, `neg_mem_qr_iff`, `neg_mem_nqr_iff` | squares are stable under squares; for `p ≡ 3 (4)` negation swaps `Q` and `N` |
| `card_qr` | `p ≡ 3 (4)` ⇒ `2 |Q| = p − 1` |
| `diffCount_zero`, `diffCount_mul`, `diffCount_neg`, `diffCount_eq_one`, `sum_diffCount` | `λ(d) = |Q ∩ (Q − d)|`: `λ(0) = |Q|`, `λ(qd) = λ(d)` for `q ∈ Q`, `λ(−d) = λ(d)`, constant on `d ≠ 0` for `p ≡ 3 (4)`, `Σ_d λ(d) = |Q|²` |
| `four_mul_diffCount` | **Paley difference set**: `p ≡ 3 (4)`, `d ≠ 0` ⇒ `4 λ(d) = p − 3` |

§3. The extended QR code, for every prime `p ≡ 7 (mod 8)`.

| Theorem | Statement |
|---|---|
| `parExt_castSucc`, `parExt_last`, `parExt_injective`, `dot_parExt`, `wt_parExt`, `sum_eq_wt`, `cast_odd` | the parity extension: letters, last digit, injective, `û·v̂ = u·v + (Σu)(Σv)`, weight |
| `card_res`, `card_sub_mem`, `card_sub_mem'`, `ind_ne_zero_iff`, `wt_ind`, `sum_ind`, `dot_ind` | indicators of translates: weight `|S|`, `1_{S+a}·1_{T+b} = |S ∩ (T − (a − b))| mod 2` |
| `card_qr_odd`, `diffCount_odd` | `|Q|` and `(p − 3)/4` are odd |
| `wt_extQRGen`, `extQRGen_rows` | each row has weight `(p + 1)/2`, divisible by 4 |
| `extQRGen_orth` | the rows are pairwise orthogonal (and self-orthogonal) |
| `qr_doublyEven` | every word has weight divisible by 4 |
| `res_negP`, `negP_surjective`, `ind_qr_negP`, `finrank_nqr_le` | `j ↦ −j` sends `1_{Q+a}` to `1_{N−a}`; `dim ⟨N + k⟩ ≤ dim ⟨Q + k⟩` |
| `ind_mem`, `sum_shifts`, `single_eq`, `sup_eq_top` | `Σ_k 1_{Q+k} = 𝟙`; `e_k = 1_{Q+k} + 1_{N+k} + 𝟙`; `⟨Q + k⟩ + ⟨N + k⟩ = F₂^p` |
| `rowCode_extQRGen`, `qr_finrank` | the code is the parity extension of the shift code; **`2 dim = p + 1`** |
| `qr_selfDual` | the extended QR code equals its dual |
| **`qr_evenUnimodular`** | **for every prime `p ≡ 7 (8)`, Construction A is even unimodular of rank `p + 1`, index `2^{(p+1)/2}`** |

§4. Coordinate permutations (general).

| Theorem | Statement |
|---|---|
| `map_funLeft_eq` | a relabelling carrying a code into one of the same dimension carries it onto it |
| `constrA_perm`, `dot_comp_equiv` | it carries Construction A onto Construction A (`y ↦ y ∘ e`), keeping the dot product |
| `ncard_norm_perm`, `wt_comp_equiv`, `minWeight_perm` | it keeps the number of lattice vectors of each norm, the weight, a minimum-weight bound |

§5. The first rungs, wired to the tree.

| Theorem | Statement |
|---|---|
| `qr_seven`, `tau7_bijective`, `qr7_rows` | `Q = {1, 2, 4}` mod 7; `tau7 = [0,1,2,5,3,7,4,6]` is a bijection; each relabelled row is a Hamming word (kernel) |
| **`qr7_eq_ham`**, `qr7_lattice_e8` | QR(7)^ relabelled by `tau7` **is** `⟨hamGen⟩`; its lattice is the tree's E8 `cA` after `tau7` |
| `qr7_roots`, `qr7_minWeight` | 240 vectors with `y·y = 4`; minimum weight 4 |
| `YMGap.GolayQR.qrSet_eq_squares`, `sigma_bijective`, `phi_apply` | ported raw from ym_gap |
| `qrSet_eq_qr`, `qrShift_eq`, `extendL_eq`, `qrCode_eq` | the port is the general construction at `p = 23` |
| `tau23_bijective`, `rho_bijective`, `sigma_comp_rho`, `qr23_rows` | `tau23 = sigma ∘ rho`, bijections; each relabelled row is a Golay word (kernel) |
| **`qr23_eq_golay`**, **`extQRCode_eq_golayGen`** | QR(23)^ relabelled by `tau23` is `⟨golayGen⟩`; ym_gap's `extQRCode`, relabelled by `rho`, is `⟨golayGen⟩` |
| `qr23_lattice_golay`, `qr23_roots`, `qr23_minWeight` | its lattice is the tree's Golay lattice after `tau23`; 48 roots (`A₁²⁴`); minimum weight 8 |
| `rung32_two_ways` | QR(31)^ and `RM(2, 5)`: both even unimodular of rank 32, index `2^16` |
| `qrGenF_rows`, `extQRGen31_rows`, **`qr31_eq_qrGenF`**, `constrA_qr31` | the general code at `p = 31` is the tree's `Rung32` code `qrGenF`, on the nose |
| `qr31_lattice`, `qr31_minWeight`, `qr31_roots` | so: the tree's certified basis (Gram `qrG`, det `±1`); minimum weight 8; exactly 64 roots `±2eᵢ` |
| **`rung32_not_isometric`** | Construction A of `RM(2, 5)` and of QR(31)^ are **not isometric** (the tree's `rank32_lattices_not_isometric`) |
| `rung48` | `p = 47`: even unimodular of rank 48, index `2^24` |

§6. The three ladders.

| Theorem | Statement |
|---|---|
| **`three_ladders`** | blocks: `∀ k`, `hamPow k` even unimodular, rank `8k`, index `2^{4k}`, every shtuka-family member at rung `k` has rank `8k`; holes: `∀ r ≥ 1`, `RM(r, 2r+1)` even unimodular, rank `2^{2r+1}`, index `2^{4^r}`; primes: `∀ p` prime `≡ 7 (8)`, QR(p)^ even unimodular, rank `p + 1`, index `2^{(p+1)/2}`; at rank 8 all three are E8 |
| `ladders_meet` | rank 8: 240 roots; rank 24: QR(23)^ lattice = Golay lattice, 48 roots; rank 32: both even unimodular, both 64 roots, not isometric |

## What is proved, for every p and for specific p

Proved **for every prime `p ≡ 7 (mod 8)`** (no case check): `−1` not a square and `2` a square; `|Q| = (p − 1)/2`; the
difference count `(p − 3)/4` (for `p ≡ 3 (mod 4)`); each generator of weight `(p + 1)/2 ≡ 0 (mod 4)`; pairwise
orthogonal generators; doubly even; dimension exactly `(p + 1)/2`; self-dual; Construction A even unimodular of rank
`p + 1` and index `2^{(p+1)/2}` (`qr_evenUnimodular`); and the three-ladder theorem.

Proved **only for specific `p`** (kernel computation plus the tree's theorems):
- `p = 7`: equal to the tree's Hamming code after `tau7`; lattice = E8 after `tau7`; 240 roots; minimum weight 4.
- `p = 23`: equal to the tree's Golay code after `tau23` (and ym_gap's `extQRCode` after `rho`); lattice = the tree's
  Golay lattice after `tau23`; 48 roots; minimum weight 8.
- `p = 31`: equal to the tree's `qrGenF`; certified basis; minimum weight 8 (from the tree's `2^16`-word kernel count);
  64 roots; not isometric to Construction A of `RM(2, 5)`.
- `p = 47`: only the instance of the general theorem (rank 48). Its minimum weight 12 is in the receipt, not in Lean.
- Ties use relabellings found by Sage and checked by the kernel: `tau7 = [0,1,2,5,3,7,4,6]`, `tau23`, `rho`
  (`sigma ∘ rho = tau23`); at `p = 31` no relabelling is needed.

The role of "2 is a square": the self-duality proof does not use it. It is what makes `Q` closed under doubling
(`two_mul_mem_qr_iff`), so that `Σ_{r∈Q} xʳ` is an idempotent and the span of the shifts is a cyclic QR code in the
usual sense; that identification is cited (and checked in Sage), not proved.

## Cited, not proved; identifications

- That the span of the shifts is the QR code defined by the generator polynomial `∏_{i∈Q}(x − αⁱ)` (Sage, in the
  receipt: equal after `x ↦ −x`), and its idempotent.
- The minimum distance of QR(p)^ for general `p` (the square-root bound), and for `p ≥ 47` in Lean.
- `Aut(QR(p)^) ⊇ PSL₂(p)`; that Construction A of QR(23)^ is the Niemeier lattice `N(A₁²⁴)` by name (the 48 roots are
  proved); the root count of `E8³` at rank 24 (so the block rung and the prime rung at 24 are not compared in Lean).
- That the two rank-32 codes have the same weight enumerator (Gleason's theorem with `d = 8`; computed in the receipt);
  not proved in Lean. Their lattices are proved non-isometric (above), so they are distinguished.

## Not done

- No ladder of the Leech lattice. Nothing beyond `p = 47` is computed in Lean; the general theorem covers every `p`.
- `Vendor.lean` does not import the module yet (shared file).

## Numerical receipt

`compute/receipts/2026-12-14_prime_ladder/` (`RUN.md`, `RESULTS.md`, `log.txt`), script
`compute/sage/prime_ladder/prime_ladder.py`, run with `sage -python`. **VERDICT: positive** (156 checks, no failure). For every prime p ≡ 7 (mod 8) below 200
(7, 23, 31, 47, 71, 79, 103, 127, 151, 167, 191, 199), built independently as `extQRGen p`: the difference count is the
single value `(p − 3)/4`; rows of weight `(p + 1)/2`, `G Gᵀ = 0`; dimension `(p + 1)/2`, self-dual; the square and
nonsquare shift codes fill `F₂^p`; Construction A integral, even, det 1 at ranks 8 to 200; `A₄ = 14` at 7 and `0` for
every `p ≥ 23` (so `2(p + 1)` roots); `d = 4, 8, 8, 12` and full weight distributions at `p = 7, 23, 31, 47` (beyond 47
not computed). The span of the shifts equals the QR code `∏_{i∈Q}(x − αⁱ)` up to `x ↦ −x` at all twelve. The Lean
literals `tau7`, `tau23`, `rho`, `sigma` and the tree's `qrGenF` check. At rank 32, QR(31)^ and `RM(2, 5)` have the
same weight distribution and Sage finds them not permutation equivalent (agreeing with the tree's
`rank32_codes_differ`). Controls (every prime below 60 not ≡ 7 mod 8) are not self-orthogonal. Two runs: the first
stopped on a `TypeError` inside Sage's own `codes.QuadraticResidueCode(47, GF(2))`; the second builds the QR code from
its generator polynomial (RUN.md).
