# turyn: Golay from three copies of OpenAI's tensor and one twist; Leech from three E8s (2026-12-14)

Tom, 2026-12-14: "are we sure the golay codes isn't openAI tensors just arranged that way", then "Yes, build it"
("put it all in the tree").

The Lean is in the tree, not here: `Vendor/Whole/Dec14/Turyn/Turyn.lean`, module `Vendor.Whole.Dec14.Turyn.Turyn`,
namespace `RH.Turyn`, 1268 lines. It imports Mathlib and `Vendor.Whole.Dec14.PrimeLadder.PrimeLadder` (which brings
`RH.CodeLadder`, `RH.CodeDescent` and OpenAI's `CodeTensor` / `ConstructionE8` / `ConstructionA`). It does not import
`RH.LeechLattice`, `DeltaStep` or `Jitterbug`. It is not yet in `Vendor.lean` (shared file; the parent session adds it).
Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.Turyn.Turyn`. `Axioms.lean`
here prints the axioms of all 125 theorems into `axioms.out`: 119 depend on exactly `[propext, Classical.choice,
Quot.sound]`, six on a subset (`[propext]` or `[propext, Quot.sound]`: `inv8_zero`, `inv8_inv8`, `invPerm_apply`,
`expPt_zero`, `expPt_logPt`, `cubeIdx_cubeOf`). No `sorry`, no `native_decide`, no axiom; the finite checks are
`decide +kernel`, as the tree's Golay count.

Receipt: `compute/receipts/2026-12-14_turyn/` (script `compute/sage/turyn/turyn.py`), VERDICT positive, 34 of 34 checks.

## The answer

The extended Hamming code is OpenAI's tensor: `H = rmCode`, whose words are the rows of the rung-3 code tensor
`code ℚ 3 = tpow (hole ℚ) 3`. **Golay is not a tensor power, and not "OpenAI's tensors just arranged": it is three copies
of the tensor's code glued by Turyn's map `(a, b, x) ↦ (a + x, b + x, a + b + x)`, with the third copy relabelled by a
twist that lies outside the tensor's symmetry group.** The twist is field inversion `x ↦ x⁻¹` on `F₈`. The tensors give
`H` and its symmetries (the affine maps of the cube, which take a character of the tensor to a character); they do not
give the twist. The twist is almost bent: its Walsh spectrum sits at square-root size, `4 = √2·√8`, against the tensor's
single peak `8`. Without it the same glue gives `Hamming³` (the block rung, `E8³`), with 42 words of weight 4; the twist
is exactly what kills weight 4. The same glue on lattices, three copies of E8 with the second "copy of `√2 E8`" moved by
four reflections, gives an even unimodular rank-24 lattice without roots: Leech.

## Sources (file and line)

- OpenAI's tensor: `Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean` l.43 `code_eq_tpow`, l.81 `sum_code_mul`, l.130
  `price_walsh_two_adic`; `Vendor/Whole/Dec12/OpenaiErh/ConstructionE8.lean` l.33 `rmWord`, l.45 `rmCode`, l.51 `cA`,
  l.110 `even_dot`, l.120 `gram_phi`, l.144 `phi_surjective`, l.160 `constructionA_e8`, l.180 `code_row_word`;
  `ConstructionA.lean` (`rowCode`, `gram_even`, `det_isUnit`).
- Codes: `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` l.429 `hamGen`, l.463 `e8_U`, l.467 `rowCode_hamGen`, l.484
  `hamPow`, l.663 `golayGen`, l.748 `golay_wcount`, l.1141 `ham3_wcount`, and the mask counting (`maskGen`,
  `wcount_eq_of_masks`, `forall_wt_of_masks`) and the self-dual criterion (`rowCode_eq_ker`, `doublyEven_of_rows`).
- `Vendor/Whole/Dec14/PrimeLadder/PrimeLadder.lean` l.218 `rowCode_of_map`, l.745 `map_funLeft_eq`, l.994
  `extQRCode_eq_golayGen`.
- `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean` l.801 `lam_three`, l.1068 `lam_norm_ge` (E8's minimum).
- Turyn 1967 (via MacWilliams–Sloane Ch. 18 §7.4) for the code construction; Lepowsky–Meurman 1982 / Tits 1980 (via
  Conway–Sloane, *Sphere Packings, Lattices and Groups*) for the lattice version; Lachaud–Wolfmann 1990 for
  `#E_a = q + K(a)`. The normalization of the lattice version was checked in Sage (below), not taken from the books.

## Theorem table

| Theorem | Statement |
|---|---|
| `vecOf_ofVec`, `ofVec_vecOf` | the 8 points are `F₂³` by their bits |
| `alpha_cubed` | `α³ = α + 1` in the multiplication `pmul`: the field is `F₂[α]/(α³ + α + 1)` |
| `inv8_mul`, `inv8_zero`, `inv8_inv8`, `invPerm_apply` | the twist `inv8 = ![0,1,5,6,7,2,3,4]` is field inversion, `0 ↦ 0`, an involution |
| `rowCode_hamPi` | the rows of `hamGen` read through `π` generate `π(H)` |
| `expPt_zero`, `expPt_succ`, `expPt_logPt` | `expPt i = αⁱ`; `logPt` is its inverse on nonzero points |
| `cyc_H_eq`, `H_cyc_eq`, `cyc_piH_eq`, `piH_cyc_eq` | change-of-basis certificates between `hamGen`/`hamPi` and the cyclic generators |
| `rmCode_eq_cyc` | `H` is the extended cyclic code of `1 + x + x³` (positions `αⁱ`, parity at `0`) |
| `piH_eq_cyc` | `π(H)` is the extended cyclic code of the reversed polynomial `1 + x² + x³` |
| `inv8_apn` | `π` is APN: the four values on any 2-flat never sum to 0 |
| `inv8_two_to_one` | `π` is APN: `x ↦ π(x + a) + π(x)` is at most 2-to-1 for `a ≠ 0` |
| `rmWord_flat`, `flat_rmWord` | the supports of the nonconstant words of `H` are exactly the affine 2-flats |
| `flat_sum`, `flat_of_sum` | a 2-flat sums to 0; four points summing to 0 form a 2-flat |
| `rmWord_supp_sum`, `flat_distinct` | every word's support sums to 0; a 2-flat's four points are distinct |
| `inter_of_apn` | **for any APN permutation `π` of the cube, `H ∩ π(H) ⊆ {0, 𝟙}`** |
| `inter_H_piH`, `one_mem_H`, `one_mem_piH` | `H ∩ π(H) = {0, 𝟙}` for the inversion twist |
| `rmWord_eq_dot`, `rmWord_affPt` | an affine relabelling `x ↦ Ax + c` sends the word of `(a, b)` to that of `(aA, a·c + b)` |
| `affine_le`, `affine_eq` | the affine maps of the cube send `H` into, and (A invertible) onto, `H` |
| `piWord_mem`, `piWord_ne`, `piH_ne_H` | `π(H) ≠ H` |
| `inv8_not_affine` | `π` is not affine: not in `AGL(3, 2)`, not one of the tensor's relabellings |
| `cubeIdx_cubeOf`, `cubeOf_cubeIdx` | the 8 points are OpenAI's cube `Cube 3` |
| `walsh_twistRow` | OpenAI's `walsh` of a relabelled row of `code ℚ 3` is the Walsh coefficient `walshZ` |
| `twistRow_affine`, `walsh_affine` | **an affine relabelling of a row is `±` a row; its code transform is `±8` at one point, 0 elsewhere** (OpenAI's `sum_code_mul`) |
| `walshZ_inv8`, `walsh_inv8` | **the twist's code transform takes only the values `0, ±4` (almost bent)** |
| `walshZ_inv8_parseval` | each twisted row has energy 64 on exactly four points |
| `twist_two_adic` | the twist's Walsh values: all divisible by `2²`, not all by `2³` |
| `affine_two_adic` | an affine map's Walsh values: all divisible by `2³` |
| `glue3_apply`, `blk_glue3`, `glue3_add`, `glue3_smul`, `glue3_zero`, `glue3_neg` | three blocks glued into length 24 (the tree's `blockEquiv` layout) |
| `turynL_apply`, `map_rowCode_le` | Turyn's map; images of generators bound the image of a code |
| `turynCode_eq` | Turyn's code of `⟨g⟩, ⟨g'⟩` is the code of the 12 rows `(gᵢ,0,gᵢ)`, `(0,gᵢ,gᵢ)`, `(g'ᵢ,g'ᵢ,g'ᵢ)` |
| `turyn_eq_rowCode`, `turynGen_eq`, `turyn_orth`, `turyn_R`, `turyn_rows` | `T` = code of `turynGen`; masks, orthogonality, right inverse, rows of weight `≡ 0 mod 4` |
| `turyn_finrank`, `turyn_card` | `T` has dimension 12, 4096 words |
| `turyn_selfDual`, `turyn_doublyEven` | `T` is self-dual and doubly even |
| `turyn_support`, `turyn_counts`, `turyn_wcount` | weights `1, 759, 2576, 759, 1` at `0, 8, 12, 16, 24` (kernel count of all 4096 words) |
| `turyn_minWeight` | `T` has minimum weight 8 |
| `turynSigma_bijective`, `turyn_rows_golay` | the Sage permutation and the row-by-row check |
| `turyn_eq_golay` | **`{w ∘ σ : w ∈ T} = ⟨golayGen⟩`: `T` is the tree's Golay code** |
| `turyn_eq_QR` | `T` relabelled is QR(23) extended (via `extQRCode_eq_golayGen`) |
| `turyn0_eq_rowCode`, `turyn0Gen_eq`, `ham3_turyn0`, `turyn0_ham3` | the untwisted control and its certificates |
| `turyn0_wcount_four`, `turyn0_weight_four` | **without the twist: 42 words of weight 4** |
| `turyn0_eq_ham3` | the untwisted glue is `Hamming³` (`hamPow 3`) |
| `sRefl_isometry`, `sRefl_sq`, `sRefl_root` | `sᵢ` is the reflection of E8 in the simple root `rootB i` |
| `KB_eq` | the twisted doubling is the doubling followed by `w = s₅s₃s₁s₀` |
| `had_mat`, `KA_sim`, `KB_sim`, `KA_sq`, `cert_A`, `cert_B` | certificates: `had` in rootB coordinates, similarities of norm 2, `had² = 2`, the `A ∩ B` certificate |
| `mem_latA`, `mem_latB`, `had_phi` | membership in `A`, `B` by rootB coordinates |
| `latA_eq_had` | `A = had(cA)`, the Hadamard doubling of the tree's E8 |
| `mem_latB_iff` | `B = w(A)` |
| `e8_min`, `e8_four_dvd` | E8 (`cA`): `y·y ≥ 4` for `y ≠ 0`, `4 ∣ y·y` |
| `dot_sim`, `sim_props`, `latA_props`, `latB_props` | `A`, `B` are `√2 E8`: dot products doubled, `8 ∣ a·a`, `a·a ≥ 8` |
| `latA_le`, `latB_le`, `two_mem_latA` | `2E8 ⊆ A, B ⊆ E8` |
| `latA_inf_latB` | **`A ∩ B = 2E8`** |
| `dot_glue3`, `dot_add_self`, `dot_self_nonneg`, `two_smul_dot` | dot-product bookkeeping |
| `leechT_even` | **`Λ` is even: `8 ∣ u·u`** (structural) |
| `blocks_min`, `leechT_min` | **`Λ` has no roots: `u·u ≥ 16` (¼-norm ≥ 4) for `u ≠ 0`** (structural) |
| `leechT_no_roots` | no `u ∈ Λ` with `¼ u·u = 2` |
| `map_vecMul`, `turynZL_decomp`, `vecMul_leechB`, `mem_leechT_iff` | `Λ` is the span of the 24-row Turyn basis `leechB` |
| `leech_gram`, `leech_inv`, `leech_U` | `leechB leechBᵀ = 4 leechG`, `leechG` invertible over `ℤ`, `leechG = U + Uᵀ` |
| `iso_of_span` | a lattice spanned by a basis with invertible Gram is isometric to `ℤⁿ` with it |
| `leechT_lattice` | **`Λ` with `¼ u·u'` is isometric to `ℤ²⁴` with an even form of determinant `±1`: even unimodular, rank 24** |
| `leechT_integral` | `4 ∣ u·u'` on `Λ` |
| `golay_from_tensor` | **the one statement of Part 1** (below) |
| `leech_from_three_E8` | **the one statement of Part 2** |

`golay_from_tensor`: the rung-3 code tensor is OpenAI's `tpow` of the hole and its rows are `H`; the affine maps fix `H`;
`π = x⁻¹` is not affine and `π(H) ≠ H`; `π` is APN and `H ∩ π(H) = {0, 𝟙}`; the code transform of every twisted row is
in `{0, ±4}`; Turyn's code of `H, π(H)` relabelled by `turynSigma` is `⟨golayGen⟩`, of dimension 12 and minimum weight 8;
untwisted it is `Hamming³` with 42 words of weight 4.

## What is proved, and what is cited or only an identification

Proved in Lean (kernel `decide` for the finite checks, structural otherwise):
- Everything in the table. In particular the general implication APN ⇒ `H ∩ π(H) = {0, 𝟙}` for every permutation of the
  cube, the minimum weight 8 of `T` by counting all 4096 words, `T = Golay` under an explicit permutation, the control's
  42 words of weight 4, and for `Λ`: evenness, `A ∩ B = 2E8`, rank 24, unimodularity (Gram determinant `±1` via an
  integral inverse) and the absence of roots. Evenness and no-roots are proved from the structure (E8's minimum 2 and
  evenness, `√2 E8` doubled norms, `A ∩ B = 2E8`), not by enumerating vectors.
- The 2-adic statement in plain integers: the cube's own relabellings have Walsh coefficients divisible by `2³` (one
  character, the full `n log 2 = 3 log 2` of OpenAI's `price_walsh_two_adic`); the twist's by `2²` only (valuation
  exactly `2 = (3 + 1)/2`). Reading in OpenAI's price language: on a single twisted row the code transform realises a
  2-adic drop of `2 log 2` where an affine row realises the full `3 log 2`. That reading (the word "price") is an
  identification; the divisibility facts are the theorems.

Cited, not proved here (checked in the receipt):
- **Conway's theorem**: an even unimodular lattice of rank 24 without roots is the Leech lattice. The Lean proves the
  hypotheses; the receipt counts 196560 minimal vectors and 16773120 of norm 6, and gives an explicit isometry (PARI
  `qfisom`) with the Leech lattice built from Sage's own Golay code.
- **The Weil side.** The twist's Walsh coefficients are Kloosterman sums over `F₈`: `W(u, v) = K(λ_u λ_v)`,
  `K(a) = Σ_x (−1)^{Tr(x⁻¹ + ax)}` (receipt). For `E_a : y² + xy = x³ + a`, `#E_a(F₈) = 8 + K(a)` (Lachaud–Wolfmann;
  receipt for all seven `a`). Square-root cancellation `|K(a) − 1| ≤ 2√8` is Hasse's bound, RH for these elliptic curves.
  The tree's tie is `WeilConjectures.hasse_elliptic_curve`
  (`Vendor/P2M/Theorems/Thm_WeilConjectures_hasse_elliptic_curve.lean` l.11, `.olean` built): for an elliptic
  `E / k`, `k` finite of characteristic `p`, `#E(k_m) = 1 − αᵐ − βᵐ + qᵐ` with `|α| = |β| = √q`. At `k = F₈`, `m = 1`,
  `E = E_a` it gives `|#E_a − 9| ≤ 2√8`; with `4 ∣ K(a)` (proved here for the inversion only, `twist_two_adic`) that
  forces `K(a) ∈ {−4, 0, 4}`, the almost-bent spectrum. **Not linked in Lean**: the link needs `F₈` as a Mathlib field
  (`GaloisField 2 3`), the curves `E_a` as `WeierstrassCurve`s with `IsElliptic`, and a point count `Nat.card` of their
  `Affine.Point` equal to `8 + K(a)`; none of that is cheap, so the Walsh spectrum is proved by `decide` instead. The
  general-genus versions (`AlgebraicCurve.exists_LPolynomial_of_finite`, `WeilConjectures.weil_conjectures_curves`) are
  not needed for genus 1; `WeilStepanov.weil_stepanov` assumes odd `q` and does not apply to `F₈`.
- The claim **"Golay = three copies of OpenAI's tensor glued by one almost-bent twist whose Walsh spectrum sits at
  square-root size"**: every piece is a theorem (`golay_from_tensor`, `walsh_inv8`, `walsh_affine`), except "square-root
  size is Weil's bound", which is the cited identification above.
- `|Aut(Golay)| = |M₂₄|`, and that the twist group generated with `AGL(3, 2)` is related to `M₂₄`: not touched.

Identifications and choices, not theorems:
- The lattice twist is not the binary twist. `B = w(A)` with `w = s₅s₃s₁s₀` (four simple reflections of E8 in rootB
  coordinates) was found by a breadth-first search in Sage as the shortest word in simple reflections that moves `A` off
  itself mod 2; it is not derived from `x ↦ x⁻¹`. Signed coordinate permutations alone never work (searched: all 30
  doublings `(1 + J)E8` with `J` a signed fixed-point-free involution in `AGL(3, 2)`, and all 7 × 256 signed Hadamard
  pairings; no complementary pair). The classical choice is `A = αE8`, `B = ᾱE8` with `α = (1 + √−7)/2`; not built.
- Normalization: with E8 as `cA` (roots of dot square 4), `A, B ≅ √2 E8` inside `E8` with `A ∩ B = 2E8`, and the form on
  `Λ ⊆ ℤ²⁴` is `¼ u·u'`. The literal formula `{(a + x, b + x, a + b + x)}` needs no correction: Sage found that adding
  `(0, 0, 2E8)` changes nothing (index 1), and the 24 rows `(Aᵢ, 0, Aᵢ)`, `(0, Aᵢ, Aᵢ)`, `(Bᵢ, Bᵢ, Bᵢ)` are already a
  basis (Gram determinant 1).
- `H` is taken as `rmCode` (OpenAI's rung-3 code via `code_row_word`); `hamGen` (`rowCode_hamGen`) and
  `RMc 1 3` / `lam 3` (CodeDescent) are the same code and E8 and are tied through the tree's existing equalities.

## The tie to `RH.LeechLattice` (later)

The other agent's port lands in `RH.LeechLattice` (`Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean`): `leechInt`,
the span of `leechM` with form `⅛ x·x'`, Gram `leechGram` (`leech_gram : leechM leechMᵀ = 8 leechGram`). The theorem that
should tie the two, once both are in the tree, is

  `turyn_leech_isometric : ∃ X : Matrix (Fin 24) (Fin 24) ℤ, Xᵀ * RH.LeechLattice.leechGram * X = RH.Turyn.leechG ∧
  IsUnit X.det`

(with `X` from PARI `qfisom(leechG, leechGram)`, about 3 s as in the receipt, and the check by `decide +kernel`), giving
`leechT ≃ leechInt` carrying `¼ u·u'` to `⅛ x·x'`. Then `leechT_min` and `RH.LeechLattice.leechInt_min` are the same
statement, and the Leech lattice of that port is three E8s glued by Turyn.

## Files

- `Vendor/Whole/Dec14/Turyn/Turyn.lean` (new)
- `intake/raw/plans_2026-12-14/turyn/Axioms.lean`, `axioms.out`, `NOTES.md` (new)
- `compute/sage/turyn/turyn.py` (new); `compute/receipts/2026-12-14_turyn/RUN.md`, `RESULTS.md`, `log.txt` (new)

From a session scratchpad, 2026-12-17: `certs2.py` and `certs3.py` generated the certificates of this folder.
