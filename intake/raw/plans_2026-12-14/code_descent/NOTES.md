# code_descent: from E8 down to the single ℤ/2 hole, up again, and from codes to Δ (2026-12-14)

Tom, 2026-12-14: "build it can you go down from e8 to z2"; then, on the capstone, "this is the sthuka" and "and it should
go up from there". Standing direction: put it all in the tree; general statements, no levels.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean`, module
`Vendor.Whole.Dec14.CodeDescent.CodeDescent`, namespace `RH.CodeDescent` (2103 lines). It imports Mathlib,
`Vendor.Whole.Dec14.CodeLadder.CodeLadder`, `Vendor.Whole.Dec14.E8Anisotropy.E8Anisotropy`,
`Vendor.Whole.Dec12.OpenaiErh.Rung32` and `Vendor.Whole.Dec13.BoostRotation.BoostRotation`. Pin: rh-lean's (Lean v4.33.1,
Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.CodeDescent.CodeDescent`. `Vendor.lean` imports it
(line 3283; the shared file was edited outside this work). `Axioms.lean` here prints the axioms of all 172 theorems into
`axioms.out`: 170 use `[propext, Classical.choice, Quot.sound]`, `mono_map_succ` uses `[propext, Quot.sound]`,
`getD_map_hom` uses `[propext]`. No `sorry`, no `axiom`, no `native_decide`; the finite checks are `decide +kernel`.

Receipt: `compute/receipts/2026-12-14_code_descent/` (script `compute/sage/code_descent/code_descent.py`), VERDICT
positive: 125 checks against Sage, all agree.

## Sources (read, not copied)

- The hole and the code tensor: `Vendor/Whole/Dec12/OpenaiErh/CodeTensor.lean` l.36 (`hole`), l.39 (`code`),
  l.43 (`code_eq_tpow`); `Ports/OpenaiErh/OAI/NumberTheory/Transcendence/Tensor/Layout.lean` l.205 (`tpow_apply`).
- Construction A: `Vendor/Whole/Dec12/OpenaiErh/ConstructionA.lean` l.30 (`rowCode`), l.37 (`constrA`), l.50
  (`constrA_even_dot`); E8: `ConstructionE8.lean` l.51 (`cA`), l.160 (`constructionA_e8`), l.180 (`code_row_word`).
- The code ladder: `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` l.148 (`doublyEven_of_rows`), l.174
  (`constrA_even_of_doublyEven`), l.214 (`rowCode_eq_ker`), l.283 (`constrA_index`), l.303
  (`even_unimodular_of_code`), l.429 (`hamGen`), l.479 (`constrA_hamGen`), l.501 (`constrA_hamPow_iff`), l.507
  (`e8Pow_lattice`), l.593/614 (masks), l.682 (`golayGen_eq`), l.748/764 (Golay weights, minimum weight), l.906
  (`wt_le_dot_self`), l.920 (`norm4_iff`), l.983 (`golay_roots`), l.1015 (`wEnum`), l.1065/1068 (`W8`, `phi24`),
  l.1078 (`ham_wcount`), l.1111 (`gleason_24`), l.1685 (`rung_on_family`).
- `Vendor/Whole/Dec14/E8Anisotropy/E8Anisotropy.lean` l.49/53 (`consEmb`, `coordRange`, reused for the shells);
  l.346 (`e8_defect_eq_tau`, the lattice-side twin of §8).
- `Vendor/Whole/Nov17/LeechLock.lean` l.514 (`tau`), l.520 (`tau_eq_tauc`), l.523 (`tauc_value`).
- `Vendor/Whole/Dec12/OpenaiErh/Rung32.lean` l.33 (`rmMono`), l.37 (`rmGenF`), l.256 (`rm_lattice`).
- `Vendor/Whole/Dec13/ShtukaRungs/ShtukaFamily.lean` l.181 (`Shtuka`).
- Mathlib: `EisensteinSeries.E_qExpansion_coeff` (`NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean`
  l.323), `Zsqrtd.norm_eq_one_iff'` (`NumberTheory/Zsqrtd/Basic.lean` l.493), `finFunctionFinEquiv`
  (`Algebra/BigOperators/Fin.lean` l.580).

## Theorems

### Part C, A: Reed–Muller codes of the cube, general `r`, `m`

| Theorem | Statement |
|---|---|
| `sum_mono_mul_chi`, `sum_mono_mul_mono` | over `F₂^m`: `∑ x_S χ_T = [S = T]`, `∑ x_S x_T = [S ∪ T = all]` |
| `cwt_mono`, `wt_monGen_row` | the monomial `x_S` has weight `2^{m−|S|}` |
| `monGen_mul_monR` | the monomials of degree `≤ r` are independent (explicit right inverse) |
| `monGen_mul_transpose` | `RM(r, m) ⊥ RM(s, m)` when `r + s < m` |
| `nMon_eq`, `nMon_add`, `nMon_middle_eq` | `dim RM(r, m) = ∑_{i≤r} C(m, i)`; `nMon r m + nMon (m−r−1) m = 2^m`; `dim RM(r, 2r+1) = 4^r` |
| `rm_dual` | Reed–Muller duality `RM(r, m)^⊥ = RM(m − r − 1, m)`, `r < m` |
| `rm_middle_selfDual`, `rm_middle_doublyEven` | `RM(r, 2r + 1)` is self-dual; doubly even for `r ≥ 1` |
| `rm_middle_even_unimodular` | for every `r ≥ 1`, Construction A of `RM(r, 2r+1)` is integral, even, self-dual, index `2^{4^r}`: rank 8, 32, 128, … |
| `rm_unimodular_iff` | Construction A of `RM(r, m)` has `[ℤⁿ : L]² = 2ⁿ` iff `m = 2r + 1` |
| `RMc_succ`, `plotkin` | Plotkin: `RM(r+1, m+1) = {(u \| u + v) : u ∈ RM(r+1, m), v ∈ RM(r, m)}` |
| `mem_RMc_zero` | `RM(0, m)` is the constants |
| `RMc_minWeight`, `rm_minWeight` | minimum weight `≥ 2^{m − r}` |

### Part A: one hole at a time

| Theorem | Statement |
|---|---|
| `mem_RMc_one` | `RM(1, m)` is the affine functions `s + a · x` |
| `code_rows` | the words of `RM(1, m)` are exactly the sign patterns `±` of the rows of the code tensor (every `m`) |
| `code_succ`, `code_succ_halves` | `code_{m+1}((s,a),(t,x)) = hole(s,t) · code_m(a,x)`: the two halves are `row a` and `(−1)^s row a` |
| `rowCode_affGen`, `affGen_three`, `lam_three` | `Λ_m = constrA (affGen m)` is Construction A of `RM(1, m)`; `affGen 3 = hamGen`; `Λ₃` is the tree's E8 |
| `lam_index`, `latDet_eq`, `latDet_values` | `[ℤ^{2^m} : Λ_m] = 2^{2^m−m−1}`; `[ℤⁿ:Λ]²/2ⁿ = 1/2, 1/4, 1/4, 1, 64` at `m = 0..4` |
| `latDet_eq_one_iff` | determinant `1` iff `m = 3` |
| `lam_even` | `m ≥ 3`: integral and even |
| `lam_not_integral` | `m ≤ 2`: two vectors with odd dot product (`½ x·y` not integral) |
| `constrA_norm_ge`, `lam_norm_ge` | minimum weight `d` gives `y·y ≥ min(d, 4)`; on `Λ_m`, `≥ min(2^{m−1}, 4)` |
| `units_tower` | minimal vectors `2, 4, 24, 240` for `m = 0..3` (kernel count over the shells) |
| `lam_two_shell` | every `y ∈ ℤ⁴` with `y·y = 2` is in `Λ₂`, of shape `(±1, ±1, 0, 0)` |
| `roots_count`, `lam_roots` | minimum weight `≥ 5` gives exactly `2n` vectors `±2eᵢ`; `m ≥ 4`: `2^{m+1}` |
| `gauss_norm`, `gauss_units`, `gaussian_units_card` | `Λ₁ = ℤ² → ℤ[i]` bijective, additive, norm = `y·y`; units = minimal vectors; `4` units |
| `affEnum_succ`, `affEnum_closed`, `wEnum_tower` | `W_{m+1}(x,y) = W_m(x²,y²) + 2^{m+1}(xy)^{2^m}`; closed form; `x+y, (x+y)², x⁴+6x²y²+y⁴, W₈` |

### Part B: designs, harmonics, theta, angles

| Theorem | Statement |
|---|---|
| `minWord_unique`, `steiner_of_minWeight` | minimum words with `d < 2t`, `A_d C(d,t) = C(n,t)` form a Steiner system (general) |
| `ham_steiner`, `golay_steiner` | `S(3, 4, 8)` from Hamming, `S(5, 8, 24)` from Golay |
| `sum_harmonic` | a harmonic of degree `j ≥ 1` sums to `0` over the `j`-sets |
| `count_between`, `lower_design` | a `t`-design is a `j`-design, `#{B ⊇ J}·C(w−j,t−j) = c·C(n−j,t−j)` |
| `design_tilde_zero`, `harm_vanish_of_steiner` | Bachoc, easy direction: a `t`-design kills `∑_B f̃(B)` for harmonics of degree `1..t` |
| `ham_harm_vanish`, `golay_harm_vanish` | weight-4 coefficient of `W_{C,f}` zero at degree 1–3 (Hamming); weight-8 at 1–5 (Golay) |
| `pairF_harmonic`, `tilde_pairF` | the pair functions `∏(1_{aᵢ} − 1_{bᵢ})` are harmonic, and `f̃ = f` |
| `ham_harm_four`, `golay_harm_six` | first nonvanishing degree: Hamming 4 (coefficient 8), Golay 6 (coefficient 6) |
| `head_mul`, `head_pow`, … | truncated power series as coefficient lists (exact, any commutative ring) |
| `theta_map` | to `q^{11}`: `W₈(θ₃(2τ),θ₂(2τ))` = Mathlib's `E₄`; `φ₂₄` = `16Δ` (`16 τ(n)`); Golay = `E₄³ − 672Δ`; only powers of `q` |
| `theta_roots` | Golay's `q¹` coefficient `48 = #{norm-2 vectors}` (`golay_roots`); `W₈`'s `240 = #` units of `Λ₃` |
| `delta_angles` | `p = 2, 3, 5, 7, 11`: `τ(p)² ≤ 4p¹¹`, `‖τ(p)‖ ≤ 2p^{11/2}`, `τ(p) = 2p^{11/2} cos θ_p`, `θ_p ∈ [0, π]` |

### Part C, ties and capstone

| Theorem | Statement |
|---|---|
| `rowCode_eq_monGen` | a generator matrix whose rows are the monomials spans `RM(r, m)` |
| `constrA_monGen_one_three` | 3 holes: Construction A of `RM(1, 3)` is E8 (`cA`) |
| `constrA_monGen_two_five`, `rung32_both` | 5 holes: `RM(2, 5)` is the tree's `rmGenF`; `rm_middle_even_unimodular 2` and `rm_lattice` are one lattice |
| `shtuka_from_one_hole` | the capstone (below) |

`shtuka_from_one_hole (k) (S : Shtuka k)` proves, as one conjunction: the code tensor on three bits is `tpow hole 3`;
its rows `±` are `RM(1, 3)`; `RM(1, 3)` on eight points is the Hamming code; `Λ₃ = cA` (E8); `y ∈ constrA (hamPow k)` iff
every block of eight is in `Λ₃`; for the member `S` of rung `k`: rank `8k`, isometric to `ℤ^{8k}` with `E₈^{⊕k}`, even,
determinant 1 (`rung_on_family`); units `2, 4, 24, 240`; `Λ_m` not integral for `m ≤ 2`; `latDet m = 1 ↔ m = 3`;
Plotkin's doubling for all `r, m`; for every `r ≥ 1` the middle code's Construction A integral, even, self-dual;
`index² = 2ⁿ ↔ m = 2r + 1` for all `RM(r, m)`; E8 at 3 holes and the rank-32 lattice at 5 holes.

## What is proved, what is cited, what is a reading

Proved (no hypotheses): everything in the tables. The general statements (§1–§3, Steiner, lower designs, Bachoc's easy
direction, pair harmonics, power-series truncation) are for all parameters; the finite facts (unit counts, `Λ₂`'s shell,
designs' counts, harmonic sums 8 and 6, the `q`-coefficients to `q^{11}`, Ramanujan at five primes) are kernel
computations.

Changes from the brief, and why:
- Designs: the brief asked for `decide` over all `t`-sets. For Golay that is 42504 five-sets against 759 octads in the
  kernel; instead a general theorem (`steiner_of_minWeight`: minimum weight `8 > 2·4`, `759·C(8,5) = C(24,5)`) gives both
  Steiner systems from CodeLadder's mask-counted weights. Stronger, and both designs are proved.
- "Only `m = 3` is even": true among `m ≤ 3`. For every `m ≥ 3`, `Λ_m` is even (`lam_even`); only unimodularity stops
  (`latDet 4 = 64`). Proved as stated: even iff `m ≥ 3`, unimodular iff `m = 3`.
- Unimodular RM lattices: `rm_unimodular_iff` also holds at `r = 0, m = 1` (the repetition code of length 2), whose
  Construction A is the odd `ℤ²`. Even unimodular: `m = 3, 5, 7, …` (`r ≥ 1`).
- The determinant is defined as `[ℤⁿ : Λ_m]²/2ⁿ` (`latDet`), the standard relation `det L' = [L : L']² det L` with
  `det(ℤⁿ, ½ I) = 2^{−n}`; the index is proved. At `m = 3` the tree also has the Gram matrix with determinant 1
  (`constructionA_e8`); no Gram matrix is built for `m = 0, 1, 2`.
- The theta map is checked coefficient by coefficient, to `q^{11}` (every `τ(n)` that `RH.LeechLock` evaluates, `n < 12`),
  on formal series `Xs`, `Ys` defined by their coefficients `#{m : 4m² = k}`, `#{m : (2m+1)² = k}`. Golay's image is
  compared with the cube of `E₄`'s `q`-expansion minus `672 τ(n)`.
- Ramanujan's angles: at the five primes where `RH.LeechLock.tau` is evaluated (`p < 12`). The record's product-formula
  `τ` (`RH.Rank16Holonomy.tau`) reaches `p < 20` in `DeltaAngles`, but no theorem equates it with Mathlib's `Δ`.

Cited, not proved: Bachoc's general theorem (the converse: vanishing harmonic enumerators make a design; the invariant
theory of `W_{C,f}`); Gleason's theorem; the theta map `Θ_{constrA C}(τ) = W_C(θ₃(2τ), θ₂(2τ))` (Broué–Enguehard) as an
identity of functions, `Θ_{E8} = E₄` and `φ₂₄ ↦ 16Δ` beyond `q^{11}`, and that `Xs`, `Ys` are the `q`-expansions of
`θ₃(2τ)`, `θ₂(2τ)` (an identification of definitions); Deligne's bound at every prime; that every even unimodular
lattice has rank divisible by 8 (so the descent's "nothing smaller is even unimodular" is proved only for the hole
lattices `Λ₀, Λ₁, Λ₂`); the Barnes–Wall tower `ℤ, ℤ², D₄, E8, Λ₁₆, BW₃₂, …` by Construction D (not built; `BW₃₂`'s matter
`E₄Δ` with the prime 3617 is `RH.Rank24Ladder`'s, not touched here); Venkov's harmonic theta series (the lattice twin,
whose degree-8 case for E8 is `RH.E8Anisotropy`).

Readings, not theorems: the Cayley–Dickson names (`ℤ`, Gaussian integers, Hurwitz quaternions, integral octonions for
`Λ₀..Λ₃`, with `2, 4, 24, 240` units). Only `Λ₁ ≅ ℤ[i]` is proved; Mathlib has no Hurwitz order and no octonions, so
`Λ₂ ≅` Hurwitz and `Λ₃ ≅` integral octonions are not proved. "The 24-cell" for `Λ₂`'s minimal shell; "hole", "matter",
"the code's matter is Δ", "this is the shtuka", "spacetime cell".

## Not done

- No Gram-matrix isometry for `Λ₀..Λ₂` (only the index and the determinant formula).
- No Hurwitz-quaternion or octonion isometry (not in Mathlib).
- Golay's harmonic enumerator is shown to vanish only at the octad weight (8), not at 12 and 16 (the dodecads and the
  16-sets are 5-designs too; not proved here). Hamming's: only at weight 4 (at weights 0 and 8 it vanishes trivially;
  not stated as a theorem).
- The minimum distance of RM codes of dimension above 22 is not in the receipt (Lean proves it for all `r, m`).
