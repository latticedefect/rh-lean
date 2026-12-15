# delta_step: every 24 coordinates one more Δ, one more shell deleted, codes and lattices (2026-12-14)

Tom, 2026-12-14: "put the 24 to 48 delta step in the tree". Standing direction: put it all in the tree.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/DeltaStep/DeltaStep.lean`, module
`Vendor.Whole.Dec14.DeltaStep.DeltaStep`, namespace `RH.DeltaStep` (1195 lines). It imports Mathlib,
`Vendor.Whole.Dec14.CodeDescent.CodeDescent` (and through it `RH.CodeLadder`, `RH.LeechLock`) and
`Vendor.Whole.Dec14.PrimeLadder.PrimeLadder`. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.DeltaStep.DeltaStep`. Not yet imported by `Vendor.lean` (a shared file; the parent
session adds it). `Axioms.lean` here prints the axioms of all 104 theorems into `axioms.out`: 103 use
`[propext, Classical.choice, Quot.sound]`, `latWeight` uses `[propext, Quot.sound]`. No `sorry`, no `axiom`, no
`native_decide`; the finite checks are `decide +kernel` (and `decide`).

Receipt: `compute/receipts/2026-12-14_delta_step/` (script `compute/sage/delta_step/delta_step.py`), VERDICT positive:
82 checks against Sage, all agree.

## The idea

A theta series in `n` dimensions has weight `n/2`. Level-one forms of weight `12m` are spanned by
`E₄^{3(m−j)} Δ^j`, `j = 0..m`, and doubly-even self-dual enumerators of degree `24m` by `W₈^{3(m−j)} D^j`
(`D = φ₂₄ = x⁴y⁴(x⁴ − y⁴)⁴`). Both families are unitriangular: the `j`-th starts at `q^j` (at `y^{4j}`) with coefficient
1. So there is exactly one member `1 + O(q^{m+1})` (one enumerator with `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0`): the extremal
one. Every step `m → m + 1` adds one generator and deletes one more shell. The theta map `W₈ ↦ E₄`, `D ↦ 16Δ` takes the
code family to the lattice family generator by generator, but Construction A always carries the roots `±2eᵢ`, so the
image of the extremal code is never the extremal lattice.

## Sources (read, not copied)

- `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean`: l.93 (`wt_le`), l.100/106 (`lift`, `lift_mem`), l.220
  (`two_single_mem`), l.652 (`wcount`), l.663 (`golayGen`), l.748 (`golay_wcount`), l.983 (`golay_roots`), l.1015
  (`wEnum`), l.1029 (`wEnum_eq_sum`), l.1065/1068 (`W8`, `phi24`), l.1111 (`gleason_24`).
- `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean`: l.694 (`zmod2_cases`), l.1123 (`roots_count`), l.1701 (`head`),
  l.1719/1728 (`head_getD`, `head_mul`, and the `head_*` lemmas after it), l.1766/1771/1777 (`getD_map_hom`,
  `cmul_map`, `cpow_map`), l.1804/1808 (`Xs`, `Ys`: `θ₃(2τ)`, `θ₂(2τ)` in `s = q^{1/4}`), l.1825/1829 (`LW8`, `LD`),
  l.1837/1842 (`head_W8`, `head_phi24`), l.1852/1855 (`LE4`, `LTau`), l.1857 (`tau_eq_LTau`), l.1870
  (`E4_coeff_LE4`), l.1885 (`theta_map`), l.1932 (`theta_roots`).
- `Vendor/Whole/Nov17/LeechLock.lean`: l.514 (`tau`), l.550 (`ThetaLeech`), l.569 (`leech_coeff_one`), l.582
  (`leech_coeff_thermo47`), l.608 (`leech_theta_unique`).
- `Vendor/Whole/Dec14/PrimeLadder/PrimeLadder.lean`: l.181 (`EvenUnimodular`), l.514 (`extQRGen`), l.629
  (`qr_doublyEven`), l.711 (`qr_finrank`), l.954 (`tau23`), l.978 (`qr23_eq_golay`), l.1035 (`qr23_roots`), l.1133
  (`rung48`). The minimum distance 12 of QR(47)^ is only in `compute/receipts/2026-12-14_prime_ladder/RESULTS.md`.
- Mathlib: `ModularForm.sturm_bound_levelOne_nat` (`NumberTheory/ModularForms/LevelOne/DimensionFormula.lean` l.286),
  `ModularForm.dimension_level_one` (same file l.248), `ModularForm.E₄_qExpansion_coeff_one` (l.202),
  `ModularForm.qExpansion_mul`, `qExpansion_pow` (`NumberTheory/ModularForms/QExpansion.lean` l.604, l.623),
  `ModularForm.mul`, `ModularForm.pow` (`NumberTheory/ModularForms/Basic.lean` l.318, l.549),
  `discriminant_qExpansion_coeff_one` (`NumberTheory/ModularForms/Discriminant.lean` l.212),
  `EisensteinSeries.E_qExpansion_coeff_zero` (`NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean` l.347),
  `Matrix.det_of_isLowerTriangular` (`LinearAlgebra/Matrix/Block.lean` l.344), `PowerSeries.expand`,
  `PowerSeries.coeff_expand` (`RingTheory/PowerSeries/Expand.lean` l.33, l.110), `PowerSeries.nat_le_order`
  (`RingTheory/PowerSeries/Order.lean` l.104).
- Nothing from `intake/raw/thesis_*` was read or used.

## Theorems

### §1–2. The solve (general)

| Theorem | Statement |
|---|---|
| `triM_det` | a unitriangular family (`ℓᵢ(Gⱼ) = 0` for `i < j`, `ℓᵢ(Gᵢ) = 1`) has matrix of determinant 1 |
| `apply_sum` | `ℓᵢ(∑ cⱼ Gⱼ) = (M c)ᵢ` |
| `tri_unique`, `triSol_spec`, `triSol_unique` | for any targets `b` exactly one `c` with `ℓᵢ(∑ cⱼ Gⱼ) = bᵢ`, namely `M⁻¹ b` |
| `tri_span_unique` | exactly one element of the span with `ℓᵢ = bᵢ` |
| `tri_linearIndependent` | a unitriangular family is independent |
| `coeff_lead` | `A(0) = B(0) = 1` ⇒ `A^a (XB)^j` has coefficients `0` below `j`, `1` at `j` |
| `coeff_one_pow` | `A(0) = 1` ⇒ `coeff₁(Aⁿ) = n·coeff₁(A)` |

### §3–5. Codes, every `m`

| Theorem | Statement |
|---|---|
| `wT_eq_C`, `wT_const`, `dT_const` | `W₈(1, y) = 1 + 14t + t²`, `D(1, y) = t(1 − t)⁴` in `t = y⁴`; constant terms 1 |
| `genT_coeff`, `genT_uniTri` | `W₈^{3(m−j)} D^j` has `A_{4i} = 0` for `i < j`, `A_{4j} = 1`: unitriangular |
| `code_extremal_unique` | **every `m`**: exactly one element of the span with `A₀ = 1`, `A₄ = ⋯ = A_{4m} = 0` |
| `genT_linearIndependent` | the `m + 1` generators are independent |
| `extT_spec`, `extC_unique` | the extremal enumerator `extT m = ∑ extC m j • genT m j` and the uniqueness of its coefficients |
| `extC_zero_one` | **every `m ≥ 1`**: `c₀ = 1`, `c₁ = −42m` |
| `W8_one_X`, `phi24_one_X`, `cgen_one_X`, `sum_cgen_one_X`, `extY_eq`, `extY_coeff` | the tree's `W8 1 y`, `phi24 1 y` are the `t`-series with `t = y⁴` (`PowerSeries.expand 4`); `A_k = 0` for `4 ∤ k` |
| `code_extremal_unique_xy` | **every `m`**, in `y` with the tree's `W8`, `phi24`: exactly one enumerator in the span with `A₀ = 1`, `A_k = 0` for `1 ≤ k ≤ 4m` |
| `coeff_wEnum_one_X` | the `y^t` coefficient of `W_C(1, y)` is the tree's word count `wcount C t` |
| `golay_is_extremal` | **`m = 1` is Golay**: `W_Golay(1, y) = extY 1`, and every Golay word count is the extremal coefficient |
| `DegLE.*`, `wT_deg`, `dT_deg`, `genT_deg`, `extT_deg` | degree bounds: the extremal enumerator of length `24m` has degree `6m` in `t` |

### §6. Codes in numbers (`m = 1, 2, 3`)

| Theorem | Statement |
|---|---|
| `head_c1/2/3`, `sum_c1/2/3`, `sum_smul_genT`, `head_X`, `coeff_of_head`, `head_extT_*`, `extY_coeff_of_list` | the coefficient lists, by `decide +kernel` on the tree's truncated-product machinery |
| `extC_one`, `extremal24` | `W₈³ − 42D = x²⁴ + 759x¹⁶y⁸ + 2576x¹²y¹² + 759x⁸y¹⁶ + y²⁴`, `2¹²` words |
| `extC_two`, `extremal48` | `W₈⁶ − 84W₈³D + 246D²`: `A₄ = A₈ = 0`, `A₁₂ = 17296`, `A₁₆ = 535095`, `A₂₀ = 3995376`, `A₂₄ = 7681680`, full distribution, `2²⁴` words |
| `extC_three`, `extremal72` | `W₈⁹ − 126W₈⁶D + 3015W₈³D² − 4398D³`: `A₄ = A₈ = A₁₂ = 0`, `A₁₆ = 249849 > 0`, full distribution, `2³⁶` words |

### §7–8. Lattices, every `m`, and in numbers

| Theorem | Statement |
|---|---|
| `latWeight`, `qExp_latGen` | `E₄^{3(m−j)} Δ^j` (Mathlib's `E₄`, `Δ`, `ModularForm.mul/pow`) has weight `12m` and `q`-expansion the product |
| `E4_const`, `qExp_Delta_eq` | `E₄ = 1 + O(q)`; `Δ = q·B`, `B(0) = 1` |
| `latGen_coeff_lt`, `latGen_coeff_self`, `latGen_uniTri` | `E₄^{3(m−j)} Δ^j = q^j + O(q^{j+1})`: unitriangular |
| `qCoeff_apply` | `f ↦ aₙ(f)` as a linear functional on `M_k` |
| `eq_zero_of_coeff_le` | Sturm at weight `12m` (Mathlib): `a₀ = ⋯ = a_m = 0` ⇒ `f = 0` |
| `latGen_span` | **every `m`**: the `E₄^{3(m−j)} Δ^j` span all of `M_{12m}(SL₂ℤ)` |
| `latGen_linearIndependent`, `finrank_weight_twelve_mul` | they are a basis (`latBasis`); `dim M_{12m} = m + 1`, equal to Mathlib's `dimension_level_one` |
| `latExt_spec`, `lat_extremal_unique`, `latC_unique` | **every `m`**: exactly one form of weight `12m` is `1 + O(q^{m+1})`, among all of `M_{12m}` |
| `head_E4`, `head_Delta`, `coeff_E4_Delta`, `latGen_coeff_list`, `qCoeff_sum_latGen`, `lat_list_*`, `latExt_of_list` | `E₄^a Δ^j` to `q¹¹` for all `a, j`, from Mathlib's `E₄` and `Δ` |
| `latExt_one` | `E₄³ − 720Δ = 1 + 196560q² + 16773120q³ + ⋯` |
| `latExt_two` | `E₄⁶ − 1440E₄³Δ + 125280Δ² = 1 + 52416000q³ + 39007332000q⁴ + ⋯` |
| `latExt_three` | `E₄⁹ − 2160E₄⁶Δ + 965520E₄³Δ² − 27302400Δ³ = 1 + 6218175600q⁴ + ⋯` |
| `extremal_kissing` | `q¹ = 0`, `q² = 196560` (12); `q¹ = q² = 0`, `q³ = 52416000`, `q⁴ = 39007332000` (24); `q³ = 0`, `q⁴ = 6218175600` (36) |
| `latExt_one_eq_leech` | the weight-12 extremal form is `RH.LeechLock.ThetaLeech = E₁₂ − (65520/691)Δ`; `Θ_Λ = E₄³ − 720Δ`; `q² = 196560` |

### §9–12. One map, and what it does not say

| Theorem | Statement |
|---|---|
| `Agree.mul`, `Agree.pow`, `W8_agree`, `phi24_agree`, `head_E4z_Tz` | agreement below `N` survives products; `W₈(Xs, Ys)`, `φ₂₄(Xs, Ys)` are `E₄(s⁴)`, `16Δ(s⁴)` to `s⁴⁴` |
| `theta_gen` | **all `a, j`**: `W₈^a φ₂₄^j (θ₃(2τ), θ₂(2τ))` has only powers of `q` below `s⁴⁵` and the coefficients of `16^j E₄^a Δ^j` to `q¹¹` |
| `theta_span` | **every `m`, every integer `c`**: `∑ cⱼ W₈^{3(m−j)} φ₂₄^j ↦ ∑ 16^j cⱼ E₄^{3(m−j)} Δ^j` (`thetaImage`, a modular form of weight `12m`), to `q¹¹` |
| `image_q1` | **every `m ≥ 1`**: the image of the extremal code has `q¹ = 720m − 16·42m = 48m` |
| `golay_vs_leech` | `720 − 672 = 48`; Golay image − Leech form `= 48Δ` to `q¹¹`; the image's `q¹ = 48` = the 48 norm-2 vectors of Construction A of Golay; Leech `q¹ = 0` |
| `image_list_two`, `image48` | at 48 the image is `E₄⁶ − 1344E₄³Δ + 62976Δ² = 1 + 96q + 4512q² + 70982784q³ + ⋯` = extremal form `+ 96E₄³Δ − 62304Δ²`; `96 = 2·48`, `4512 = 4·C(48, 2)`, `70982784 = 2¹²·17296 + 8·C(48, 3)` |
| `image_list_three`, `image72` | at 72: `1 + 144q + 10224q² + 477120q³ + 16390564848q⁴ + ⋯`; `144 = 2·72`, `10224 = 4·C(72, 2)`, `477120 = 8·C(72, 3)`, `16390564848 = 2¹⁶·249849 + 16·C(72, 4) + 2·72` |
| `lift_dot_self`, `constrA_roots` | every word `w` lifts to `y ∈ constrA` with `y·y = wt w` (weight 12 → norm 6 in `½x·y`); every Construction A contains the `2n` roots `±2eᵢ` (`y·y = 4`); with no word of weight `< 5` the roots are exactly those `2n` |
| `image_not_extremal` | **every `m ≥ 1`**: extremal form `q¹ = 0`, extremal-code image `q¹ = 48m`, so they are different forms |
| `qr23_extremal` | QR(23)^ relabelled by `tau23` is Golay, which is extremal; 48 roots `= 48·1` |
| `qr47_rung` | QR(47)^ is doubly even, of dimension 24, Construction A even unimodular of rank 48, index `2²⁴`; **if** it has no word of weight `< 5`, its roots are the 96 `±2eᵢ` `= 48·2` |
| `delta_step` | capstone, **every `m`**: the code uniqueness, the lattice uniqueness, span `= M_{12m}`, `dim = m + 1`, the theta map on the span, and (`m ≥ 1`) `q¹ = 0` against `q¹ = 48m` |

## What is proved, for which `m`, and what is cited

**For every `m`** (no numbers): the unitriangular solve; the code-side uniqueness of the extremal enumerator in the
span of `W₈^{3(m−j)} D^j` (in `t` and in `y`), `c₀ = 1`, `c₁ = −42m`, degree `24m`; the lattice-side uniqueness of the
extremal form among all of `M_{12m}(SL₂ℤ)`, that the `E₄^{3(m−j)} Δ^j` are a basis of `M_{12m}` and `dim = m + 1` (from
Mathlib's Sturm bound; Mathlib also has the full dimension formula, and the two agree); the theta map on every
generator `W₈^a φ₂₄^j` and every integer combination, **to `q¹¹`**; the image of the extremal code has `q¹ = 48m`, the
extremal form `q¹ = 0`; Construction A always has the roots `±2eᵢ`.

**For specific `m`**: `m = 1, 2, 3` code coefficients and full weight distributions; `m = 1, 2, 3` extremal forms
to `q¹¹` (kissing numbers 196560, 52416000, 6218175600, and `q⁴ = 39007332000` at 24); `m = 1` = Golay and = Leech; the
images at `m = 2, 3` to `q¹¹` and their shell readings (the readings are arithmetic identities; that the counts are
Construction A shells is the cited theta map).

**Cited, not proved here**: Gleason's theorem (every doubly-even self-dual enumerator lies in `ℤ[W₈, D]`, so the
uniqueness "in the span" is uniqueness among all such codes only with Gleason); Mallows–Sloane `A_{4m+4} > 0` for every
`m` (proved for `m = 1, 2, 3` by computation; Sage to `m = 8`); the theta map `Θ_{constrA C} = W_C(θ₃(2τ), θ₂(2τ))`
(Broué–Enguehard) as an identity of functions, and `W₈ ↦ E₄`, `φ₂₄ ↦ 16Δ` beyond `q¹¹` (Sage to `q³⁰`); that the extremal
forms of weight 24 and 36 are theta series of actual lattices (`P₄₈p, P₄₈q, P₄₈n` at 48, Nebe's lattice at 72), so the
kissing numbers are lattice facts (in Lean they are coefficients of modular forms; at 24 the lattice is tied by
`leech_theta_unique` plus the cited modularity of the Leech theta series); QR(47)^'s minimum distance 12 and its full
extremal distribution (Sage: `compute/receipts/2026-12-14_delta_step/`, `…_prime_ladder/`); whether a `[72, 36, 16]`
doubly-even self-dual code exists (open; only the enumerator exists here).

**Not done, and why**: QR(47)^'s minimum distance in Lean. The code has `2²⁴` words; the tree's mask counts did `2¹²`
(Golay) and `2¹⁶` (QR(31)) in the kernel, and `2²⁴` is out of reach that way. A pair-sum collision check of the 48
columns (1128 xors) would give "no word of weight 4" and so the 96 roots unconditionally, but not `d = 12` (that needs
the 194580 four-column sums); it was not attempted, so `qr47_rung` states the 96 roots under the minimum-weight
hypothesis.

## Readings, not proved

- "One more shell deleted every 24": the lattice side deletes `q¹, …, q^m` (norms `2, 4, …, 2m`); the code side deletes
  weights `4, 8, …, 4m`. Under the theta map the code's deletions do not become the lattice's, because of the `±2eᵢ`.
- The weight-12 words of QR(47)^ give norm-6 vectors, the extremal 48-dimensional minimum, in a lattice of minimum 2;
  the extremal 48-dimensional lattices are not Construction A of any binary code.
