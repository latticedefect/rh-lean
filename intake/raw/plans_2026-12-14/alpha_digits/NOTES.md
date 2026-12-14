# alpha_digits: the full α fixed point with its digits, from `B₂(167)` (2026-12-14)

Tom, 2026-12-14: "Yes, build them". His rulings on this work, quoted:

* "its not fited the resolvent is from lfmdb"
* "astra posioned it I coorected it"
* "we don't trust the lean its older"

So: the digits are not fitted. They are the unique solution of `A c = rhs`, every `rhs` entry a named invariant
(thesis Chapter 6 §6.4.5). No statement or proof here is copied from, or relies on, the older thesis Lean
(`lean/Framework/Alpha/DetAForced.lean`, `DetAForcedMatrix.lean`, `CapstoneRHS.lean`, which the chapter cites, use
`native_decide`); everything is written fresh from the thesis text and the built tree.

The Lean is in the tree, not here: `Vendor/Whole/Dec14/AlphaDigits/AlphaDigits.lean`, module
`Vendor.Whole.Dec14.AlphaDigits.AlphaDigits`, namespace `RH.AlphaDigits`. It imports `RH.GapSurvival`
(`Vendor.Whole.Dec14.GapSurvival.GapSurvival`) and `Mathlib.NumberTheory.Zsqrtd.Basic`. It is not yet imported by
`Vendor.lean` (a shared file; the parent session wires it). Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Built with
`lake build Vendor.Whole.Dec14.AlphaDigits.AlphaDigits`; `Axioms.lean` here prints the axioms of its 72 theorems into
`axioms.out`: 70 are `[propext, Classical.choice, Quot.sound]`, `golden_independent` is `[propext, Quot.sound]`,
`gi_pows` is `[propext]`. No `sorry`, no `axiom`, no `native_decide`: the finite checks are `decide +kernel`.

## Sources

Thesis, read-only: `new-physics/thesis_final/06_alpha/chapter.md` at new-physics commit `43fd40e` (a clone in the
session scratchpad, `np/`). Other chapters are cited from the same commit.

| what | lines |
|---|---|
| inputs: "Every input is read off `B₂(167)` except the base `240 = |Φ(E₈)|`"; backbone `Tr T₆₄ − b`, `b = |r² − 8|`; the digits from the a₂ traces | 50–53 |
| §6.1.1 the map `β ↦ 137 + Tr[B(βI − B)⁻¹] + δ`, the Banach proof on `[135, 138]`, `K = 5/1936`, the exact `δ` | 122–176 |
| §6.2.3 `r = −1`, `r² − 8 = −7`, the backbone `144 − 7` | 582–616 |
| §6.4.1 the base-240 series `δ = Σ c_k/240^k`, `δ = g(1/240)` | 816–835 |
| §6.4.2 `A`, `det A = −768`, the right-hand side | 865–885 |
| §6.4.2 Route 2 statement; §6.4.3 each digit as a walk-count polynomial | 953–957, 988–1004 |
| §6.4.4 the comparison with the measurements | 1006–1034 |
| §6.4.5 uniqueness, the integer left inverse `M = 768A⁻¹` | 1070–1077 |
| §6.5 the computed closure | 1461–1480 |
| §6.5.1 Theorem 6.5, its inputs and proof | 1482–1545 |
| Chapter 4: `S = 5` "framework integer"; disc of the vacuum polynomial is `S`, `n_c² + σ₁² = S²`; `Z_A = 12` the FCC kissing number | `04_substrate/chapter.md` 284, 7352–7353, 7446 |
| `e₁ = 3`, "the Eisenstein eigenvalue"; `L₈ = 47`, "the eighth Lucas number" | `publication_draft/07_chapter.md` 60 |
| the identification "this IS α" | 112–115 |

Tree: `RH.GapSurvival` (`Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean`): `spec167`, `B167_diag`, `Q_mul_P`,
`alpha167_eq_trace`, `abs_spec167_le` (from `RH.EsTower.L167_ramanujan_abs_vendored`), `alphaMap`, `alphaMap_lipschitz`,
`contraction167_le`, `banach_Icc`, `heckeMat`, `trace_p6_two`, `trace_conj`. The matrix `B167` is
`Definitions/Def_RH_Thesis_Framework_Brandt.lean`.

LMFDB (Tom's "the resolvent is from lfmdb"), queried 2026-12-14 for the receipt: the `T₂` characteristic polynomials of
167.2.a.a (`x² + x − 1`) and 167.2.a.b (`Q₁₂`, degree 12) are exactly the cusp factors of the tree's `B₂(167)`
characteristic polynomial `(x − 3)(x² + x − 1)Q₁₂`.

## Theorems

**§1 The invariants of `B₂(167)`**

| Theorem | Statement |
|---|---|
| `sigma_values` (`sigma_one`, `sigma_two`, `sigma_three`) | `σ_k = Tr B₂(167)^k` for `k = 0..16`: 15, 4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726, 6551518, 15148994, 54582398 |
| `classH_eq` | `H = #(Fin 15) = 15 = σ₀` |
| `photon_eigen`, `nc_eq` | `B·𝟏 = n_c·𝟏`, `n_c = 3` (the row sum) |
| `NB6_eq` | `N_{B₆} = Tr T₆₄ = 144` (Hecke's recursion at `q = 2`, via `trace_p6_two`) |
| `golden_invariant`, `golden_independent`, `golden_poly`, `goldenG_det` | `B V = V G` on the integer plane `v₁ = e₄ − e₆`, `v₂ = e₈ − e₇` (independent); `G = [[0,1],[1,−1]]`, `G² + G − 1 = 0`, `(B² + B − 1)V = 0`, `det G = −1` |
| `rGolden_eq`, `bFrust_eq` | `r = Tr G = −1`, `b = |r² − 8| = 7` |
| `ZA_sq` | `Z_A² = N_{B₆}` |
| `S_facts` | `r² − 4 det G = 5 = S`, `n_c² + σ₁² = S²` (stated, not used to define `S`) |
| `backbone` | `N_{B₆} − b = 137 = σ₁σ₃ + 1`, `σ₁ = 4`, `σ₃ = 34`, `σ₁σ₃ + 1 − H = 122` |
| `rhs_eq` | `(2^S, σ₁σ₃ + 1 − H, n_c^S, −S^{σ₁}, −(Z_A² + 1), −n_c b², σ₁b, −S³) = (32, 122, 243, −625, −145, −147, 28, −125)` |
| `rhs_slots` | `−(Z_A² + 1) = −(N_{B₆} + 1)`; `σ₁σ₃ + 1 − H = (N_{B₆} − b) − H` |

**§2 The corner matrix and the digits**

| Theorem | Statement |
|---|---|
| `cornerA_eq` | `A` (column `k` = the corner functionals on `z^k`) is the displayed integer matrix |
| `gi_pows` | `i¹, …, i⁸` in `ℤ[i]` |
| `cornerA_mulVec` | `A c` = (`g(1)`, `g(−1)`, `g'(1)`, `g'(−1)`, `Re g(i)`, `Im g(i)`, `Σ_{k≡1(3)} c_k`, `Σ_{k≡2(3)} c_k`) for every `c`, `g(z) = Σ c_k z^k` |
| `cornerA_LU`, `Lcert_lower`, `Ucert_upper`, `cornerA_map_det` | `A` with rows 5, 6 exchanged is `L U`, `L` unit lower, `U` upper triangular (over `ℚ`) |
| `det_cornerA` | `det A = −768 = −n_c·2⁸ = −48σ₁²` |
| `digits_solve`, `digits_corner` | `A c = rhs` for `c = (1, −2, 16, −8, −97, 113, 35, −26)` |
| `digits_unique_rat` | over `ℚ`, from `det A ≠ 0`: `A x = rhs ⇒ x = c` |
| `digits_unique_int`, `digits_existsUnique` | over `ℤ`: `c` is the unique integer solution |
| `leftInv_mul` | `M A = 768 I` and `M rhs = 768 c` for an explicit integer `M` |
| `delta_eq`, `delta_eq_gval`, `delta_pos`, `delta_lt` | `δ = Σ c_k/240^k = 22747610304954587/5503765708800000000 = g(1/240)`, `0 < δ < 1/200` |
| `sigma1b_eq`, `L8_eq`, `route_two` | `σ₁^{(b)} = σ₁ − n_c − r = 2`, `L₈ = Tr G⁸ = 47`; `c = (σ₁^{(b)}/2, −σ₁^{(b)}, σ₁², −σ₁σ₁^{(b)}, −(σ₂ + L₈), σ₁σ₃ + 1 − 2e₁σ₁, S b, −σ₁^{(b)}(e₁σ₁ + 1))`, `e₁ = n_c` |
| `digit_sums` | `Σ c_k = 32`, `Σ c_k² = 24404`, even-index sum 77, odd-index sum −45, `H + 77 + 45 = 137` |

**§3 The full fixed point**

| Theorem | Statement |
|---|---|
| `alphaFull_eq` | `f = (δ = 0 map of GapSurvival) + δ` |
| `alphaFull_eq_trace` | for `β > 3`: `f(β) = (N_{B₆} − b) + Tr[B(βI − B)⁻¹] + δ` (eigenvalue sum = trace, through `B167_diag`) |
| `delta_pos_real`, `delta_lt_real`, `abs_resolvent_le` | `0 < δ < 1/200` in `ℝ`; `|Σ λ_i/(β − λ_i)| ≤ 45/132` for `β ≥ 135` |
| `alphaFull_maps` | `f([135, 138]) ⊆ [135, 138]` |
| `alphaFull_lipschitz` | `|f(x) − f(y)| ≤ (5/1936)|x − y|` on `[135, ∞)` |
| `BR_pow`, `sum_pow_spec167` | `B^k = P diag(λ^k) Q`; `Σ_i λ_i^k = σ_k` |
| `geom_split`, `tail_term` | `λ/(β − λ) = Σ_{k=1}^{N}(λ/β)^k + (λ/β)^N λ/(β − λ)`; for odd `N` the remainder is in `[0, λ^{N+1}/(β^N(β − 3))]` |
| `alphaFull_expand`, `alphaFull_lower`, `alphaFull_upper` | `f(β) = 137 + δ + Σ_{k≤N} σ_k β^{−k} + T_N(β)`, `0 ≤ T_N ≤ σ_{N+1}/(β^N(β − 3))` (odd `N`) |
| `lo_cert`, `hi_cert` (`decide +kernel`) | at `lo = 137.035999083999997850019`: `lo < 137 + δ + Σ_{k≤15} σ_k lo^{−k}`; at `hi = …020`: `137 + δ + Σ_{k≤15} σ_k hi^{−k} + σ₁₆/(hi¹⁵(hi − 3)) < hi` (exact rationals) |
| `walkTrunc_cast`, `winLo_gt`, `winHi_gt`, `lo_lt_alphaFull`, `alphaFull_lt_hi` | so `f(lo) > lo`, `f(hi) < hi` |
| `fixed_gt`, `fixed_lt` | by the contraction, a fixed point in `[135, ∞)` lies strictly between `lo` and `hi` |
| `B167_nonneg`, `pow_entries_nonneg`, `sigma_nonneg` | `B₂(167) ≥ 0` entrywise, so `σ_k ≥ 0` |
| `resolvent_hasSum` | for `β > 3`: `Σ_i λ_i/(β − λ_i) = Σ_{k≥1} σ_k/β^k` (`HasSum`) |
| `resolvent_strictAnti` | the walk series is strictly decreasing on `(3, ∞)` |
| `fixed_unique` | at most one fixed point with `β > 3` |
| `alpha_fixed_point` | `f` has a fixed point `β*` in `[135, 138]`, the only one with `β > 3`, reached by iteration from every start in `[135, 138]`, `β* = (N_{B₆} − b) + Tr[B(β*I − B)⁻¹] + δ`, `lo < β* < hi` |
| `alpha_theorem` | Theorem 6.5 (iii) in trace form: exactly one solution with `β > 3`; `137.035999083999997850019 < β* < 137.035999083999997850020`, hence `137.03599908399999 < β* < 137.035999084` and `137.0359990 ≤ β* ≤ 137.0359991` |

How the enclosure is checked: no floating point and no characteristic polynomial. The 15 eigenvalues enter only through
`|λ_i| ≤ 3` (GapSurvival, from the photon and the tree's Ramanujan certificate) and `Σ λ_i^k = σ_k` (the trace of the
tree's matrix power, by the kernel). With `N = 15` the dropped tail is below `σ₁₆/(β¹⁵(β − 3)) ≈ 3.6e−27`, far inside
the margins `3.5e−22` (lower) and `6.5e−22` (upper). Sage gives `β* = 137.035999083999997850019345962678786…`, the
thesis's value (§6.5.1, line 1540).

## Constants: `B₂(167)` invariants and framework definitions

Read off the tree's `B167` and proved here: `σ_k` (all `k ≤ 16`), `H = 15`, `n_c = 3` (the photon eigenvalue),
`N_{B₆} = Tr T₆₄ = 144`, the golden pair's trace `r = −1`, `b = |r² − 8| = 7`, `σ₁^{(b)} = 2`, `L₈ = 47`, `e₁ = n_c = 3`.

Framework definitions, stated as definitions (the thesis takes them as framework numbers: Theorem 6.5 lines 1486–1487
and 1542, line 50):

* `S = 5` ("the framework integer `S = 5`", Chapter 4 line 284). The thesis also says the discriminant of the vacuum
  polynomial is `S` and `n_c² + σ₁² = S²` (Chapter 4 lines 7352–7353); both are proved (`S_facts`) but are not used to
  define `S`.
* `Z_A = 12` (the FCC kissing number, Chapter 4 line 7446). It enters the right-hand side only as `Z_A²`, and
  `Z_A² = N_{B₆}` is proved (`ZA_sq`), so the slot `−(Z_A² + 1)` equals `−(N_{B₆} + 1)`, a `B₂(167)` invariant
  (`rhs_slots`).
* The base `240 = |Φ(E₈)|` (line 50: the one input not read off `B₂(167)`).
* The `8` in `b = |r² − 8|` is the thesis's definition as written (§6.2.3 reads `r² − 8` as the discriminant of
  `μ² − rμ + 2`); it is transcribed, not derived.

Readings recorded as definitions, from the thesis's words: `σ₁^{(b)}` is defined as `σ₁ − n_c − r`, the trace off the
photon and the golden pair; that this is the trace on the factor `Q₁₂` (orbit b, 167.2.a.b, the thesis's "a₂ traces of
167.2.a.b", line 53) uses the factorization `(x − 3)(x² + x − 1)Q₁₂`, computed in Sage and matched to LMFDB, not proved
in Lean. `L₈` is defined as `Tr G⁸`, the golden pair's eighth power sum; that it is the Lucas number `L₈` is the identity
`(1/φ)⁸ + φ⁸ = L₈`, not proved here. `e₁` is `n_c`.

## What is proved, and what is only computed or an identification

Proved in Lean (kernel-checked): everything in the three tables, including `det A = −768`, the uniqueness of `c` over
`ℚ` and `ℤ`, `δ`'s exact value, the self-map and contraction of the full map, uniqueness of the fixed point on all of
`β > 3`, and the enclosure to 21 decimal places.

Computed, not proved here (receipt `compute/receipts/2026-12-14_alpha_digits/`, VERDICT: positive, 27 checks):

* `F(x) = (x − 122 − δ)P(x) − xP'(x)`, `P` the characteristic polynomial: degree 16, `(240⁸/2)F` integral, irreducible
  over `ℚ`, exactly one real root above 3, the fixed point. The optional Lean statement (`F` of degree 16 and `β*` its
  root) is not done: it needs `P` as an explicit integer polynomial in Lean, i.e. `det(xI − B₂(167))` over `ℤ[x]` or
  Newton's identities from `σ₁, …, σ₁₅`, and neither is cheap. The enclosure does not need it.
* `Q₁₂` irreducible; the factorization `(x − 3)(x² + x − 1)Q₁₂`; its agreement with LMFDB's `T₂` polynomials.
* `β*` to 60 digits; `f'(β*) = −2.5218e−4`; the Smith diagonal of `A`, (1, 1, 1, 1, 2, 2, 8, 24).

Identification, not proved (thesis lines 112–115): that this fixed point is the physical inverse fine-structure
constant.

## Comparison with data (neutral)

`β* = 137.035999083999997850019…`.

| value | `β*` minus it | in its standard uncertainties |
|---|---|---|
| CODATA 2018, 137.035999084(21) | −2.15e−15 | −1.0e−7 |
| CODATA 2022, 137.035999177(21) | −9.30e−8 | −4.4 |

No measured number enters the Lean or the receipt's checks.
