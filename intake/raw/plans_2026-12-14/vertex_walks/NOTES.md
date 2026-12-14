# vertex_walks: closed walks at a vertex of a Brandt graph — the ballot expansion, the universal start, photon and matter (2026-12-14)

Tom, 2026-12-14: "put it all in the tree"; for this module, "Yes, build them".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/VertexWalks/VertexWalks.lean`, module
`Vendor.Whole.Dec14.VertexWalks.VertexWalks`, namespace `RH.VertexWalks`. It imports `RH.GapSurvival` (and through it
`RH.BoostRotation`, `RH.Exchange167`), `RH.ClassGaugeBridge` and the tree's `Definitions.Def_RH_Thesis_Cert83` (`B₂(83)`).
It is not yet imported by `Vendor.lean` (a shared file; the parent session adds it). Pin: rh-lean's (Lean v4.33.1,
Mathlib `0df444a`). Built with `lake build Vendor.Whole.Dec14.VertexWalks.VertexWalks`; `Axioms.lean` here prints the
axioms of its 56 theorems into `axioms.out`: 53 are `[propext, Classical.choice, Quot.sound]`, `ballot_succ_succ` is
`[propext]`, `ballot_zero` and `ballot_succ` use none. No `sorry`, no `native_decide`; the finite checks are
`decide +kernel`. Numerical receipt: `compute/receipts/2026-12-14_vertex_walks/` (VERDICT: confirmed), script
`compute/sage/vertex_walks/vertex_walks.py`.

## Sources

- `new-physics/fresh_start` (github.com/latticedefect/new-physics @ `43fd40e`, read from the local clone):
  - `67_kinematic_is_in_lagrangian_2026-05-27.md`: line 16 (`M_k = −(Bᵏ)₀₀` at vertex 0), lines 21–32 (the table
    `1, 1, 3, 5, 15, 29, 91, 189` at 167), line 29 (`15 = H(167)`).
  - `68_session_synthesis_2026-05-27.md`: lines 50–51 (the correlator), 55–60 (`H(p)` per level, `H(263) = 13` at
    line 59), 62–74 (walk table at 167, 197, 263, 349, `k ≤ 8`), 76 ("universal … divergence at k = 5"), 79 (the
    photon channel `M_k^Eis(p) = −3ᵏ/H(p)`).
  - `69_missing_piece_loop_hierarchy_2026-05-27.md`: lines 14–23 (`H(263) = 13` at line 20), 27–42 (walk table, `k ≤ 9`),
    44 ("identical for k ≤ 4 … diverge at k = 5"), 48–57 (photon closed form `−3ᵏ/H(p)`, `−1/15` at 167), 95.
  - `70_final_session_synthesis_2026-05-27.md`: line 30 (summary of the same).
- The 2026-12-14 reader: `intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md` line 15 (item 3) and lines 114–117;
  its Sage checks `walks.py` (walk counts at 167, 197, 263, 349; the CG-universal sequence; the Eisenstein part with
  `π₀ = 3/83` and the bound `(1 − π₀)(2√2)ᵏ`, lines 19–47) and `checks2.py` (§4, lines 21–25: `Tr T_{2^k}` on
  `M₂(Γ₀(167))`; its other sections belong to other items of the reader). Every number in `walks.py` and `checks2.py` §4
  was re-derived in the receipt; none was copied.
- The built tree: `RH.GapSurvival` (`heckeMat`, `heckeSeq`, `S167_herm`, `B167_diag`, `spec167`, `spec167_eigen`,
  `eigen_three_photon`, `perp_of_ne_three`, `ramanujan_two`), `RH.BoostRotation` (`heckePow_rotation`, `su2Char`,
  `rapidity`, `cosh_rapidity_two`), `RH.ClassGaugeBridge` (`clebschGordan`, the step of `su2Char_one_pow`),
  `RH.Exchange167` (`eichler_mass`, `pi167`, `w`, `mass_sum`), `RH.Thesis.Framework.Brandt.B167`,
  `RH.Thesis.Cert83.brandt`.

## What it says

`c(k, j) = walkCoeff q k j = m(k, j) q^{(k−j)/2}` if `j ≤ k` and `k − j` is even, else 0;
`m(k, j) = ballot k ((k − j)/2) = C(k, (k−j)/2) − C(k, (k−j)/2 − 1)` (`mult`); `universalWalk q k = Σ_j c(k, j)`.

| Theorem | Statement |
|---|---|
| `ballot_succ_succ`, `ballot_central` | Pascal for `b(k, i) = C(k, i) − C(k, i − 1)`; `b(2i + 2, i + 1) = b(2i + 1, i)` |
| `walkCoeff_even`, `walkCoeff_odd`, `walkCoeff_of_lt`, `walkCoeff_self`, `walkCoeff_succ_self`, `walkCoeff_zero_left`, `cases_kj` | the coefficient on each parity class |
| `walkCoeff_succ_zero`, `walkCoeff_succ_succ` | `c(k + 1, 0) = q c(k, 1)`, `c(k + 1, j + 1) = c(k, j) + q c(k, j + 2)` |
| `pow_eq_sum` | in any `R`-algebra, if `U₀ = 1`, `U₁ = T`, `U_{k+2} = T U_{k+1} − q U_k`, then `Tᵏ = Σ_{j ≤ k} c(k, j) U_j` |
| `pow_eq_sum_heckeMat`, `pow_eq_sum_heckeSeq` | the same for `GapSurvival.heckeMat q T` (any square matrix) and `heckeSeq q λ` |
| `ballot_expansion` | **`Tᵏ = Σ_{j ≤ k, k − j even} m(k, j) q^{(k−j)/2} T_{p^j}`**, every square matrix over a commutative ring, every `q` |
| `mult_eq`, `walkCoeff_eq_mult`, `mult_zero_left` | `m(k, j)` is the ballot number (0 off parity); `c(k, j) = m(k, j) q^{(k−j)/2}` |
| `mult_succ_succ`, `mult_succ_zero` | the tensor rule `½ ⊗ j/2 = (j + 1)/2 ⊕ (j − 1)/2`, `½ ⊗ 0 = ½` |
| `ballot_nonneg`, `mult_nonneg` | the multiplicities are counts |
| `mult_table` | rows `k = 0..8` (decide) |
| `su2Char_one_pow` | `χ₁(θ)ᵏ = Σ_j m(k, j) χ_j(θ)`: the decomposition of `(spin ½)^{⊗k}` |
| `diag_pow_eq` | `(Tᵏ)_vv = Σ_j c(k, j) (T_{p^j})_vv` |
| `vertex_universal` | **while `(T_{p^j})_vv = 1` for `1 ≤ j ≤ k`, `(Tᵏ)_vv = Σ_j m(k, j) q^{(k−j)/2}`** |
| `vertex_departure` | `(Tᵏ)_vv = universalWalk q k + Σ_j c(k, j)((T_{p^j})_vv − 1)` |
| `universalWalk_two` | at `q = 2`: `1, 1, 3, 5, 15, 29, 87, 181, 543` for `k = 0..8` (decide) |
| `hecke_diag_167`, `hecke_diag_167_le_five` | `(T_{2^j})₀₀` on `B₂(167)`, `j ≤ 9`: `1, 1, 1, 1, 1, 1, 5, 9, 13, 33` (decide) |
| `walks_167` | `(Bᵏ)₀₀` at 167, `k ≤ 9`: `1, 1, 3, 5, 15, 29, 91, 189, 611, 1341` (decide) |
| `departure_167` | universal for `k ≤ 5`; `T₆₄(0,0) = 5`; `(B⁶)₀₀ = 91 = 87 + m(6, 6)(5 − 1)` |
| `hecke_diag_83`, `fifteen_at_83` | at 83 (8 classes): `(T_{2^j})₀₀ = 1, 1, 1, 1, 1, 5`, so `(B⁴)₀₀ = 15`; `(B⁵)₀₀ = 33 ≠ 29` |
| `fifteen_not_class_number` | `(B⁴)₀₀ = 15` at 167 (15 classes) and at 83 (8 classes) |
| `BR_pow`, `P167_apply`, `Q167_apply`, `U_mul_star`, `row_orth` | `Bᵏ = P diag(λᵏ) Q` in the mass-symmetrised basis; `U` orthogonal |
| `walk_spectral`, `weight_sum` | `(Bᵏ)₀₀ = Σ_i U₀ᵢ² λᵢᵏ`, `Σ_i U₀ᵢ² = 1` |
| `photon_col`, `matter_col`, `sqm_sq_sum` | a photon column is `c·M^{1/2}1`; a matter column is orthogonal to `M^{1/2}1`; `Σ m = 83` |
| `photon_weight` | **the photon's weight at vertex 0 is `3/83`** |
| `walk_split` | **`(Bᵏ)₀₀ = 3ᵏ·3/83 + matter k`**, `matter k = Σ_{λᵢ ≠ 3} U₀ᵢ² λᵢᵏ` |
| `matter_weight`, `abs_spec_matter` | the matter weighs `80/83 = 1 − π₀`; each matter `|λ| ≤ 2√2` (Ramanujan) |
| `matter_bound` | **`|matter k| ≤ (80/83)(2√2)ᵏ`** |
| `sech_two`, `matter_over_photon` | `sech η₂ = 2√2/3`; **matter over photon `≤ (80/3) sechᵏ η₂`** |
| `photon_weight_eichler` | `π₀ = (1/w₀)/Σ(1/wᵢ) = 3/83 = pi167 0`, `≠ 1/15`; `1 − π₀ = 80/83`; `(1 − π₀)/π₀ = 80/3` |
| `photon_matter_167` | the four together |

## Proved, and what is only an identification

Proved, with no hypotheses beyond the tree: the ballot expansion for every square matrix and every `q` (formal, by
induction from the recursion; `heckeMat` is `GapSurvival`'s, reused as is); the CG reading of `m(k, j)` (the tensor rule
and the `SU(2)` character identity); the universal start at any vertex of any graph; all values at 167 and 83; the
photon–matter split, the bound and the ratio at 167, from the tree's spectral decomposition and Ramanujan.

The constants, re-derived: `π₀ = 3/83` is `m₀/Σm = 3/83` with `mass167 = 6/w`, i.e. the Eichler weight
`(1/2)/(83/6)`. `80/83` is `1 − π₀`, the total matter weight at vertex 0 (the reader's `(1 − π₀)` is right). `80/3` is
`(1 − π₀)/π₀`. The ratio bound is `(80/83)(2√2)ᵏ/(3ᵏ·3/83) = (80/3)(2√2/3)ᵏ`.

Cited, not proved here: that `heckeMat 2 B` is Sage's `T_{2^j}` and that the tree's matrices are Sage's (receipt (1));
the walk numbers at 197, 263, 349 and their class numbers 17, 23, 29 (receipt; the tree has no Brandt matrix at those
levels); `H(263) = 23` (receipt; also `⌊263/12⌋ + 2`).

Identifications (names, not theorems): "photon" for the `λ = 3` (Eisenstein) part, "matter" for the cusp part, "time
dilation" for `sech η₂ = 2√2/3` (`RH.BoostRotation`), "Wilson–Dirac magnetic correlator" for `−(Bᵏ)₀₀` (the notes'
name; nothing here uses it).

## What it corrects

- "`(B⁴)₀₀ = 15 = H(167)`" (67 line 29): wrong. `15 = Σ_j m(4, j) 2^{(4−j)/2} = 2·4 + 3·2 + 1` at any vertex with
  `(T_{2^j})₀₀ = 1` for `j ≤ 4`. In Lean at 83 (8 classes); in the receipt at 197, 263, 349 (17, 23, 29 classes).
- "`H(263) = 13`" (68 line 59, 69 lines 20 and 95): wrong; `B₂(263)` has 23 classes.
- "universal for `k ≤ 4`, level-specific from `k = 5`" (68 line 76, 69 line 44), "local chirality block": the reason is
  `vertex_universal`, and the departure is where `(T_{2^j})₀₀` first exceeds 1: `k = 5` at 83 and 197, 6 at 167 and 349,
  8 at 263.
- the photon channel `3ᵏ/H(p)` (68 line 79, 69 lines 50–57): wrong. The photon part at vertex 0 is `3ᵏ·π₀` with `π₀`
  the vertex's Eichler weight, `3/83` at 167, not `1/15`; `(Bᵏ)₀₀/3ᵏ → 3/83` (receipt, `k = 60`).
- The walk tables themselves (68 lines 62–74, 69 lines 31–42) are right at all four levels (receipt).

## Readings, not proved

- Why `(T_{2^j})₀₀ = 1` for small `j` at 167 and 83: vertex 0 is `j = 1728`, its order contains `ℤ[i]`, and plausibly
  every element outside `ℤ[i]` has norm at least `(p + 1)/4`; then `(T_{2^j})₀₀ = #{x ∈ ℤ[i] : N x = 2^j}/4 = 1` while
  `2^j < (p + 1)/4` (42 at 167: `j ≤ 5`; 21 at 83: `j ≤ 4`). That matches both departures but is unchecked here.
- The bound `(80/3) sechᵏ η₂` is what Ramanujan alone gives; it is far from tight (the largest matter `|λ|` is 2.64, not
  2.83; receipt).
