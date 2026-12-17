# gap_survival: the thesis's gap and α facts at level 167, read through the boost (2026-12-14)

Tom, 2026-12-14: "put it all in the tree". For §5 (added the same day through the coordinator): "the banach.
contraction".

The Lean is in the tree, not here: `Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean`, module
`Vendor.Whole.Dec14.GapSurvival.GapSurvival`, namespace `RH.GapSurvival`. Not yet in `Vendor.lean` (a shared file; the
parent session adds it). It imports `RH.BoostRotation` (Dec13), `RH.HorizonHecke` and `RH.Exchange167` (Dec14),
`Vendor.Nov01.Ramanujan167`, `Vendor.Nov02.EsTower` (for `L167_ramanujan_abs`) and `Vendor.Whole.Nov11.FiniteMassGap`
(for `finite_massGap`), and Mathlib. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Checked with `lake env lean` and
built with `lake build Vendor.Whole.Dec14.GapSurvival.GapSurvival`; `Axioms.lean` here prints the axioms of its 109
theorems into `axioms.out`: every one is within `[propext, Classical.choice, Quot.sound]`. No `sorry`, no `axiom`, no
`native_decide`; the kernel checks (`decide +kernel`) are the `q = 3` certificate, `mass167 > 0` and the photon's column
sums.

`L167_ramanujan_abs`: the `Theorems.Thm_RH_EsTower_L167_ramanujan_abs` module has no `.olean` in this build, so the
module uses `RH.EsTower.L167_ramanujan_abs_vendored` (module `Vendor.Nov02.EsTower`), which is the proof the `Theorems`
stub points to (`Solutions/S_RH_EsTower_L167_ramanujan_abs.lean`). Same statement.

## Sources

`new-physics/thesis_final` (`scratchpad/np/thesis_final/` in this session):

* Chapter 15 (`15_self_energy_synthesis/chapter.md`), lines 100–118: the gap `d(q) = (√q − 1)²`, the table of top cusp
  values (2.639 at `q = 2`, 3.365 at `q = 3`), "gap survival" with minimum normalised gaps 0.060, 0.147, 0.262, 0.353.
* Chapter 15 §15.10.9, lines 1417–1456: the heat-kernel state `ρ_t`, the Perron projector, and
  `1 − Tr(ρ_t P_E) ≤ (H_p − 1)e^{−dt}`; the remark that a uniform limit needs `dt(p) − log H_p → ∞`.
* `THE_PICTURE_2026-09-06.md` line 301 (Chapter 11's coordinate `λ = 2^s + 2^{1−s}`; muon and tau at `s = 7.6918`,
  `11.7637`, "beyond `s = 1` … every factor of `det(I − uB)` is strictly positive") and line 316 (the Ward zero
  `u = 1/3`, `u_τ < u_μ < α < 1/3`).
* Chapter 10 (`10_sm_lagrangian/chapter.md`) line 1329 ff.: the Wilson determinant `det(I − κB)`, `κ_c = 1/(q + 1) =
  1/3`, the Ward factor `1 − 3u = 1 − κ/κ_c`.
* Chapter 6 §6.1.1 (`06_alpha/chapter.md`) lines 119–165: the Banach map `β ↦ 137 + Tr[B(βI − B)⁻¹] + δ`, the
  interval `[135, 138]`, `σ_k ≤ 15·3^k`, `K = 45/132² = 5/1936`.
* The reader's notes: `../thesis_dig/scratch/constants/side_checks.py` (gap survival against the floor `1 − sech η_q`,
  lepton rapidities) and `../thesis_dig/scratch/gauge/checks.py`.
* The tree: `RH.BoostRotation` (`decay_ratio`, `decay_le_time_dilation`, `gap_ge`, `heckePow`, `heckePow_vacuum`,
  `angle_of_ramanujan`, `cosh_rapidity`, `vacuum_eq`), `RH.HorizonHecke` (`matter_le_hecke`, `hecke_min`,
  `degree_four`, `degree_three`), `RH.Exchange167` (`cuspMat`, `rowsum_two`, `photon_balance_two`, `mass_sum`),
  `RH.Thesis.Framework.Brandt` (`B167`, `B3_167`, `nb6_is_144`, `b167_trace`, `b167_sq_trace`, `b167_four_trace`),
  `RH.Thesis.Ramanujan167` (`brandt167 = B167`, `mass167`, `qform_ldl_nonneg`, `map_ldl`),
  `RH.EsTower.L167_ramanujan_abs_vendored`, `RH.YMDictionary.finite_massGap`.

## Theorems

| Theorem | Statement |
|---|---|
| **§1 gap survival** | |
| `gap_floor_eq`, `gap_floor_pos` | `(√q − 1)²/(q + 1) = 1 − sech η_q`, positive for `q ≠ 1` |
| `normalised_gap_ge` | under Ramanujan `|λ| ≤ 2√q`: `(q + 1 − λ)/(q + 1) ≥ 1 − sech η_q` |
| `floor_two`, `floor_three` | `1 − sech η₂ = 1 − 2√2/3`, `1 − sech η₃ = 1 − √3/2` |
| `IsCuspEigen` (def), `B167_eq_brandt`, `ramanujan_two` | a cusp eigenpair at 167 (nonzero real eigenvector, mass-orthogonal to the photon); the tree's two copies of `B₂(167)` agree; `|λ| ≤ 2√2` (the tree's `L167_ramanujan_abs`) |
| `gap_survival_two` | every cusp eigenvalue of `B₂(167)`: `(3 − λ)/3 ≥ 1 − 2√2/3 > 0` |
| `matter_colder_two` | every cusp eigenvalue of `B₂(167)` is `≤ λ(ρ)` for every AdS₅ horizon, in particular `≤ T_min`, `λ = 2√2` |
| `qform_gen`, `map_form`, `N3_ldl`, `D3_nonneg` | the `q = 3` certificate: `83·M(12 − B₃²) + 4 m mᵀ = L D Lᵀ`, `D ≥ 0`, kernel-checked |
| `ramanujan_three_sq`, `ramanujan_three` | every cusp eigenvalue of `B₃(167)`: `λ² ≤ 12`, `|λ| ≤ 2√3` (new: the tree had no `q = 3` Ramanujan) |
| `gap_survival_three`, `matter_colder_three` | `(4 − λ)/4 ≥ 1 − √3/2 > 0`; below `T_min` of every AdS₄ hole |
| **§2 the α domain** | |
| `exists_rapidity` | every `x ≥ 2√q` is `2√q cosh η`, `η ≥ 0` |
| `decay_ratio_at`, `decay_ratio_at_vacuum` | `decay_ratio` at any boost: `2√q cos θ/(2√q cosh η) = cos θ/cosh η`; at `η_q` it is the tree's |
| `mode_factor`, `ward_factor` | `1 − λ/x = 1 − cos θ/cosh η_x`; `1 − (q + 1)/x = 1 − cosh η_q/cosh η_x` |
| `below_critical_iff`, `ward_factor_pos_iff` | `u = 1/x < κ_c = 1/(q + 1)` iff `η_x > η_q` iff the Ward factor is positive (`q ≥ 1`, `η_x ≥ 0`) |
| `cusp_factor_bounds`, `one_sub_sech_pos`, `cusp_factor_pos` | under Ramanujan `1 − sech η_x ≤ 1 − λ/x ≤ 1 + sech η_x`; the floor is positive for `η_x ≠ 0`, so on the α domain |
| `spectral_rapidity`, `alpha_domain_spectral` | `q^s + q^{1−s} = 2√q cosh((2s − 1)η_q)`; for `q > 1`, `s ≥ ½`: sub-critical iff `s > 1` |
| `alpha_domain_two`, `alpha_domain_two_x`, `cusp_angle_two` | at 167, `η_x > η₂`: `u < 1/3`, Ward factor `> 0`, every cusp factor `≥ 1 − sech η_x > 0`; in `x`: for `x > 3` every cusp factor `≥ 1 − 2√2/x > 0`; each is `1 − cos θ/cosh η_x` with `λ = 2√2 cos θ` |
| `alpha_domain_three` | the same for `B₃(167)`, `κ_c = 1/4` |
| **§3 concentration** | |
| `partition`, `gibbs`, `doublingDefect` (defs) | `Z(t) = Σ e^{−tE_i}`, `ρ_t(i) = e^{−tE_i}/Z(t)`, `p(t) = 2 log Z(t) − log Z(2t)` |
| `partition_eq`, `one_le_partition`, `partition_pos`, `partition_sub_one_le` | with one zero energy and the rest `≥ d`, `t ≥ 0`: `1 ≤ Z(t) ≤ 1 + (H − 1)e^{−dt}` |
| `gibbs_vacuum`, `gibbs_sum` | `Tr(ρ_t P_E) = 1/Z(t)`; `Σ ρ_t(i) = 1` |
| `concentration`, `concentration_exp` | `1 − Tr(ρ_t P_E) ≤ (H − 1)e^{−dt} ≤ e^{−(dt − log H)}` |
| `purity`, `doublingDefect_eq` | `Tr ρ_t² = Z(2t)/Z(t)²`; `p(t) = −log Tr ρ_t²`, the collision entropy |
| `partition_two_le`, `doublingDefect_nonneg`, `doublingDefect_le` | `Z(2t) ≤ Z(t)²`; `0 ≤ p(t) ≤ 2(H − 1)e^{−dt}` |
| `not_parallel`, `massGap_energies`, `massGap_concentration` | from `finite_massGap` on any Brandt level and prime `ℓ ∤ p`: a linearly independent family of eigenvectors of `H_ℓ` with the vacuum at `i₀` has energies `0` at `i₀` and `≥ (√ℓ − 1)²` elsewhere, so the three bounds hold with `d = (√ℓ − 1)²` |
| `photon_mulVec`, `photon_vecMul_cast`, `perp_of_ne_three`, `eigen_three_photon` | at 167: `B 1 = 3·1`, `m B = 3 m`; an eigenvector with `λ ≠ 3` is a cusp vector; the `3`-eigenspace is the photon line (from Ramanujan) |
| `energies_167`, `concentration_167` | at 167, for a linearly independent family of real eigenvectors of `B₂(167)`: the energies `3 − λ_i` and the three bounds with `d = (√2 − 1)²` |
| **§4 the α backbone** | |
| `heckeSeq`, `heckeMat` (defs), `heckePow_eq_heckeSeq`, `heckeSeq_cast` | Hecke's recursion in any commutative ring, on scalars and matrices; it is `heckePow` over `ℝ` |
| `heckePow_six`, `heckeMat_six`, `heckeMat_four` | `p₆(λ) = λ⁶ − 10λ⁴ + 24λ² − 8`; on matrices; `p₄ = T⁴ − 6T² + 4` |
| `heckeMat_rowsum` | if `T`'s rows sum to `r`, `p_k(T)`'s rows sum to `p_k(r)` |
| `cuspMat_sub`, `cuspMat_smul`, `cuspMat_one`, `cuspMat_mul` | `RH.Exchange167.cuspMat` is linear, unital, and multiplicative when the left factor has constant row sums |
| `trace_eq_add_trace_cuspMat`, `cuspMat_heckeMat`, `trace_heckeMat_split` | `Tr A = s + Tr(A | cusp)`; `p_k` commutes with the cusp; `Tr p_k(T) = p_k(r) + Tr p_k(T | cusp)` |
| `trace_p6_two`, `vacuum_p6`, `alpha_backbone_split` | `Tr p₆(B₂(167)) = 144` (`nb6_is_144`) `= 127 + 17`: the vacuum's `p₆(3) = 1 + 2 + ⋯ + 64` and the cusp's 17 |
| `trace_p4_two` | `Tr p₄(B₂(167)) = 38` |
| **§5 the α Banach fixed point** | |
| `scale_ratio`, `resolvent_term`, `resolvent_vacuum` | `λ/(x − λ) = cos θ/(cosh η_x − cos θ)` at `x = 2√q cosh η_x`, `λ = 2√q cos θ`; vacuum `cosh η_q/(cosh η_x − cosh η_q)` |
| `resolvent_boost`, `resolvent_boost_of_ramanujan` | the resolvent over a spectrum `{q + 1} ∪ {λ_a}` (finite sums), with angles given or obtained from Ramanujan |
| `alphaMap`, `contractionConst` (defs), `term_lipschitz`, `alphaMap_lipschitz` | `f(β) = c + Σ λ_i/(β − λ_i)`; for `x, y ≥ x₀ >` every `λ_i`: `|f(x) − f(y)| ≤ K|x − y|`, `K = Σ|λ_i|/(x₀ − λ_i)²` |
| `above_photon_iff`, `poles_below_iff` | `q + 1 < 2√q cosh η₀` iff `η₀ > η_q`; with the vacuum and Ramanujan cusp, every pole is below `x₀` iff `η_{x₀} > η_q` |
| `banach_Icc` | a self-map of `[a, b]` with Lipschitz `K < 1` has exactly one fixed point there and the iterates from every start converge to it (Mathlib's `ContractingWith`) |
| `trace_resolvent_of_diag` | `B = P diag(d) Q`, `QP = 1`, `β ∉ d`: `Tr[B(βI − B)⁻¹] = Σ d_i/(β − d_i)` |
| `S167_herm`, `S167_mul_U`, `Q_mul_P`, `BR_mul_P`, `B167_diag`, `spec167_eigen` | `B₂(167)` is diagonalised over `ℝ`: its mass-symmetrisation is symmetric, `B = P diag(λ) Q`, each `λ_i` an eigenvalue with a real eigenvector |
| `abs_spec167_le`, `spec167_le` | every eigenvalue of `B₂(167)` has `|λ| ≤ 3` (photon, or cusp under Ramanujan) |
| `alpha167` (def), `alpha167_eq_trace` | `f(β) = 137 + Σ λ_i/(β − λ_i) = 137 + Tr[B₂(167)(βI − B₂(167))⁻¹]` for `β > 3` (`δ = 0`) |
| `abs_term_le`, `alpha167_maps`, `contraction167_le`, `alpha167_lipschitz` | `f` maps `[135, 138]` into itself; `K ≤ 15·3/132² = 5/1936` |
| `trace_conj`, `sum_spec167`, `sum_sq_spec167`, `term_expand`, `abs_tail_le`, `alpha167_expand` | `Σλ = 4`, `Σλ² = 50`; `|f(β) − (137 + 4/β + 50/β²)| ≤ 405/(β²(β − 3))` |
| `alpha167_window_maps` | `f` maps `[137.0315, 137.0322]` into itself |
| `alpha_fixed_point_167` | `f` has exactly one fixed point `β*` in `[135, 138]`, the iterates from every start there converge to it, `β* = 137 + Tr[B(β*I − B)⁻¹]`, `β* ∈ [137.0315, 137.0322]`, and `β* = 2√2 cosh η` with `η > η₂` |
| `alpha167_boost_terms` | at `β = 2√2 cosh η`, each term of the resolvent is the vacuum's `cosh η₂/(cosh η − cosh η₂)` or a cusp `cos θ/(cosh η − cos θ)` |
| `sum_const_fin15`, `mass167_pos_real`, `sqm_pos`, `sqm_mul_self` | bookkeeping |

## Proved, cited, identified

**Proved here.** Everything in the table, from the tree's matrices and theorems. New data: only `L3`, `D3`, the `q = 3`
certificate (`compute/sage/gap_survival/ldl_three.py` computes it from the tree's `B3_167`, `mass167`; the kernel checks
it). New proofs of facts the tree did not have: Ramanujan for `B₃(167)`; the diagonalisation of `B₂(167)` over `ℝ`; the
resolvent trace as an eigenvalue sum; the uniqueness of the vacuum at 167; the multiplicativity of `cuspMat`.

**Cited (the tree's).** Ramanujan for `B₂(167)` (`L167_ramanujan_abs`, from the sealed `brandt167_ramanujan`
certificate); `finite_massGap`; `nb6_is_144` and the traces `σ₁ = 4`, `σ₂ = 50`, `σ₄ = 278`; `matter_le_hecke`.

**Identifications, not proved.** That the Gibbs state of `L = 3I − B` is a physical state, `t` a physical time, or `p(t)`
a physical quantity (the thesis says the same, §15.10.9). That `u = κ` is the lepton hopping parameter and `x = 137.036,
206.77, 3477.2` are `α⁻¹` and the lepton mass ratios (the receipt evaluates them, no theorem uses them). That the fixed
point of `f` is `α⁻¹`: Chapter 6 adds `δ` (the "vacuum digits") to reach 137.0359990840; here `δ = 0` and the fixed point is
137.0318670267… (Sage), certified only to `[137.0315, 137.0322]`. "Hotter than Hawking–Page": `RH.HorizonHecke` puts the
Hawking–Page point at the Hecke value `q + 1`; `η_x > η_q` is the statement that `x` lies above it.

## What was not done, and limits

* **Gap survival at other levels.** The thesis's "59 primes at `q = 2`, min gap 0.060" is a sweep over levels; here only
  level 167. The bound `normalised_gap_ge` is general, but each level needs its own Ramanujan certificate.
* **`q = 5, 7`.** Not done: the tree has no `B₅(167)`, `B₇(167)`.
* **"f is a contraction exactly when η_x > η_q".** Proved: the hypothesis of the Lipschitz bound (every pole below `x₀`)
  holds iff `η_{x₀} > η_q` (`poles_below_iff`). Not proved: that `f` fails to be a contraction on any interval reaching
  below `q + 1` (true because the vacuum pole `q + 1` is then inside, but no theorem states the unboundedness).
* **Uniqueness on all of `β > 3`** (Chapter 6's Theorem 6.5) is not proved here; uniqueness is on `[135, 138]`.
* **The window.** `[137.0315, 137.0322]` uses `σ₁`, `σ₂` and the bound `|λ| ≤ 3`; a tighter window would need `σ₃ = 34`
  in the expansion. Not attempted; the coordinator called the window optional.
* **The contraction at the fixed point**, `f'(β*) = −0.000252`, is in the receipt (Sage), not proved; the proved constant
  is the uniform `5/1936 ≈ 0.00258` on `[135, 138]`.
* **The orbit split of the cusp's 17** (golden pair 4, orbit b 13) is numerical (receipt); the factorisation
  `charpoly(cusp) = (X² + X − 1)·Q_b` is not proved in the tree.
* **The name `nb6`.** The tree's `nb6_is_144` docstring calls 144 the closed non-backtracking 6-walk count. Its
  polynomial `B⁶ − 10B⁴ + 24B² − 8` is Hecke's recursion `a₂ = λ² − 2` (the operator `T_{2⁶}`), not Ihara–Bass's
  (`A₂ = B² − 3`); the non-backtracking polynomial is `A₆ = p₆ − p₄`, trace `144 − 38 = 106` (`trace_p4_two`; the
  receipt computes `Tr A₆ = 106` directly). The task's reading ("144 is `Tr p₆(B)`, `p₆ = heckePow 2 · 6`") is the
  correct one; the docstring's label is not.

## Receipt

`compute/receipts/2026-12-14_gap_survival/` (`RUN.md`, `RESULTS.md`, `log.txt`), script
`compute/sage/gap_survival/gap_survival.py`, generator `compute/sage/gap_survival/ldl_three.py`. VERDICT: positive,
69 checks, 0 failures. It reads the matrices from the tree's Lean sources and the certificate from this module.
