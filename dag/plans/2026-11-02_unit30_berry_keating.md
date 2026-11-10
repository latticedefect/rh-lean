> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 30 — Berry–Keating on the throat, Lax–Milgram, the Lax–Phillips margin (2026-11-02; Tom, relayed: "okay but there is so much more stuff")

**One pass, statements and solutions together, by the vendored path of units 18–29.** No blind read-back, no Gate A stop for proved
work. Branch `node/unit30-berry-keating` from main 0fcc3b59. Ten modules, each vendored whole (five with their pasted duplicates left
out, §1); 92 nodes; 8 new bundles (46 frozen declarations); no change to `scripts/pipeline/`.

## 0. What it says

The ten files are the 2026-11-02 Berry–Keating work and two small neighbours.
* **The generator and the Mellin spectrum** (`BerryKeating`, `RH.BerryKeating`). `A f = u f′ + f/2` (`H = −iA = ½(xp + px)`) generates the throat flow (`hasDerivAt_dilate`) and is skew (`bk_skew`); the Mellin transform diagonalises the flow (`mellin_dilate`) and the multiplier has modulus one exactly on `Re s = ½` (`norm_exp_eigen`, `eigen_unitary_iff`); the ground state has Mellin spectrum `2^{1/4}Γℝ(s)/2` (`mellin_gaussian`, `mellin_xi`) and its integer dilates sum to `2^{1/4}/2 · Λ(s)` for `Re s > 1` (`tsum_mellin_xi_periodized`); the semiclassical count and density (`bk_area`, `bk_count`, `bk_density`).
* **Hilbert–Pólya, unbounded** (`BKOperator`, `RH.BerryKeating.Operator`). `eigenvalue_real_of_isSelfAdjoint`, and `riemannHypothesis_of_berryKeating`: a self-adjoint `A` with an eigenvector `−i(ρ − ½)` for every non-trivial zero gives Mathlib's `RiemannHypothesis`.
* **The zeros in the strip** (`BKTheta`, `.Theta`). `P(u) = Σ ξ(nu) = 2^{1/4}(ϑ(u²) − 1)/2`; for `0 < Re s < 1` the Mellin transform of `P − 2^{1/4}/(2u)` is `2^{1/4}/2 · Λ(s)` (`hasMellin_periodizedReg`), so `ζ(s) = 0 ↔ 𝓜P_reg(s) = 0` (`riemannZeta_eq_zero_iff_mellin_periodizedReg`); on the way, the strip form for any weak FE-pair (`hasMellin_strip`).
* **The spectral side of the throat** (`BKPlancherel`, `.Plancherel`). `1/√cosh x = (1/π)∫‖𝓜ξ(½ + it)‖² cos(xt) dt` (`throat_spectral`, with the `Γℝ` and `Γ` forms), `∫‖𝓜ξ‖² = π`, Parseval for `ψ`, `‖Γ(z)‖ ≤ Γ(Re z)`.
* **The density** (`BKDensity`, `.Density`). Stirling for `ψ` on `Re z = ¼` from the sealed digamma series, `k(τ) − log(τ/2π) → 0`, `k(τ)/2π − d/dE bkCount(τ) → 0`.
* **The boundary conditions** (`BKBoundary`, `.Boundary`). The Fricke reflection `R f(u) = u⁻¹f(u⁻¹)`: involution, isometry of the pairing, `R U_x = U_{−x} R`, `A R = −R A`, the sectors swapped; Dirichlet and Neumann data at `u = 1`; for `T = −i d/dv` on `C_c^∞` in `L²`: deficiency indices `(1,0)` on the half-line (`halfLine_ker_plus`, `halfLine_ker_minus`, `halfLine_adjoint_not_isSelfAdjoint`), `(0,0)` on `ℝ`.
* **The modular geodesic** (`BKModular`, `.Modular`). The dilation is translation along the imaginary axis (an isometry moving points by `|x|`), `R` is `S` (`S·ie^v = ie^{−v}`, `S D_x S⁻¹ = D_{−x}`, `fricke_dictionary`, `fricke_eq_slash`), the theta functional equation is derived from `jacobiTheta_S_smul`, `P_reg` is exactly Fricke-even and its Mellin spectrum is symmetric under `s ↦ 1 − s`, the axis meets the fundamental domain in `v ≥ 0`, odd functions vanish on the axis, and the stabilisers of `i` and `ρ` are cyclic of orders 4 and 6.
* **Heisenberg** (`BKHeisenberg`, `.Heisenberg`). The log-derivative of the Tate multiplier `Γℝ(s)/Γℝ(1−s)` on the critical line is the archimedean kernel (`logDeriv_tate_critical`), the multiplier is unitary there, Tate's equation for the Gaussians `e^{−πc²u²}` (`tate_gaussC`), `heis ξ = (1/π)∫ k ‖𝓜ξ‖²` (`heis_xi`) and on all dilates, `k` is monotone in `|t|`, `heis ξ ≥ ψ(¼) − log π`, dilation invariance of `heis`.
* **Lax–Milgram** (`LaxMilgram`, `RH.LaxMilgram`). A coercive continuous bilinear form on a real Hilbert space: an isomorphism, an operator with a margin, a squared norm.
* **The Lax–Phillips margin, a negative result** (`LPMargin`, `RH.LPMargin`). On resonance states the cusp flux is rank one (`flux_identity`), `Q_a(k_j) = (Re w_j − a)/(2 Re w_j)`, the literal margin form is indefinite for every `a > 0` whether or not RH holds (`margin_pair_neg`), and on the unitary line it has no diagonal (`margin_line`); plus the explicit formula for `φ′/φ` on `Re s > 1` and the split of its archimedean part into the even and odd Weil kernels (`arch_split`).

## 1. Sources

All ten are committed intake files on main, sorry-free. Each is vendored **whole**, minus the pasted duplicates described below.

| module | intake file | plan_commit | laid out | nodes |
|---|---|---|---|---|
| `Plans.Nov02.BerryKeating` | `intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean` | a5dbafdd | whole | 11 |
| `Plans.Nov02.BKOperator` | `.../berrykeating/BKOperator.lean` | 24718412 | whole | 2 |
| `Plans.Nov02.BKTheta` | `.../berrykeating/BKTheta.lean` | 72a9cb8d | whole | 8 |
| `Plans.Nov02.BKPlancherel` | `.../berrykeating/BKPlancherel.lean` | ae5c0c8c | minus `mellin_gaussian`, `mellin_xi` (25 lines) | 9 |
| `Plans.Nov02.BKDensity` | `.../berrykeating/BKDensity.lean` | 0226a145 | minus 11 declarations of unit 27's `ArchLogSharp` (149 lines) | 7 |
| `Plans.Nov02.BKBoundary` | `.../berrykeating/BKBoundary.lean` | 989381c4 | minus `bk`, `eigenvalue_real_of_isSelfAdjoint` (13 lines) | 13 |
| `Plans.Nov02.BKModular` | `.../berrykeating/BKModular.lean` | 4f5dc882 | minus 12 declarations of `BKBoundary`, `BKTheta` (67 lines) | 17 |
| `Plans.Nov02.BKHeisenberg` | `.../berrykeating/BKHeisenberg.lean` | 59d54587 | minus 29 declarations of `BerryKeating`, `BKPlancherel`, `ArchLogSharp` (229 lines) | 10 |
| `Plans.Nov02.LaxMilgram` | `intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean` | 8931fbe1 | whole | 3 |
| `Plans.Nov02.LPMargin` | `intake/raw/plans_2026-11-02/lp_margin/LPMargin.lean` | 4cba156e | whole | 12 |

**Config `scripts/pipeline/units/unit30.json`.** `scoped_context: true`, `namespace_renames` below, no `open_statements`, no `reuse`.

**Deduplication (units 28 and 29's device).** The BK files copied definitions and lemmas from each other. A declaration of a later file is left out (config `spans`) only if
(i) the owner has a declaration of the same name whose text, comments stripped and whitespace normalised, is identical, with the qualification prefixes `RH.Thesis.Throat.`, `HurwitzZeta.`, `RH.Thesis.` dropped and `lemma`/`theorem` read alike (a qualified name and its opened short form elaborate to the same constant),
(ii) every declaration of the later file it mentions is itself left out.
The laid-out module then imports the owner (config `preamble`) and one source patch opens the owner namespaces after its top `namespace` line (`open_owners`). Names the later file declares itself resolve first; every omitted name resolves to the owner's. Every step compiled with zero errors on the first lay-out, so the equivalence claimed in (i) was checked by the kernel.
* **Owners.** `mellin_gaussian`, `mellin_xi`, `mellin_dilate`, `bk` — `BerryKeating`; `eigenvalue_real_of_isSelfAdjoint` — `BKOperator`; `periodized`, `hasSum_xi_periodized`, `poleTerm`, `periodizedReg` — `BKTheta`; the 25 declarations of the log-variable ground state `ψ`/`r`/`specM` machinery (`psi`, `r`, `specM`, `fourier_psi`, `fourier_psi_eq_specM`, `norm_Gamma_le`, `norm_Gamma_quarter_le`, `norm_fourier_psi(_le)`, `integrable_*`, `continuous_*`, `rexp_neg_*`, …) — `BKPlancherel`; `fricke`, `logChart`, `logChart_fricke`, `IsEven`, `IsOdd`, `isEven_iff_logChart`, `isOdd_iff_logChart`, `fricke_dilate` — `BKBoundary`.
* **Across units: `BKDensity` and `BKHeisenberg` against unit 27's `ArchLogSharp`.** The 11 helper lemmas of the Stirling comparison that `digamma_fix/ArchLogSharp.lean` copied from `BKDensity.lean` (`midpoint_bound`, `summable_inv_sq_succ`, `tailB`, `tailB_term_le`, `summable_tailB_term`, `Gl`, `partial_sum_bound`, `hasSum_re_digamma`, `harmonic_real`, `tendsto_harm_sub`, `half_log_sub_log_bounds`) are verbatim equal to the copies in `ArchLogSharp` (comment-stripped text, equal `open Filter Topology`). `ArchLogSharp` is sealed and frozen on main (unit 27: `Vendor/Nov02/ArchLogSharp.lean`, `Def_RH_Plans_DigammaFix_ArchLogSharp` holds `tailB`), so `BKDensity` does not become the owner; it imports `Vendor.Nov02.ArchLogSharp`, opens `RH.Plans.DigammaFix.ArchLogSharp`, and the node statements `re_digamma_sub_half_log_le`, `re_digamma_sub_log_le`, `archKernel_sub_log_le` are stated over unit 27's frozen `tailB`. The three nodes themselves stay in `BKDensity` (a node must be defined in its own module, `type_of% @…_vendored`) and are proved again; `BKHeisenberg`'s `hasSum_re_digamma` goes to the same owner. `tendsto_tailB` and the rest of `BKDensity` are not in `ArchLogSharp` and stay.
* **Kept separate (copies differ).** `integrable_specM_sq` (`BKPlancherel`: the integrand carries a shift `e^{−ixt}`) and `integral_specM_sq` (`BKPlancherel`'s is proved from `throat_spectral 0`, `BKHeisenberg`'s from `parseval_pair`, a different proof) live in their own namespaces; `hasDerivAt_Gammaℝ` in `BKHeisenberg` and `LPMargin` differ by one proof line (`LPMargin`'s is also non-ASCII named, see below); `hasDerivAt_bkCount` (`BKDensity`) is `bk_density` of `BerryKeating` with the count a named definition `bkCount` instead of a lambda, a different statement. The `BKOperator`/`BKBoundary` pair of `eigenvalue_real_of_isSelfAdjoint` differs only in that `BKBoundary` writes the binders `{E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]` in the signature instead of a `variable` line; they elaborate to the same constant (as `HodgeHyp` did in unit 29) and the laid-out module compiles with the owner's.

**Renames.** `RH.Plans.{BerryKeating, LaxMilgram, LPMargin}` become `RH.{…}` (`RH.Plans.BerryKeating.{Operator, Theta, Plancherel, Density, Boundary, Modular, Heisenberg}` follow). A grep over `Definitions/`, `Theorems/`, `Vendor/`, `Solutions/`, `ForMathlib/`, `Certificates/`, `Refutations/` and `dag/nodes.yaml` found none of the new names (nor `RH.Plans.BerryKeating`) on main. The node short names are renamed `_vendored` over every module of the unit (whole identifier tokens), including the differing copies that happen to share a short name (`fricke_dilate` in `BKModular` is omitted; `integral_specM_sq`, `eigenvalue_real_of_isSelfAdjoint` and `hasSum_xi_periodized` copies in other namespaces are renamed in place and still compile).

**Imports.** All as the files have them: `BerryKeating`, `BKOperator`, `LaxMilgram` `import Mathlib`; the others `import Mathlib` or the Mathlib modules of `LPMargin`, and the sealed `Vendor.Nov01.Throat`, `Definitions.Def_RH_Thesis_WeilForm`, `Theorems.Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos` (checked one by one: all on main, sealed or frozen).

## 2. Frozen objects reused, not refrozen

`RH.Thesis.Throat.xi`, `dilate`, `dilateN` (`Def_RH_Thesis_Throat_Dilate`, reached through `Vendor.Nov01.Throat`), `RH.Thesis.archKernel` and `weilForm` (`Def_RH_Thesis_WeilForm`), the sealed digamma series `RH.DigammaSeries.hasSum_digamma_of_re_pos`, and unit 27's frozen `RH.Plans.DigammaFix.ArchLogSharp.tailB` (`Def_RH_Plans_DigammaFix_ArchLogSharp`). Nothing in the ten files restates them (`tailB` was pasted; see §1).

## 3. Nodes (92) and bundles (8 new)

| namespace | nodes |
|---|---|
| `RH.BerryKeating` (11) | `hasDerivAt_dilate`, `bk_skew`, `mellin_dilate`, `norm_exp_eigen`, `eigen_unitary_iff`, `mellin_gaussian`, `mellin_xi`, `tsum_mellin_xi_periodized`, `bk_area`, `bk_count`, `bk_density` |
| `RH.BerryKeating.Operator` (2) | `eigenvalue_real_of_isSelfAdjoint`, `riemannHypothesis_of_berryKeating` |
| `RH.BerryKeating.Theta` (8) | `periodized_eq`, `hasSum_xi_periodized`, `hasMellin_strip`, `hasMellin_thetaReg`, `hasMellin_periodized`, `hasMellin_periodizedReg`, `completedRiemannZeta_eq_mellin_periodizedReg`, `riemannZeta_eq_zero_iff_mellin_periodizedReg` |
| `RH.BerryKeating.Plancherel` (9) | `throat_spectral_exp`, `throat_spectral`, `integral_specM_sq`, `throat_spectral_gammaR`, `throat_spectral_gamma`, `fourier_psi_eq_specM`, `norm_Gamma_le`, `psi_parseval`, `throat_halfLine` |
| `RH.BerryKeating.Density` (7) | `re_digamma_sub_half_log_le`, `re_digamma_sub_log_le`, `tendsto_re_digamma_sub_log`, `archKernel_sub_log_le`, `archKernel_sub_log_tendsto`, `archKernel_div_sub_bk_tendsto`, `archKernel_div_sub_deriv_bkCount_tendsto` |
| `RH.BerryKeating.Boundary` (13) | `fricke_fricke`, `fricke_pairing`, `fricke_dilate`, `bk_fricke`, `bk_swaps_sectors`, `dirichlet_of_isOdd`, `neumann_of_isEven`, `halfLine_adjoint_eigen_plus`, `halfLine_ker_plus`, `halfLine_ker_minus`, `halfLine_adjoint_not_isSelfAdjoint`, `fullLine_ker_plus`, `fullLine_ker_minus` |
| `RH.BerryKeating.Modular` (17) | `dist_iy_dilate`, `diagMat_isometry`, `dilation_is_geodesic_translation`, `S_smul_axisPt`, `Sr_conj_diagMat`, `fricke_dictionary`, `fricke_eq_slash`, `evenKernel_inv_of_S`, `periodizedReg_isEven`, `mellin_fricke`, `mellin_periodizedReg_symm`, `axisPt_mem_fd_iff`, `dirichlet_on_axis`, `orderOf_S`, `orderOf_ST`, `stabilizer_I_eq_pow`, `stabilizer_rho_eq_pow` |
| `RH.BerryKeating.Heisenberg` (10) | `logDeriv_tate_critical`, `norm_tate_critical`, `tate_gaussC`, `heis_xi`, `heis_dilate_xi_eq_specQuad`, `archKernel_mono`, `archKernel_zero_le`, `archKernel_zero_le_heis_xi`, `specQuad_dilate`, `heis_dilate` |
| `RH.LaxMilgram` (3) | `lax_milgram`, `operator_of_coercive`, `norm_realisation_of_coercive` |
| `RH.LPMargin` (12) | `flux_identity`, `margin_eq`, `margin_single`, `margin_single_nonneg_iff`, `energy_pair_pos`, `margin_pair_neg`, `margin_line`, `energy_eq_integral`, `logDeriv_phi`, `logDeriv_phi_hasSum`, `digamma_duplication`, `arch_split` |

Left out of the node list, with the reason:
* **`bk`** (`BerryKeating`) is a `noncomputable def`; a node is a theorem. It is frozen in `Def_RH_BerryKeating`.
* **Three theorems with a non-ASCII name** (`hasDerivAt_Gammaℝ` in `BKHeisenberg` and in `LPMargin`, `norm_Gammaℝ_critical` in `BKHeisenberg`) are proved in the vendored modules but are not nodes (the repository's rule is an ASCII identifier for `Theorems/Thm_<id>.lean`; none was on the brief's list). They can be added if Tom wants the rule relaxed or the source renamed (`hasDerivAt_GammaR`).
* **Every other theorem of the ten files** is a helper in the vendored modules, not a node: only the declarations on the brief's list are nodes. Among them are some Tom may want as nodes: `fricke_selfAdjoint`, `fricke_norm_sq`, `fricke_cosh_dilate`, `even_odd_orthogonal`, `even_odd_decomp`, `logChart_bk_parity`, `evenExt_differentiableAt_iff`, `oddExt_continuousAt_imp`, `Top_dense`, `Top_symmetric`, `halfLine_adjoint_not_symmetric` (`BKBoundary`); `groundZ_fricke`, `periodized_fricke`, `S_sq`, `ST_cube` (`BKModular`); `hasMellin_corr`, `f_modif_eq` (`BKTheta`); `fourier_psi`, `integrable_fourier_psi` (`BKPlancherel`); `tendsto_tailB` (`BKDensity`).

**Bundles** (the closure of the nodes' statement dependencies under Stage 1 type and value dependencies **and** Stage 2 syntactic references; `closure3.py`):

| bundle | declarations | content |
|---|---|---|
| `Def_RH_BerryKeating` | 1 | `bk` (used by `BKBoundary`, which pasted it) |
| `Def_RH_BerryKeating_Theta` | 4 | `periodized`, `poleTerm`, `periodizedReg`, `thetaReg` (the first three used by `BKModular`) |
| `Def_RH_BerryKeating_Plancherel` | 2 | `psi`, `specM` (both used by `BKHeisenberg`) |
| `Def_RH_BerryKeating_Density` | 1 | `bkCount` |
| `Def_RH_BerryKeating_Boundary` | 20 | `fricke`, `IsEven`, `IsOdd`, `logChart`, the half-line operator (`testFns`, `dTest`, `toL2`, `Top`, `Thalf`, `Tfull`, `psiPlus`, `expC`) with the helper theorems the definitions use |
| `Def_RH_BerryKeating_Modular` | 6 | `iy`, `axisPt`, `diagMat`, `Sr`, `reflect`, `axisCoord` |
| `Def_RH_BerryKeating_Heisenberg` | 6 | `tate`, `gaussC`, `lnMoment`, `fhat`, `heis`, `specQuad` |
| `Def_RH_LPMargin` | 6 | `kpair`, `energy`, `bpair`, `margin`, `phi`, `archOdd` |

No node lies in any bundle's closure. The proofs of the helper theorems the definitions need are checked once, in `Definitions/`, and cut from the vendored modules.

## 4. Receipts

None. The ten files carry no external numbers used by Lean. `lp_margin/lpmargin_numerics.py` and `numerics_output.txt` are the author's paper-side checks of `VERDICT.md` (Blaschke-product agreement to 2%, growth of the projection norms); nothing in the Lean depends on them, they are not receipts of this repository (no proposal block, no receipt folder) and they are not claimed.

## 5. Pipeline

The stage was run in the untracked `work_unit30/` (unit 29's stage scripts with the paths edited, and a dedup analysis `dd2.py` that compares normalised declaration chunks of the intake files). Laid out and compiled at the pin with `-DautoImplicit=false`: 0 errors for all ten modules (warnings only: unused simp arguments and a variable in `BKBoundary`, two style hints in `LPMargin`). **No change to `scripts/pipeline/`.** The one new pipeline use is a source module importing a sealed *vendored* module of an earlier unit (`Vendor.Nov02.ArchLogSharp`) and opening its namespace; the stub generator keeps the `open` only when the imports provide the namespace, so statements over `tailB` import `Definitions.Def_RH_Plans_DigammaFix_ArchLogSharp` through the used-modules pass and open `RH.Plans.DigammaFix.ArchLogSharp`.

Then: `stubs_plan.py <stage>/run . --units unit30` wrote 92 stubs and 8 bundles; `lock-update.sh`; `vendor.py unit30 <stage>` wrote `Vendor/Nov02/{BerryKeating, BKOperator, BKTheta, BKPlancherel, BKDensity, BKBoundary, BKModular, BKHeisenberg, LaxMilgram, LPMargin}.lean`, the 92 solutions and the closing lines; `lock-update.sh` (1109 statements) and `mk_roots.sh` ran. Ledger: 92 node rows, 46 bundle-declaration rows (stage verified) and 9 rows for the left-out duplicates. `nodes.yaml`: 92 entries. A blueprint chapter, "Unit 30: Berry–Keating on the throat — generator, Mellin spectrum, absorption (Hartnoll), Plancherel, density, boundary conditions, Fricke = S, Heisenberg; Lax–Milgram; the Lax–Phillips margin (negative) (2026-11-02)", `c31_unit30_berry_keating.tex`, with 92 `\inputleannode`, added to `content.tex` after `c30_unit29_hodge_ladder`.

## 6. What this does not give

* **The Berry–Keating boundary condition is open.** `riemannHypothesis_of_berryKeating` takes the self-adjoint `A` and its eigenvectors as hypotheses; nothing here constructs them. The bare `H` on `L²` is self-adjoint with purely continuous spectrum `ℝ` (`eigen_unitary_iff`, `mellin_dilate`), so it has no eigenvectors. The boundary data and the space that would make the spectrum discrete and equal to the zeros are the open problem.
* **The half-line operator has deficiency indices `(1,0)`; von Neumann's theorem is cited, not formalised.** `halfLine_ker_plus`, `halfLine_ker_minus` and `halfLine_adjoint_not_isSelfAdjoint` are the data that theorem consumes (`T` symmetric, an `L²` eigenvector of `T†` for `i`, none for `−i`). The step to "no self-adjoint extension at all" is the cited theorem, as is "the full line is essentially self-adjoint". The Fricke gluing restores self-adjointness by doubling the space but cannot make the spectrum discrete.
* **Connes' realisation is the simplest form only**: `riemannZeta_eq_zero_iff_mellin_periodizedReg` is a restatement of the zeros as the vanishing of a Mellin transform on the strip, with no operator and no trace formula.
* **Tate's functional equation is for Gaussians only** (`tate_gaussC`); general even Schwartz functions, and the identity `heis g = (1/π)∫k‖𝓜g‖²` beyond the family `U_xξ`, are not proved (`heis_xi` avoids the functional equation through the self-duality `𝓕ξ = ξ`). The Heisenberg bound `heis ξ ≥ ψ(¼) − log π` is a lower bound; that the constant is the infimum over `L²` is not proved (Gaussians give the strictly larger `−γ − log 8π`). Plancherel for general `f ∈ L²` is a hypothesis of `heis_dilate`.
* **The Mellin–Plancherel statement is for the ground state only**, by the `L¹` route; the Gamma integral is a consequence of the throat identity, not an independent proof of it.
* **The modular chapter is geometry of the axis**: Mathlib has no Maass forms, hyperbolic Laplacian, non-holomorphic Eisenstein series or Selberg trace formula, so the absorption spectrum stays in Mellin form. `fricke_dictionary` identifies the dilation with the geodesic flow in the log chart; it does not identify `H = −iA` with a Laplace-type operator (the Laplacian restricted to the axis is second order). The match of the corners `i`, `ρ` with the CM points of the sealed finite-place data is a note in the source, not a theorem; the archimedean and finite-place halves are not connected by any Lean statement.
* **The Lax–Phillips margin result is a NEGATIVE: `Q` is indefinite, not a positivity** (`margin_pair_neg`: for every `a > 0` and any two distinct resonances, `k₀ − k₁` has zero flux and `Q_a < 0`, with or without RH). It is not the Weil form (`margin_line`: no diagonal), and the repaired Lyapunov statement is paper only. The Lax–Phillips model of the modular surface (`K` = the model space of the inner function `Θ`, the resonance kernels `k_j`) is assumed, not proved (`laxPhillips_modular_exists` is open); the explicit formula for `φ′/φ` is proved on `Re s > 1` only, not on the line.
* **`lax_milgram` is Mathlib's** `IsCoercive.continuousLinearEquivOfBilin`; its use for the Weil form needs coercivity (a margin version of Weil positivity), which is of RH strength: it runs from positivity to the operator, not towards positivity. Not uploaded to Prove2me (that needs Tom's yes).
* None of the 92 closes the root.

## 7. Checks

See the report of the run (the commit message and the final summary carry the verbatim lines):

* Axioms of all 92 sealed statements (`#print axioms` through `Theorems.Thm_*`, `work_unit30/Ax.lean`): `[propext, Classical.choice, Quot.sound]` for all 92.
* forbidden-scan clean; lock-check ok (1109 statements); receipts-index 53 runs; roots regenerated.
* `lake build`, `lake build Theorems`, `lake build FinalCheck` (fails as expected with `sorryAx` at the root) and `sh scripts/blueprint.sh`: the lines are recorded in the final report of this unit.
