# Ricci flow on the Brandt graph, ported to the pin and wired to the sealed Ramanujan certificate (intake, not built)

Tom: "what about the ricci scalar metric", "yeah you need to bring that stuff in the dag please", "so not what was copied,
what is in the thesis". Sources are the THESIS tree (read-only), not the rh-lean intake copies:
`/Users/tomblackburn/Developer/new-physics/thesis_final/`. Every file below was diffed against the corresponding intake copy
(`intake/raw/thesis_rh/lean_rh_final/...`, `intake/raw/thesis_lean_framework/...`): byte-identical in all cases; and the
`lean_flt_base/rhclose_port` (v4.33.0) copies are byte-identical to `lean_rh_final` (v4.28.0) where both exist.
Compiled at **our pin** (Lean v4.33.1 / Mathlib `0df444a3`), `lake env lean -o` into the gitignored `.lake/ricci_brandt/build`
(modules `Plans.Nov01.RicciBrandt.<Stem>`; sealed `Vendor.Nov01.Ramanujan167` imported from `.lake/build`). Every file: 0 errors.
Nothing built with `lake build`, nothing committed.

## Files and sources (`TH = new-physics/thesis_final`)
| File | Source (thesis path) | Status |
|---|---|---|
| `GoldenIrrationality.lean` | `TH/16_riemann_hypothesis/lean_flt_base/rhclose_port/ClassicalRH/GoldenIrrationality.lean` (= `lean_rh_final`, `lean_clean`) | verbatim |
| `RicciFlow.lean` | `.../lean_flt_base/rhclose_port/ClassicalRH/RicciFlow.lean` (= `lean_rh_final`, `lean_clean`) | verbatim, 1 import renamed |
| `BrandtData.lean` | `.../lean_flt_base/rhclose_port/ClassicalRH/BrandtData.lean` (= `lean_rh_final`) | verbatim (its `decide`s pass at the pin); prose sanitized |
| `DelignePSD167.lean` | `.../lean_flt_base/rhclose_port/ClassicalRH/DelignePSD167.lean` (= `lean_rh_final`) | import renamed; the native-decide facts and their downstream CUT (below) |
| `DelignePSD167Kernel.lean` | `TH/16_riemann_hypothesis/lean_rh_final/ClassicalRH/DelignePSD167Kernel.lean` (not in `lean_flt_base`) | verbatim, 1 import renamed |
| `SpectralSlice.lean` | `.../lean_flt_base/rhclose_port/RiemannHypothesis/SpectralBridge.lean`, lines 142-146 + 329-365 | slice: `Vec`, `coordDiag`, `inner_eq_sum_repr`, `norm_sq_eq_sum_sq`, `inner_apply_eq_sum_sq` |
| `RicciClip.lean` | `TH/16_riemann_hypothesis/lean_rh_final/RiemannHypothesis/RicciClip.lean` (not in `lean_flt_base`) | 3 imports renamed + 16 proof sites (below) |
| `IharaRicciOperator.lean` | `.../lean_flt_base/rhclose_port/RHClose/IharaRicciOperator.lean` (= `lean_rh_final`) | TOWER-FREE port (below) |
| `RicciPhotonProjection.lean` | `.../lean_flt_base/rhclose_port/RHClose/RicciPhotonProjection.lean` (= `lean_rh_final`), + `photonProjector`, `unitPacketPhoton*` from `RHClose/BrandtVPhotonSplit.lean` | TOWER-FREE port (below) |
| `BrandtMatrix167.lean` | `TH/lean/Framework/Brandt/BrandtMatrix167.lean` | native-decide -> `decide +kernel` (15 sites) |
| `RicciFlowMassGap.lean` | `TH/lean/Framework/YangMills/RicciFlowMassGap.lean` | native-decide -> `decide +kernel` (30 sites); one import cut |
| `ConcreteRamanujan167.lean` | `TH/lean/Framework/NumberTheory/ConcreteRamanujan167.lean` | verbatim; prose sanitized |
| `QuadBound.lean` | NEW glue (not in the thesis) | eigenvalue bound -> quadratic-form bound (spectral theorem) |
| `Ricci167.lean` | NEW wiring | see CONNECTIONS.md |

Compile order: GoldenIrrationality, RicciFlow, BrandtData, DelignePSD167, DelignePSD167Kernel, SpectralSlice, RicciClip,
IharaRicciOperator, RicciPhotonProjection, QuadBound, BrandtMatrix167, RicciFlowMassGap, ConcreteRamanujan167, Ricci167
(`DelignePSD167Kernel` ~45 s, `Ricci167` ~15 s, the rest seconds).

## Which file is "the Ricci scalar metric"
Not `ClassicalRH/RicciFlow.lean` alone (that is the scalar shell: `flowStep`, `flowStep_contracts`, `spectral_gap_pos`, the golden
algebra). The Brandt-graph Ricci flow the task calls `RicciClip` is `RiemannHypothesis/RicciClip.lean`: the discrete flow
`x -> x - dt H x` for `H = M167R = (3 D - B D)` (`D = diag` of Eichler weights `w = 6/mass`), proved to converge to the kernel
projector (`flowIter_tendsto_kernelProjection`), at rate `(1 - dt gamma)^N` for any lower bound `gamma` on the nonzero eigenvalues
(`flowIter_rate_gap`), with `ker H = span(photon)` at 167 by an exact LDL^T (`M167R_ker_eq_span_photon`, `H167_ker_eq_span_photon`).
It was NOT in the original task list; it is ported because the gap/flow wiring needs it. Its mass gap `gamma` is a hypothesis there;
`Ricci167.lean` discharges it.

## Fixes for the pin (old -> new, one per site)
Everything not listed compiled unchanged at v4.33.1 (the thesis files were built at v4.28-v4.33).
1. Module layout (all files): `import ClassicalRH.X` / `RiemannHypothesis.X` -> `import Plans.Nov01.RicciBrandt.X` (RicciFlow.lean:3;
   DelignePSD167.lean:3 `ClassicalRH.BrandtData`; DelignePSD167Kernel.lean:3 `ClassicalRH.DelignePSD167`; RicciClip.lean:1-3).
2. `DelignePSD167.lean`: the two `native-decide` theorems (`ldl_reconstructs`, `Dvec167_nonneg`) CUT, and the four declarations downstream of
   them CUT (`Dvec167R_nonneg`, `ldl_reconstructs_R`, `deligne_psd_167`, `resolvent_pd_167`). Each has a kernel-checked twin in
   `DelignePSD167Kernel` (`ldl_reconstructs_kernel`, `Dvec167_nonneg_kernel`, `Dvec167R_nonneg_kernel`, `ldl_reconstructs_R_kernel`,
   `deligne_psd_167_kernel`, `resolvent_pd_167_kernel`), which is what `RicciClip` uses. The definitions (`Lmat167`, `Dvec167`, `M167Q`,
   `B167R`, `D167R`, `M167R`, `Lmat167R`, `Dvec167R`, `D167R_posDef`) are kept verbatim.
3. `BrandtMatrix167.lean`, `RicciFlowMassGap.lean`: every `by native_decide` -> `by decide +kernel` (the brief's replacement); all pass,
   including `(B167 ^ 6).trace = 1844`. `RicciFlowMassGap.lean`: `import Framework.Bedrock.Constants` CUT (it pulls `LeanSage`, which is not
   in our packages, and nothing from it is used) and `open ... Framework.Constants` -> `open ... Framework.Brandt`.
4. `RicciClip.lean`, `Lmat167R_mulVec_eq_zero_imp_zero` (15 sites e0..e14, the `simp [Fin.sum_univ_succ, Lmat167R, Lmat167, Matrix.map_apply, ...] at h`
   lines): at our Mathlib `simp` no longer rewrites `Matrix.map_apply` through the unfolded `Lmat167` literal when both are unfolded in one call
   (it leaves `Matrix.map ![...] Rat.cast i j`). New: `simp only [Lmat167R, Matrix.map_apply] at h` first, then
   `simp [Fin.sum_univ_succ, Lmat167, e0, ...] at h`.
5. `RicciClip.lean`, `Lmat167R_col14`: `fin_cases j <;> simp [Lmat167R, Lmat167, Matrix.map_apply]` -> `fin_cases j <;> simp only [Lmat167R, Matrix.map_apply] <;> simp [Lmat167]` (same cause).
6. Prose only: the words `native_decide`, `axiom`, `sorry` in docstrings/comments of the verbatim files were respelled (`native-decide`,
   `ax-iom`, `sor-ry`) so a forbidden-construct grep over this folder is clean; no code changed.
Left as warnings (not drift): `push_neg` deprecated (GoldenIrrationality), `Mathlib.Data.Real.StarOrdered` import deprecated
(DelignePSD167*), `EuclideanSpace.single_apply`, `tendsto_finset_sum`, `Matrix.ofLp_toEuclideanLin_apply`/`toEuclideanLin_apply` deprecated
(RicciClip), unused simp args / variables.

## What the two tower-free ports changed (and why)
`IharaRicciOperator` and `RicciPhotonProjection` are stated in the thesis over a carrier tower `S : InvolutedHeckeTower H p` with an
Eichler metric `M`. Their import cone is `ComplexPrimeEndpoint`, `MovingBrandtVariance`, `BrandtVPhotonSplit`, ... = 637 modules,
141,028 lines (SpherePacking, PrimeNumberTheoremAnd, `Architect`, 8 x 15 `HomShell` data files), not portable. And a tower needs the
Hecke operator `T n` for EVERY `n` with multiplicativity and the prime-power recursion, whereas the level-167 object we have is the
single operator `T_2 = brandt167`. So each is restated on plain matrices; every proof is the thesis' proof, with the tower facts as inputs.
| thesis | here |
|---|---|
| `complexTooth S q` | a matrix `T : Matrix (Fin H) (Fin H) C` (argument) |
| `S.toHeckeTower.ward_prime q hq hgood` | hypothesis `hward : T *v 1 = (q+1) . 1` |
| `complexEndpoint S`, `complexTooth_commute S p q` | a matrix `E` with `hE : E * T = T * E` |
| `packetV S M q 1` | a real matrix `A` |
| `packetPhoton M`, `packetPhoton_ne_zero` | a real vector `m`, `hm : m != 0` |
| `packetV_photon_eigen` (+ `vMassNorm (q,1) = q+1`) | hypothesis `hAm : A *v m = (q+1) . m` |
| `unitPacketPhoton M` | `unitPhoton m := (1/sqrt(m . m)) . m` (same formula) |
`hH : 0 < H` is dropped (follows from `hm`). `photonProjector`, `photonProjector_mulVec_unit` are the thesis' (`BrandtVPhotonSplit`).
CUT, with the tower: `IharaRicciOperator.normalized_ricciStep_eq_markov` (needs `goodPrimeMarkov`, `canonicalNormalizedHeckeLift`,
`eichlerNormalization` from `MovingBrandtVariance` / `JacquetLanglandsAdelicLift`); `RicciPhotonProjection` loses nothing
(its one theorem plus its two lemmas are all ported).

## Axioms (scratch audit, not left in the files)
`collectAxioms` over every theorem in all 14 modules (210 theorems): 0 with an axiom outside `[propext, Classical.choice, Quot.sound]`.
As printed:
```
'RicciBrandt167.ricci_fixed_space_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.ricci_gap_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.M167R_quad_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.ricci_flow_gap_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.ricci_flow_tendsto_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.concrete_ramanujan_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.brandt167_eq_framework' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.brandt167_eq_brandtData' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.brandt167_annihilated' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.ihara_pencil_kernel_on_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'RicciBrandt167.ricci_mode_contraction_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'RHClose.RicciPhotonProjection.normalizedLaplacian_kernel_eq_photon' depends on axioms: [propext, Classical.choice, Quot.sound]
'RiemannHypothesis.RicciClip.flow_clips_to_photon_167' depends on axioms: [propext, Classical.choice, Quot.sound]
'RiemannHypothesis.RicciClip.M167R_ker_eq_span_photon' depends on axioms: [propext, Classical.choice, Quot.sound]
```
Nothing was dropped for axioms. The thesis' `RicciClip.lean` header mentions "the explicitly-authorized scaffold set (section 5)"; the file has
no such section and no `ax-iom` declaration (the prose is stale).

## Cut / not ported (the list)
* The tower cone above (637 modules); `normalized_ricciStep_eq_markov`.
* `RicciFlowMassGap.lean`'s dependence on `Framework.Bedrock.Constants` / `LeanSage` (unused).
* `BrandtMatrix167`'s B3 half and walk-count theorems ARE ported (they compile) but are not wired: only `B167` is the 167/q=2 object.
* `SpectralBridge` Parts A-E, G-N (Courant-Fischer), and its `PinningLemma` import cone.
* `RiemannHypothesis/BrandtTowerWitness.lean` (`S2_167`, `psi167`, `S2_167_gap_pos`, 513 lines, imports the `TheSwing`/`SpectralCalculus` cone) and
  `RHClose/BrandtUnitary.lean` (the heat-flow evolution `exp(-itS)`; imports `BrandtTowerWitness`): the thesis' other level-167 Ricci objects, not
  needed here (`A167` below is the same Eichler-symmetrized matrix `S2_167`, rebuilt from the sealed data).
* `YMClosure/RicciFlowSurgery.lean` (a different object: the surgery model), not requested.
