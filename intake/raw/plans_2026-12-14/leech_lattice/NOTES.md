# leech_lattice: the Leech lattice, ported from Sphere-Packing, tied to the tree's Golay code (2026-12-14)

Tom, 2026-12-14: "put it all in the tree"; for this job "copy it from sphere packing" and "the golay code would be linked
to our proof though". Two exceptions to the standing rules, both Tom's for this job: the port may read and copy the
SpherePacking files of the thesis copy of the math.inc Sphere-Packing-Lean corpus (nothing else from the thesis trees),
and the port may be several files under `Vendor/Whole/Dec14/LeechLattice/`.

## Where it is

* The port: `Vendor/Whole/Dec14/LeechLattice/SP/` (21 modules, 6,546 lines with the port marks), module paths
  `Vendor.Whole.Dec14.LeechLattice.SP.<path>`, every name under `SPPort`.
* The tie: `Vendor/Whole/Dec14/LeechLattice/LeechLattice.lean`, module `Vendor.Whole.Dec14.LeechLattice.LeechLattice`,
  namespace `RH.LeechLattice`. Imports the port (`Basis`, `Norm`, `GolayConcrete`), `RH.CodeLadder`, `RH.CodeDescent`,
  `RH.Rank24Ladder`, `RH.LeechLock`, Mathlib.
* Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`). Every file compiled with `lake env lean`, then built with
  `lake build <module>`. `Axioms.lean` here prints the axioms of every theorem of the tie and of the port's headline
  theorems into `axioms.out` (100 theorems: 91 of the tie, 9 of the port): each depends on a subset of
  `[propext, Classical.choice, Quot.sound]`; no `sorry`, no `axiom`, no `native_decide`
  (`decide +kernel` only).
* Receipt: `compute/receipts/2026-12-14_leech_lattice/` (`RUN.md`, `RESULTS.md`, `log.txt`, `lean_literals.txt`), script
  `compute/sage/leech_lattice/leech_lattice.py`.
* Not done here (shared files, for the parent session): `Vendor.lean` does not yet import the 22 new modules.

## Sources

* `intake/raw/thesis_rh/lean_rh_final/SpherePacking/Dim24/LeechLattice/Defs.lean` l.38–77 (`leechGeneratorMatrixInt`,
  `leechGeneratorRows`, `LeechLattice`), `Basis.lean` l.83–216 (`Leech_ℤBasis`, `leech_fundamentalDomain_volume`,
  `leech_covolume`), `Instances.lean` l.171–202 (`instDiscreteLeechLattice`, `instIsZLatticeLeechLattice`), `Norm.lean`
  l.229 (`leech_norm_sq_eq_two_mul`) and l.1244 (`leech_norm_lower_bound`); their import closure
  `Basic/SpherePacking.lean`, `Basic/PeriodicPacking/{Aux,BoundaryControl,DensityFormula,PeriodicConstant,Theorem22}.lean`,
  `ForMathlib/{ENNReal,Encard,VolumeOfBalls,ZLattice}.lean`.
* `.../Dim24/Uniqueness/BS81/CodingTheory/GolayConcrete.lean` (the biplane Golay code,
  `isExtendedBinaryGolayCode_extendedBinaryGolayConcrete`, l.652) and its closure `CodingTheory/{Defs,GolayBounds,GolayDefs,
  SteinerDefs,SteinerDerived,DerivedS3622}.lean` (`IsExtendedBinaryGolayCode`, `GolayDefs.lean` l.42; `weight`,
  `hammingDist`, `minDist`, `Defs.lean`).
* Edit log of the corpus: `intake/raw/thesis_rh/lean_rh_final/PACKAGE_EDITS.md` (none of its visibility edits touch the
  ported files).
* The tree: `Vendor/Whole/Dec14/CodeLadder/CodeLadder.lean` l.663–676 (`golayGen`), l.734–764 (`golay_orth`, `golay_R`,
  `golay_minWeight`, `golay_wcount`), l.920–1012 (`norm4_iff`, `golay_roots`); `Vendor/Whole/Dec12/OpenaiErh/ConstructionA.lean`
  (`constrA`, `rowCode`, `gram_even`, `det_isUnit`); `Vendor/Whole/Dec14/CodeDescent/CodeDescent.lean` l.1266
  (`steiner_of_minWeight`); `Vendor/Whole/Nov17/LeechLock.lean` l.550–606 (`ThetaLeech`, `leech_coeff_one`,
  `leech_coeff_thermo47`); `Vendor/Whole/Dec14/Rank24Ladder/Rank24Ladder.lean` l.773–786 (`leechClass`, `a1Class`,
  `niemeier`) and l.848 (`leech_a1_reciprocity`).
* `RH.CodeLadder`'s docstring cites thesis Ch 4 (`04_substrate/chapter.md`) l.1034–1044 (the Leech lattice from the
  extended Golay code with the twist) and lists it as not built there; this is that construction (the thesis text was
  not re-read here).

## The port: 21 modules, every change marked

`intake/raw/thesis_rh/lean_rh_final/SpherePacking/X.lean` → `Vendor/Whole/Dec14/LeechLattice/SP/X.lean`, module
`Vendor.Whole.Dec14.LeechLattice.SP.X`:

* Leech core and closure (14 modules): `Dim24/LeechLattice/{Defs,Basis,Instances,Norm}`, `Basic/SpherePacking`,
  `Basic/PeriodicPacking/{Auxiliary (was Aux),BoundaryControl,DensityFormula,PeriodicConstant,Theorem22}`,
  `ForMathlib/{ENNReal,Encard,VolumeOfBalls,ZLattice}`.
* Golay and closure (7 modules): `Dim24/Uniqueness/BS81/CodingTheory/{GolayConcrete,GolayDefs,GolayBounds,Defs,
  SteinerDefs,SteinerDerived,DerivedS3622}`.
* Not ported: the BS81 uniqueness chain (`Thm15`, `Lemma21`, `LeechIsometry`, …), as asked; nothing else from the
  thesis trees.

Every change carries a `-- PORT:` comment on its line (461 marks in all). The kinds:

1. **Module system** (mechanical, every file): `module` dropped; `public import` → `import` with `SpherePacking.*` mapped to
   `Vendor.Whole.Dec14.LeechLattice.SP.*`; the `public` / `@[expose]` visibility markers dropped (the tree's Vendor files are
   not modules). One more of this kind: `instFintypeNumReps'` (`Auxiliary.lean`) from `instance` to `@[reducible] def`,
   since our Lean rejects an instance whose `hd`, `hD_isBounded` cannot be inferred (it is only used by name).
2. **Names**: every file wrapped in `namespace SPPort` (the way `Vendor/Whole/Dec13/AlpogeStatements` wraps under
   `Alpoge`). The tree had no `namespace SpherePacking` outside `intake/`. Because the port extends Mathlib namespaces
   (`ENNReal`, `ENat`, `Set`, `EuclideanSpace`, `ZSpan`, `ZLattice`, `Filter`), a bare `open X` inside `SPPort` would open
   only `SPPort.X`: each such `open` also opens `_root_.X` (`ENNReal.lean`, `Encard.lean`: `open X in` before the two
   declarations whose bodies used the root namespace).
3. **File name**: `Basic/PeriodicPacking/Aux.lean` → `Auxiliary.lean` (`Aux` is a reserved file name; our Lean refuses it
   as a module name); its two importers changed accordingly.
4. **Mathlib drift**, proof-only, each one line or a few, statements unchanged:
   * `NoAtoms` → `NullSingletonClass` in two instance binders (`VolumeOfBalls`, `Auxiliary`): at our pin `NoAtoms` is a
     deprecated alias that no longer passes as a class binder. Same class, same statement.
   * `simpa using e` → `exact e` (or `simpa only`) where the term's type is the goal by definition but our `simp`
     normalises the two sides apart (`Instances`, `Basis` ×2, `GolayDefs` ×3, `GolayConcrete`, `Theorem22` ×2,
     `Auxiliary` ×3); `Submodule.vadd_def` added to five `simp` sets (`Theorem22`, `PeriodicConstant`,
     `BoundaryControl` ×3); `change`/`rfl`/`Subtype.dist_eq` steps where our `simp` no longer unfolds a subtype norm or
     distance (`Basic/SpherePacking` ×2).
   * Set membership: at our pin `x ∈ s ∩ t` is not `∧` at reducible transparency, and our `simp` type-checks terms there.
     In `Auxiliary.lean`: `hx.left/right` → `Set.mem_of_mem_inter_left/right`, `constructor` → `refine Set.mem_inter ?_ ?_`,
     destructuring lambdas replaced by projections, and one added helper `existsUnique_unfold` (`∃!` as its unfolding, so
     `Classical.choose` gets an argument of syntactic type `∃ …`).
   * `convert` now leaves definitional side goals: `case e'_3 => rfl` / `case e'_4 => rfl` (`Theorem22`), `rfl`
     (`Auxiliary`), `refine le_trans (le_of_eq ?_) henc` instead of `convert henc.ge` (`Auxiliary` ×2).
   * Decidability: `unfold leechGeneratorMatrixInt; decide` (`Basis`), `revert x; decide` for `fin_cases x <;> decide`
     (`Norm`), and in `GolayConcrete` the biplane test `((j : ZMod 11) - (i : ZMod 11)) ∈ squareSet` written with
     `show ZMod 11 from j` (our elaborator left the difference at type `Fin 11` and found no `Decidable` instance; the term
     is the same).
   * Small API drift: `zero_le _` → `zero_le` (`Encard`), `Fin.addNatEmb` values by `rfl` facts (`SteinerDerived` ×3),
     `Finset.mem_filter_univ` rewrites (`GolayDefs`), `rfl` after a `simp` that leaves only differently written `Fin 12`
     indices (`Norm`), `inferInstanceAs` for two `DiscreteTopology` instances and `exact ZSpan.isAddFundamentalDomain`
     (`BoundaryControl`), an explicit three-line rewrite for `density_eq'` and for `Tendsto.comp` (`BoundaryControl`).

No statement was weakened or dropped. Nothing in the port is left out. All 21 compile with `lake env lean` and
`lake build`; `grep sorry|native_decide|axiom` finds nothing.

## The tie: theorems of `RH.LeechLattice` (91)

`M = leechM` (`leechGeneratorMatrixInt`), `Λ` the port's `LeechLattice`, `√8Λ = leechInt`, `σ = golaySigma`,
`G' = golayLeech = golayGen ∘ σ`, `Λ₀ = leechHalf`.

| Theorem | Statement |
|---|---|
| `mem_leechInt`, `leechM_mul_N`, `leechN_mul_M`, `mem_leechInt_iff` | `x ∈ √8Λ` iff `x = cM`; `MN = NM = 8I`; `x ∈ √8Λ` iff `8 ∣ xN` |
| `sum_rows_eq_leechVec`, `mem_Λ_iff` | `Λ = {x/√8 : x ∈ √8Λ}` |
| `inv_sqrt8_mul_self`, `inner_leechVec`, `norm_sq_leechVec`, `leechVec_ne_zero`, `leechVec_injective` | `⟨x/√8, x'/√8⟩ = x·x'/8`; `‖x/√8‖² = x·x/8`; `x ↦ x/√8` injective |
| `leech_gram`, `leech_gram_inv`, `leech_gram_U`, `inner_leech_coords` | `MMᵀ = 8G`, `G⁻¹` integral, `G = U + Uᵀ`; the inner product in the basis `M/√8` is `c·Gc'` |
| `leech_even_unimodular` | `G` integral, even, `det G = ±1`; covolume 1; `‖v‖² ∈ 2ℕ` (the last two from the port) |
| `leech_min_norm`, `leechInt_min` | nonzero `v ∈ Λ` has `‖v‖² ≥ 4`; nonzero `x ∈ √8Λ` has `x·x ≥ 32` |
| `leech_no_roots`, `theta_coeff_one`, `leechClass_roots` | no norm-2 vectors; their count `0` is the `q¹` coefficient of `RH.LeechLock.ThetaLeech`; `leechClass ∈ niemeier` with that root count |
| `golayLeech_eq` | `G' = golayGen.submatrix id σ` (`decide +kernel`) |
| `golayLeech_orth`, `golayLeech_R`, `golayLeech_rows`, `vecMul_golayLeech`, `wt_comp_perm`, `mem_rowCode_golayLeech` | `G'G'ᵀ = 0`, a right inverse, rows of weight `≡ 0 mod 4`; `w ∈ rowCode G'` iff `w ∘ σ⁻¹ ∈ rowCode golayGen` |
| `golayLeech_doublyEven`, `golayLeech_minWeight`, `golayLeech_min5`, `golayLeech_wcount`, `golayLeech_card` | doubly even, minimum weight 8, weights `1, 759, 2576, 759, 1`, 4096 words |
| `leechN_eq`, `leechP_eq`, `dvd_four_of_eq`, `two_smul_mem_iff_N`, `vecMul_leechP_castSucc`, `vecMul_leechP_last`, `mem_constrA_golayLeech_iff` | the certificates `N = PA + 4K`, `P = NB + 4K'` and the steps between |
| `two_smul_mem_leechInt_iff` | **`2y ∈ √8Λ` iff `y ∈ constrA G'` and `Σ y ≡ 0 (mod 4)`** |
| `leechCode_eq`, `leechCode_golay`, `leechCode_card` | the code `{x/2 mod 2 : x ∈ √8Λ all even}` is `rowCode G'`, i.e. `w ∘ σ⁻¹ ∈ rowCode golayGen`; 4096 words |
| `weight_eq_wt`, `leechCode_isGolay` | **the code is an extended binary Golay code** (ported BS81 `IsExtendedBinaryGolayCode`: linear, `2¹²` words, minimum distance 8) |
| `leech_octads_steiner` | its octads form `S(5, 8, 24)` (via `RH.CodeDescent.steiner_of_minWeight`) |
| `mem_leechHalf`, `mem_leechEven`, `two_dvd_sum`, `leechHalf_relIndex` | `Λ₀` has index 2 in `constrA G'` |
| `leechM_mod_two`, `leechInt_mod_two`, `leechM_23_mem`, `leechEven_relIndex` | `√8Λ` is all even or all odd; its even part has index 2 |
| `leechInt_even_iff` | **the even part of `√8Λ` is `2Λ₀`** |
| `constrA_golayLeech_roots`, `leechHalf_no_roots`, `a1Class_roots` | `constrA G'` has 48 roots `±2eᵢ` (`a1Class`, `N(A₁²⁴)`); `Λ₀` contains none |
| `leech_a1_neighbours` | **`Λ` and `N(A₁²⁴)` are 2-neighbours**: index 2 on both sides, `y ↦ 2y` isometric for `½y·y'` and `x·x'/8` |
| `zmod2_cases`, `val_zero2`, `val_one2`, `leechM_23_apply`, `sum_val_dvd`, `leechA_mem`, `single_two_mem` | helpers |
| `oddVec_mem`, `fourVec_mem`, `octVec_mem` | the three shapes `(∓3, ±1²³)`, `(±4², 0²²)`, `(±2⁸, 0¹⁶)` are minimal vectors |
| `odd_shape`, `leechMin_odd`, `leechMin_even`, `leechMin_cases` | every minimal vector of `√8Λ` has one of the three shapes |
| `oddVec_injective`, `fourVec_support`, `fourVec_injective`, `octVec_injective` | the parametrisations are injective |
| `card_even_subsets`, `card_signs`, `card_oddDom`, `card_fourDom`, `card_OctSign` | `128` even sign sets on an octad; domains `98304`, `1104`, `759 · 128 = 97152` |
| `oddVec_zero_odd`, `fourVec_zero_even`, `octVec_zero_even`, `octVec_ne_four`, `fourVec_at` | the three ranges are disjoint |
| `leechMin_ncard` | **`√8Λ` has exactly 196560 vectors with `x·x = 32`** |
| `leech_shell_two`, `theta_coeff_two` | **`Λ` has 196560 vectors of norm 4, the `q²` coefficient of `RH.LeechLock.ThetaLeech`** |

## What is proved, and what is cited

Proved in Lean (standard axioms only, `axioms.out`):

* Everything in the table above, from the port and the built tree. In particular, all of Tom's asks: the code of the
  all-even vectors is the extended Golay code (`leechCode_isGolay`) and is the tree's `rowCode golayGen` under one
  explicit permutation, found in Sage and checked in Lean with `decide +kernel` (`golayLeech_eq`, `leechCode_golay`); the
  even sublattice of `√8Λ` is `2 · {y ∈ constrA (golayGen ∘ σ) : Σ y ≡ 0 mod 4}`, of index 2 in the tree's
  Construction A (`two_smul_mem_leechInt_iff`, `leechInt_even_iff`, `leechHalf_relIndex`); unimodular and even
  (`leech_even_unimodular`); no roots, tied to `ThetaLeech`'s `q¹` coefficient (`theta_coeff_one`); 196560 at `q²`
  (`leechMin_ncard`, `leech_shell_two`, `theta_coeff_two`); the Leech row and the `A₁²⁴` row of
  `RH.Rank24Ladder.niemeier` (`leechClass_roots`, `a1Class_roots`) and the 2-neighbour edge between them
  (`leech_a1_neighbours`); the octads as `S(5, 8, 24)` through `RH.CodeDescent` (`leech_octads_steiner`).
* From the port (proved there, re-checked here): covolume 1 (`leech_covolume`), `‖v‖² ∈ 2ℕ`
  (`leech_norm_sq_eq_two_mul`), `‖v‖ ≥ 2` (`leech_norm_lower_bound`), BS81's concrete Golay code
  (`isExtendedBinaryGolayCode_extendedBinaryGolayConcrete`), the sphere-packing density machinery.

Identifications and citations, not proved:

* That `RH.LeechLock.ThetaLeech = E₁₂ − (65520/691)Δ` **is** the theta series of this `Λ` as a function. Only its `q¹`
  and `q²` coefficients are matched to counts of `Λ` here (and `q⁰ = 1` is the zero vector); the modularity of a lattice
  theta series is not in Mathlib. With it, `theta_coeff_one` and `RH.LeechLock.leech_theta_unique` would give the
  identification.
* Conway's theorem that an even unimodular rank-24 lattice without roots is the Leech lattice; `|Aut Λ| = |Co₀|`,
  `|M₂₄|`, the Niemeier classification and the glue orders behind `RH.Rank24Ladder.niemeier` (cited there).
* That `constrA golayGen` with `½x·y` "is" `N(A₁²⁴)`: proved here only through its 48 roots and the even unimodular
  criterion of `RH.CodeLadder`; the name is a reading.
* The isometry with Sage's own Leech lattice (Conway's construction from Sage's `codes.GolayCode`, PARI `qfisom`) is in
  the receipt only.
* The BS81 uniqueness chain (Golay and Witt uniqueness, `Thm15`, `LeechIsometry`) was not ported, as asked.

Open for the parent session: add the 22 modules to `Vendor.lean` (a shared file, not edited here).

From a session scratchpad, 2026-12-17: `tools/port.py`, `tools/fill.py` and `tools/LeechLattice.tmpl.lean` generated the Leech module.
