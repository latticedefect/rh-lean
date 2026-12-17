# grh_full_port (2026-12-14): grh-compact's whole proof in the tree

Tom: "why don't you take it are't there good cleaned up version of his proof", "so copy it over the parts and just port it..
no much has changed", "just fix the errors".

**What.** grh-compact (lsernau/grh-lean @ `72fead1`, `grh-compact/src`, Apache-2.0) is Anthropic's rewrite of Levent
Alpöge's Lean proof of RH and GRH for Dirichlet `L`-functions: 796 files, about 76,000 lines, Lean v4.35.0, Mathlib
`56a0058`. `Ports/GrhCompact` already held its cone of `sphericalCompat_std` (503 `Lib` modules, ported 2026-12-13 for the
glued genus; `intake/raw/plans_2026-12-13/rho_delta/NOTES.md`). This adds the rest of the cone of `New.Main`, which proves
`New.grh : DirichletLNonvanishingRightOfHalf` and, through `New.zeta_zeros_on_line`, Mathlib's `RiemannHypothesis`.

## What was copied
- The cone of `New.Main` in their checkout: 793 modules. 503 were already in `Ports/GrhCompact`. The other 290 were copied
  unchanged from a checkout of `72fead1`: 219 `New.*`, 70 `Lib.*`, and `Statements.lean` (their root; it imports only
  Mathlib).
- `MANIFEST.sha256` (this folder) holds the copied files' hashes before any repair.
- Their `src/Main.lean` (the five theorems) was not copied. `Axioms.lean` here states the same five as terms from
  `New.Main`.
- Before building, the copies were scanned for `axiom`, `sorry`, `native_decide`, `unsafe`, `@[extern`,
  `implemented_by`, `partial def`, `#eval`, `skipKernelTC`, `run_cmd` and `import Lean`: no hits. As with the earlier port,
  the files were scanned and compiled, not read end to end.

## Lakefile
`lean_lib GrhCompact` now globs `.submodules New` and `.one Statements` beside `.submodules Lib`. It is built only when a
target names it, as before.

## Repairs (port rules of the earlier port)
- Their text is verbatim except at a repair. Each repair is the smallest fix at the failing spot, and its line ends with
  `-- PORT: <reason>`.
- No statement was changed or weakened. No `sorry`, `axiom` or `native_decide` was added.
- A name missing at our pin was found by its statement. Every one was a rename or a signature change.
- The 503 earlier modules were not touched. New names go in `Lib/PortShimNew.lean`, so that the modules built against
  `Lib/PortShim.lean` are not rebuilt:
  - `Finset.prod_le_one₀`, `Finset.one_le_prod₀`: our names without `₀`;
  - `HasEnoughRootsOfUnity.exists_isPrimitiveRoot`: renamed at their pin from our `exists_primitiveRoot`.
- Count: **62 `-- PORT:` lines in 43 of the 290 copied files**, plus the new shim. Some files only gained an `import` of
  `Lib.PortShim` or `Lib.PortShimNew`.
- Some repairs were made by repair agents (Opus) working under these rules, each checked by compiling its file alone.

**The drifts between the pins** (Lean v4.35/Mathlib `56a0058` against v4.33.1/`0df444a`):

| kind | drift | files |
|---|---|---|
| names | `Finset.prod_le_prod₀`, `prod_le_one₀`, `one_le_prod₀`, `prod_le_prod_of_subset_of_le_one₀` are ours without `₀`; `IsConcreteLE.le_iff` is `SetLike.le_def`; `Set.equivOfEq` is `Equiv.setCongr`; `HasEnoughRootsOfUnity.exists_isPrimitiveRoot` is `exists_primitiveRoot`; `WithZero.inv_exp` (shim) | BadShare, EichlerFlag, RowsReached, IndexTypes, RestrictionLemma, HeckeValueHeight, Heights, SparseThetaSum, GlobalSieve, ExchangeTheorem, GluedFormTheta, ChainValuation, FrameSections, IntegralVacuum, NearTerms, FinitePlaceDensity, ComponentBound, FewLowJumps, ElementaryDivisors, TwistTheorem, LiftCharacters, PairTensorData, Corepresentable, TwistedHeckeType, PairingDefs |
| explicit arguments | `PowerSeries.derivative` (`d⁄dX`) and `MvPowerSeries.pderiv` take `R` explicitly at ours (`d⁄dX _ f`, `MvPowerSeries.pderiv _ x F`); `DoubleCoset.eq` takes `H K a b` explicitly; `lintegral_map_le` takes `g` explicitly and no `AEMeasurable`; `CompleteLattice.IsCompactElement.exists_finset_of_le_iSup` takes the lattice explicitly | FormalParameter, DepthPairs, ThetaProducts, EulerAdditionFormula, VolumeKernel, FlatCharts, RibetFirstOrder |
| hypotheses | `memLp_indicator_iff_restrict` takes `MeasurableSet` at ours (`NullMeasurableSet` at theirs; passing theirs sent typeclass search on a 100 s chase between σ-algebras, which showed up as a heartbeat timeout); `IsNonarchimedean.add_eq_right_of_lt` takes no `f_neg` | BandLimits, RootsOfUnityPoints |
| conventions | `List.TFAE.out` counts from 0 at ours, 1 at theirs; MvPolynomial's coefficient is the def `MvPolynomial.coeff m p` at ours (`AddMonoidAlgebra.coeff p m` at theirs); `Valuation.valuationSubring` is `instance_reducible` at theirs only | AmplitudeSums, RootLemma, JetDivisibility |
| simp sets | `WithZero.exp_neg` is simp at ours only; `Real.abs_pi` is simp at theirs only | LiftCharacters, ThinClasses |
| decidability | core's `ite_eq_left`/`ite_eq_right` at their pin take the `Decidable` instance from the term; the stand-ins in `Base.lean` synthesize it (fixed with `if_pos`/`if_neg`, as in `BallModel`) | GlobalSieve, GlobalToLocal, FiniteSystem |
| tactics | `grw`/`gcongr` unify or order goals differently (`← B R`; `norm_num` for a side goal `1 ≤ 2`); `grw`/`push_cast` leave none of their side goals (`try any_goals …`) | OneDeterminant, StickelbergerInteger, FitTwistsExist |

## Build
- Driver: `intake/raw/plans_2026-12-12/openai_erh/port/lake_cone.py Ports/GrhCompact grhnew 4 New.Main`. It works in
  import order, one `lake build` per batch of at most 4 unbuilt modules, and is restartable.
- Progress is in `grhnew_status.txt` there; each failing batch's output is in `grhnew_failures.log` there.
- **Nine runs**, repairing between them:
  - run 1: 626/794 built, 13 failed;
  - run 2: 678/795, 4 failed;
  - run 3: 707, 6 failed;
  - run 4: 757, 4 failed;
  - run 5: 763, 4 failed;
  - run 6: 777, 4 failed;
  - run 7: 779, 2 failed;
  - run 8: 785, 1 failed;
  - **run 9: 795/795 built, 0 failed, 0 blocked.**
  The 795 are the 793 of the cone, `Lib.PortShimNew` and `Lib.PortShim`, at batch 4. No other session's big build ran
  beside it, and memory stayed above 50 % free.
- **Axioms** (`Axioms.lean`, `axioms.out`, run with `lake env lean`):
  - `New.grh`, `New.zeta_zeros_on_line`, `New.zeros_on_line`, `star_inequality` and `eventually_primeError_le_rpow`
    depend on `[propext, Classical.choice, Quot.sound]`.
  - `example : RiemannHypothesis := New.zeta_zeros_on_line New.grh` type-checks.
  - The type of the tree's GRH root `RH.generalized_riemann_hypothesis` (`Theorems/Thm_RH_generalized_riemann_hypothesis.lean`),
    copied verbatim, is inhabited by `New.grh`. So `New.grh` proves that root's statement. The root file itself is not
    changed here: closing it through `Solutions/` is a separate step.

## Not done
- Their `Challenge.lean` and Comparator were not run here.
- The files were scanned, not read end to end.

`tools/` (from a session scratchpad, 2026-12-17): `portfix.py` (the `ddx`/`pderiv` repairs, each line tagged `-- PORT:`),
`addimp.py`, `addshim.py` (one tagged import line each).
