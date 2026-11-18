# ym_gap_newer: the newer Yang–Mills Lean of new-physics `ym_gap/` that touches rh-lean (2026-11-17)

Tom: "anything in thesis final we made a bunch fo lean for yang mills in there some of it may still be in there", "it
should be newer check newer stuff", "yeah make tasks for all of these and get them in".

## Source and pin

- new-physics `ym_gap/` at commit `b8b5802ab9db` (2026-11-17 18:25), committed files only, read and copied with
  `git show b8b5802ab9db:ym_gap/YMGap/<F>.lean`. ym_gap was being edited by other sessions; nothing uncommitted was read.
- ym_gap's pin: Lean `v4.32.0`, Mathlib `81a5d257`. This repository: Lean `v4.33.1`, Mathlib `0df444a`.
- `ym_gap_index.tsv`: every `YMGap/*.lean`, `RHClose/*.lean` and `GoldenResidue.lean` at the pin (152 files, all added
  2026-11-15 … 11-17), with dates, length and the first docstring line. That is step 1 of the task.

## How the files were chosen

- Read in full: the 20 files copied here (below), and Level23, Flip167, Level167Curves before their port. Headers and
  declaration lists only: HeckeStep, PlaquetteTree, RicciFlow, PositiveEigenfunction, FiniteVolumeGap, EigenRatio,
  ChannelGap, LadderGap, WilsonBessel, HagedornGibbsBias and the four `RHClose/` files (diffed, not re-read).
- Import closure at the pin (a script over `git show`): the files below need only Mathlib (and each other, and two
  earlier rh-lean intake modules). HeckeStep, RicciFlow, FiniteVolumeGap, EigenRatio, SpectralTriple, HorizonFlip,
  LevelEntropy, LevelLatticeTransfer, Level23's and Level167Curves' last sections import ym_gap's copy of OpenAI's
  Yang–Mills library (6,577 to 9,462 modules at ym_gap's Mathlib); PositiveEigenfunction (14 of them), ChannelGap,
  PlaquetteTree, KreinSquares (3), NormTwo (13) a few. None of those is copied: they cannot compile here.

### Already in rh-lean (not taken twice)

| ym_gap file | in rh-lean | difference |
|---|---|---|
| `GoldenResidue.lean`, `Definitions/Def_RH_Golden_Chi5.lean` | `plans_2026-11-08/golden_residue/GoldenResidue.lean` (module `GoldenResidue` of `scripts/intake_modules.tsv`), `Definitions/Def_RH_Golden_Chi5.lean` | ym_gap's is rh-lean's file ported back to Mathlib `81a5d257` (11 lines of Mathlib names, its `GoldenResidue.pin.diff`); `Def_RH_Golden_Chi5` identical |
| `RHClose/{BesselGamma,BudgetZeroFree,BudgetQuadratic,GammaHalfStep}.lean` | `thesis_rh/lean_rh_final/RHClose/` (thesis pin `v4.28.0`) | BudgetZeroFree, BudgetQuadratic identical; BesselGamma and GammaHalfStep with proof-only patches for `v4.32` (their `.pin.diff` in ym_gap) |
| `YMGap/HagedornGibbsBias.lean` | `thesis_final_2026-11-17/lean/Framework/Substrate/HagedornGibbsBias.lean` (the thesis_final intake of 2026-11-17, uncommitted when checked) | identical |
| `YMGap/{WilsonPencil,TraceDoubling,TraceConcentration,KreinPencil,ReplicaArea}.lean` | `plans_2026-11-15/ym_krein_pencil/` | the first three identical (up to the import line); KreinPencil and ReplicaArea have docstring changes since; still need ym_gap's library |

The golden tree is not in rh-lean (no hit for `GoldenTree`, `golden_greens_function`, `exists_moment_operator` in
`intake/`, `Vendor/`, `Theorems/`, `dag/`).

### Not taken

- The files above that need ym_gap's library (listed with what they state in `ym_gap_index.tsv`).
- `WilsonBessel.lean` (bounds on `I_n(x)`, the Wilson weight's Bessel coefficients): Mathlib only, but no number theory
  and no rh-lean object; it names rh-lean's half-step chain (`RHClose/GammaHalfStep`) by analogy only.
- `SurfaceGravity.lean`: uncommitted in ym_gap when listed. `Level167Curves.lean` was uncommitted then and committed at
  `a4971c6b0`; it is taken.
- Committed after the pin, not read: `FrobeniusPoints`, `GoldenCurve`, `HalfStepLetters`, `HurwitzOrder`,
  `QuaternionLadder` (`cf099a759`, `dec7c69f4`). ym_gap is still growing; a later pass would start from its HEAD then.

## The port (every change is in a `<F>.pin.diff` beside the file)

- 14 files: only `import YMGap.X` becomes `import X` (the stems of this folder). HalfBlock, MomentOperator, HankelGap,
  WalkEntropy are byte-identical to their sources.
- `Level23.lean`: `import YMGap.ClassClock` becomes `import LatticeClasses`, and its last 57 lines are cut, `end YangMills.Level23` kept (the section
  `holonomy`, `level23_two_holonomy`, and the namespace-`YangMills` doors `ClassTimeInput23` … `jointExistenceWithGap_of_classBlock23`),
  which need ym_gap's `ClassHolonomy`, `LatticeLetter`, `ClassClock`; a `-- PORT:` comment says so in the file.
- `Level167Curves.lean`: its YM doors section (`ClassTimeInput167` … `jointExistenceWithGap_of_classBlock167`, 38 lines)
  cut the same way. Its module docstring still lists the doors; the `-- PORT:` comment is the record.
- `GoldenArithmetic` imports `GoldenResidue` and resolves to rh-lean's own module (`.lake/intake_build/`), not ym_gap's
  back-port. `HolonomyTrace`, `WindingCopies` import `TraceConcentration` from `plans_2026-11-15/ym_krein_pencil/`.

## Compiles here

`sh intake/raw/plans_2026-11-17/ym_gap_newer/test.sh <Module>` from the repository root, one file at a time, in the order
of `test.sh`'s header; output in `<Module>.out`, modules in `.lake/intake_build_ymnewer/` (gitignored). All twenty: no
errors; warnings only from the style linter (`letI`/`haveI` in a proof: MomentOperator 2, ClassField 1, WindingCopies 1).
The two certificate files take about 25 s each. `AxiomsCheck.lean` (the method of `scripts/whole_axioms.lean`, on these
twenty modules): **524 theorems, all on `propext`, `Classical.choice`, `Quot.sound`** (`AxiomsCheck.out`). No `sorry`, no
`native_decide`; the certificates are `decide +kernel`. During the compiles five other Lean processes were up (idle
language-server workers of other sessions, 0 % CPU), with 21 GB free; the brief's limit is three.

## Quick test: the tables are rh-lean's matrices (`scratch/Tables.lean`, `scratch/Tables.out`)

By `decide +kernel`, in the same order of the classes: ym_gap's `brandt167` is the frozen
`RH.Thesis.Ramanujan167.brandt167` and `RH.Thesis.Framework.Brandt.B167`; its `mass167` is the frozen `mass167`; its
`brandt167_three` is the sealed `RH.Thesis.Framework.Brandt.B3_167` (`Vendor/Nov01/RicciBrandt/BrandtMatrix167.lean`);
`Level23.brandt23` is the sealed `RH.MonsterFlip.brandt23`; `Flip167.flip167` is the frozen `frob167 = (4 6)(7 8)`
(read off the definitions). So `level167_three_ramanujan` is the bound of Ramanujan at `3` for rh-lean's own `B3_167`,
which rh-lean did not have (`plans_2026-11-12/brandt_tower/NOTES.md`: "Nothing at odd primes").

## Per file

Theorem counts from `AxiomsCheck.out`; every file: compiles here, 0 `sorry`, standard axioms only.

| file | what it states | in rh-lean? | thms | door |
|---|---|---|---|---|
| `MomentOperator` | from `L(p²) ≥ 0` and `L((Xp)²) ≤ λ² L(p²)` for the functional `L(Xⁿ) = c n`: a real Hilbert space, a vector `v` and a self-adjoint `T`, `‖T‖ ≤ λ`, `⟪Tᵐv, Tⁿv⟫ = c(m+n)` (`exists_moment_operator`) | new | 4 | no route |
| `GoldenTree` | on the `(q+1)`-regular tree cut at an edge: `C u^{d}` is the Green's function of `(u⁻¹ + qu) − A`; reflection positivity (rank one across the edge); transfer eigenvalue `u`; at `u = φ⁻²`, `q = 3`: `β = 6 − √5`, amplitude `1/√5`, gap `2 log φ`; the fold `‖A f‖² − ‖√u · A f‖²` with contraction exactly `φ⁻¹` (`golden_fold`, `sqrt_eq_one_sub_iff`); the golden point `σ = 2 log φ/log 3` with `3^σ + 3^{1−σ} = 6 − √5`, `½ < σ < 1`, `σ > 7/8`; the ray's transfer operator via `exists_moment_operator` | new | 85 | `RH.YMGapNewer.zeta_ne_zero_of_tree_fold` (below) |
| `PrimeTrees` | the tree at `q` at spectral parameter `s` (weight `q^{−s}`) and at the photon point (`q + 1`, gap `log q`); the cell `{2,3,5}`: kernel `(5/96)/N`, transfer `exp(−Σ nₚ log p)`; `log 2, log 3, log 5` independent over ℕ | new | 15 | no route |
| `GoldenArithmetic` | the tree's gap is twice the regulator of `ℚ(√5)`; amplitude `1/√|d|`; amplitude × gap is the residue of `ζ_{ℚ(√5)}` and `L(1, χ₅)` (on rh-lean's `GoldenResidue`) | new (the constants are rh-lean's `regulator_K`, `residue`, `LFunction_chi5_one`) | 4 | no route |
| `WalkEntropy` | a reversible walk (Ward, detailed balance): loss = Dirichlet form, `dR/dt = −dissipation` for `R = −Σ π log f`, one step does not raise `R`, dissipation ≥ loss of `log f` | new | 16 | no route |
| `LatticeClasses` | `HalfStepFamily` (class table with Ward and Eichler), its walk; with `Ramanujan`: loss contracts by `4q/(q+1)²`, Poincaré with `(√q−1)²/(q+1)`; a certificate (`N·G = Σ aₖvₖvₖᵀ`) proves `Ramanujan`; at level 11 (norms 2, 3) and **at 167, `B₂(167)` and `B₃(167)`**, by kernel-checked certificates | `B₂(167)` bound sealed (`ramanujan167_form_nonneg`), proved again here; **`B₃(167)` bound new** | 55 | no route |
| `Ramanujan167a` | Ramanujan for `B_q(167)`, `q = 5, 7, …, 43` (12 tables, Sage's, and certificates) | new | 73 | no route |
| `Ramanujan167b` | the same for `q = 47, …, 97` (11 tables) | new | 67 | no route |
| `TwoPlaces` | two families on the same classes with the bound: off the constants `⟪u,(1 − z(B_q + B_q'))u⟫ ≥ (1 − z(2√q + 2√q'))⟪u,u⟫`; at `z = 1/(q+q'+2)`; at 167 for norms 2 and 3 | new | 8 | no route |
| `ClassField` | `FieldFamily` (fields over the classes, laws carried by the half-steps): the class profile of a bounded observable follows the family's walk and contracts with the bound; observables the half-steps agree on lose nothing | new | 23 | no route |
| `PolyakovClasses` | the phase coupling `−Σ cᵢⱼ cos(χᵢ − χⱼ)` on a walk: centre symmetry, minimum at flat phase, excess = loss up to a quartic term; with the bound the phases are stiff; at 167 (norms 2, 3) | new | 12 | no route |
| `LinkHolonomy` | link phases `B_A`: `‖(B_Aᵏ)ᵢⱼ‖ ≤ (Bᵏ)ᵢⱼ`, `Re Tr B_Aᵏ ≤ Tr Bᵏ`, the boson–Grassmann term `(r⁻ᵏ − z⁻ᵏ)(Tr Bᵏ − Re Tr B_Aᵏ) ≥ 0`; diamagnetic inequality on a walk | new | 11 | no route |
| `Level23` | `Φ₂` restated from FLT; the three supersingular `j` mod 23 and `Φ₂(jᵢ, Y) = ∏ (Y − jⱼ)^{B₂(23)ᵢⱼ}`; `B₂(23)² + B₂(23) = 1 + 𝟙mᵀ`; the walk at 23 contracts by `(φ/3)²` off the constants, Ramanujan, Poincaré `(5 − √5)/6` | the invariants, `Φ₂` fibres and golden identity sealed (`RH.MonsterFlip`); the family, the rate `(φ/3)²` and its consequences new | 31 | no route |
| `Flip167` | the flip `(4 6)(7 8)` keeps `B₂(167)`, `B₃(167)`, the masses; on its odd plane `B₂² + B₂ = 1`, `B₃² + B₃ = 1`, `B₃ = −1 − B₂`; contraction `(φ/3)²` (norm 2), `(φ/4)²` (norm 3) | `frob167`, `frob167_comm`, `golden_flipOdd167` (norm 2) sealed; norm 3 and the rates new | 28 | no route |
| `Level167Curves` | the fifteen supersingular `j` mod 167 in `𝔽₁₆₇[i]`; `Φ₂(jᵢ, Y) = ∏ (Y − jⱼ)^{B₂(167)ᵢⱼ}`; **the flip is Frobenius `j ↦ j¹⁶⁷`** (`flip167_is_frobenius`), fixed exactly on `𝔽₁₆₇`; `k` half-steps on the odd plane contract by `((φ/3)²)ᵏ` | the `Φ₂` correspondence at 167 is sealed (`Vendor/Nov01/Brandt167Isogeny.lean`, `fibrePoly_phiTwo_ssJ_vendored`, on FLT's `Φ₂`); the Frobenius statement new | 12 | no route |
| `HalfBlock` | integer quaternions: norm multiplicative, `ᾱ(αx) = N(α)x`, 32/48/64 quaternions of norm 3/5/7 | new | 6 | no route |
| `E8Block` | octonion product (eight-square identity, `ᾱ(αx) = N(α)x`); `ℤ[φ]⁴`: the step by `φ`, `A(φx) + A(φ⁻¹x) = 3A(x)`, `A(φx)A(φ⁻¹x) − A(x)² = N(x) ≥ 0` as a sum of squares, the icosian product, the two spaces scaled by `φ²`, `ψ²` | new (built on rh-lean's `Octavians`, `IcosianGroup` readings, not imported) | 36 | no route |
| `HolonomyTrace` | the winding-mode factor `1/(1 − z)`; letter function `z n = Σ xₐⁿ`; confined partition function `≤ exp(z/(1−z)²)`; a spectrum `Dominated` by it has defect `≤ 2B` and, with `z n ≤ C rⁿ`, gap ratio `≤ r` | new | 20 | no route |
| `WindingCopies` | `k` copies: `(Z n)^k`; with the cyclic swap: `Z(kn)`; prime `k` has no folds; flips of 2, 3, 4 copies | new (a twin, not the same statement, of `RH.Bootstrap.Winding`) | 13 | no route |
| `HankelGap` | `hankelDiff` diagonalises over the nodes; nodes with weight are `≤ 1` iff the shifted Hankel form is `≥ 0` on every window; for a symmetric `T`, `μₖ r ≤ 1` on the eigenvectors `v` meets iff the form of `⟪v, Tⁿv⟫` is `≥ 0` (namespace `BrandtBridge.HankelGap`; ym_gap's copy is `brandt_bridge/BrandtBridge/HankelGap.lean` unchanged) | new (rh-lean's copy of brandt_bridge predates it) | 5 | no route |
| `TreeFoldDoor` (rh-lean's, this pass) | `tree_internal_contracts`: GoldenTree's internal map contracts by `φ⁻¹`; `zeta_ne_zero_of_tree_fold`: the sealed golden-fold door with that map as `K` | — | 2 | is the door |

## Doors, from Lean

- **One door applies a result of this folder.** `RH.YMGapNewer.zeta_ne_zero_of_tree_fold` (`TreeFoldDoor.lean`,
  compiled, standard axioms): the sealed `RH.Window.zeta_ne_zero_of_golden_fold` with `K x = internal goldenWeight`
  (GoldenTree's `norm_internal`, `sqrt_goldenWeight`) filling its `hK`. Open input: its `hW`, that the Weil form of `ζ`
  on every window of every level is `‖A g‖² − ‖√(φ⁻²) A g‖² = φ⁻¹‖A g‖²` for some `A`; that is Weil positivity at every
  level (the sealed `RH.GoldenFold.golden_fold_hyps_of_nonneg` gives the converse with `K = 0`), of RH's strength. The
  linear door `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold` would need `A` linear into the tree's physical space, which
  is one complex dimension (the reflected kernel has rank one, `reflection_positive`); that reading is not proved here.
- **No route for the rest.** Searched: every door of `dag/ROUTES.md` §2 (hypotheses), every intake door of
  `dag/intake_graph.jsonl`. No sealed door has a hypothesis about Ramanujan's bound, a Hankel form, level 167, Frobenius
  or a moment sequence. The ones that come nearest:
  - `RH.YMPositivity.rh_of_brandt_realisations` and `RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch`
    take an `RH.BrandtTower`, whose `ramanujan` field is the bound at every prime together with `T_mul`, `T_rec` (the
    Hecke algebra). Tables at the 25 primes below 100 do not make one; the open inputs of both doors (convergence of
    Gram kernels; the Weil form as an Eichler Gram) are untouched by which tower is used.
  - `RH.BrandtSites.rh_of_brandtCert_sites` uses `RH.FillM8` certificates at the prime 2 only; its open input is `hconv`.
  - `RH.Door4.rh_of_hankel_moment_posSemidef`, `rh_of_hankelLimit` take Hankel positivity of the zero moments as their
    input (and depend on `sorryAx`); MomentOperator and HankelGap consume such a positivity, they do not supply it.
  - `RH.RungRoute.riemannHypothesis_of_contraction` (intake, `plans_2026-11-15/compositions/`) wants a complex
  contraction `W` with defect operator and `ξ′/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` for `x − zWx = v`. `exists_moment_operator`
  gives a real self-adjoint `T` of norm `≤ λ` with prescribed moments; joining them would need `λ ≤ 1`, the
  complexification, the defect operator and the moment sequence of `ξ′/ξ` in the Cayley variable. Not written.
- Seal command: none proposed. `TreeFoldDoor`'s open input is Weil positivity, the same as the sealed
  `golden_fold_hyps_of_nonneg` already records for this door; whether that is worth sealing is Tom's call.

## Files here

`<F>.lean` (20 copies, 16 with a `<F>.pin.diff`), `<F>.out` (Lean's output at the pin), `test.sh`, `AxiomsCheck.lean`
and `.out`, `TreeFoldDoor.lean` and `.out`, `scratch/Tables.lean` and `.out`, `ym_gap_index.tsv`. Intake only: not in
the DAG, not sealed.
