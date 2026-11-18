# thesis_final_2026-11-17 — the thesis_final Lean that rh-lean had not taken in

Tom: "anything in thesis final we made a bunch fo lean for yang mills in there some of it may still be in there", "it should
be newer check newer stuff in the thesis final folder", "yeah make tasks for all of these and get them in"; then, to this
session: "just copy it and try it and fix it if broken".

## 1. What was copied, from where

new-physics at commit `2a027234874ce0062f26fa3ae437349c7db4b5f0` (2026-11-17), every file by `git show <commit>:<path>`
(the committed state, not the working tree), paths kept relative to `thesis_final/`; each copy checked byte for byte
against that commit; `thesis_final/` is the same at `af7d56a86`. 62 files:

| copied path (under `thesis_final/`) | files | new since rh-lean's copy of 2026-10-25 (`677706748`) |
|---|---|---|
| `16_riemann_hypothesis/lean_rh_final/RHClose/EisensteinFricke.lean` | 1 | new (2026-10-31) |
| `16_riemann_hypothesis/lean_rh_final/RHClose.lean` | 1 | one line added, `import RHClose.EisensteinFricke`; otherwise the file of `raw/thesis_rh/lean_rh_final/RHClose.lean` (checked with `diff`) |
| `lean/Framework/Substrate/SpinlessBootstrap.lean`, `HagedornGibbsBias.lean` | 2 | new (2026-11-16) |
| `09_strong_yangmills_qed_precision/review_checks_2026-10-29/sheet_swap_icosian/` | 9 | new (2026-10-29/30): the Lean file, its template `.lean.in`, the Sage producer, two Python checks, three JSON receipts, the write-up |
| `15_self_energy_synthesis/lean/` | 49 | never copied before: 38 Lean files (`YMClosure.lean`, `AxiomCheck.lean`, 36 `YMClosure/*.lean`), `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `README.md`, `MATHLIB_AUDIT.md`, `TOOLCHAIN_AUDIT.md`, five `patches/*.patch`; three files changed on 2026-10-29 (`VacuumStability` adds a namespace; `YangMillsMeasure` replaces the false `axiom deligne_eichler_shifted_posDef`, stated for every real matrix, by a proof under the Brandt hypotheses; `YangMillsExistence` updates its axiom list) |

The 2026-11-01 inventory (`raw/plans_2026-11-01/inventory/INVENTORY.md`) had listed these files statement by statement but
not copied them. 12 of the 36 `YMClosure/` files are, up to namespace and import lines, the files already in intake at
`raw/thesis_lean_framework/Framework/Vendored/` (and `Framework/YangMills/StrongResolventContraction.lean`):
`FoldUnfoldOperator`, `FourLevelPackage`, `HeckeOperatorsFromFLT`, `IntegerMassGapPositivity`, `LeeYangAsano`,
`LeeYangClose`, `LeeYangFull`, `LeeYangNSpin`, `LeeYangProof`, `SpinCountsByDecide`, `StrongResolventContraction`,
`YangMillsAtLevel167`. `LeeYangNSpinFull` differs from the `Vendored` one.

Not copied (thesis_final Lean that rh-lean has still not copied): `15_self_energy_synthesis/paper/lean_ym/` and
`lean_ym_sp/` (82 Lean files, `YMClay`, unchanged since 2026-10-11, inventoried 2026-11-01, two ported then into
`plans_2026-11-01/ricci_brandt/`), `lean/LeanSage/` (8 files, a Lean–Sage translation tool), and
`16_riemann_hypothesis/external/` (excluded on 2026-10-25 by the `external/` filter).

Every file was read end to end, except the 15 modules of the sphere-packing port that `EisensteinFricke` compiles against
(§2): they were already in intake (`plans_2026-11-02/sphere_packing_mathinc/`, whose `SOURCE.md` says they were scanned,
not read), and only `E₂_S_transform` (the one lemma used) and `E₂`'s definition were read for this folder.

## 2. How it was compiled

At the pin (Lean v4.33.1, Mathlib `0df444a`), one file at a time, plain `lean` under `lake env`, never `lake build`:
`sh intake/raw/thesis_final_2026-11-17/test.sh <Module>` (oleans into `.lake/intake_build_thesisfinal/`, gitignored;
Lean's output into `out/<Module>.out`; flags `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dpp.unicode.fun=true`, the
lakefile options). The four first failures, before any change, are kept in `out/unported/`.
`axioms.lean` imports every module that compiled and lists, with `collectAxioms` (no `#eval`), every theorem with its
axioms and every `axiom`: `out/axioms.out`. Before each compile the number of compiling or busy `lean` processes was
checked to be at most 3, with at least 8 GB free; the idle language-server processes of other sessions (`lean --server`,
`--worker` at 0 % CPU; five of them, all the time) were not counted.

**Changes made to compile (each saved as a diff in `pin/`; nothing else in any copy changed):**
* `YMClosure/Theorem_YM1.lean`: `import YMClosure.BrandtAsAutomorphicForm` (FLT; nothing in the file uses it) replaced by
  that file's own non-FLT imports, `Mathlib.Algebra.Quaternion`, `YMClosure.CMSZLatticeAtH167`. This unblocks the 16
  modules downstream of it.
* `YMClosure/YangMillsExistence.lean`: the same import dropped; its one use, `example : Type := …BrandtAutomorphicSpace`,
  commented out with its doc comment.
* `YMClosure/NissimDeligneComposition.lean`: `import OSforGFF.OS.Axioms` dropped (named only in comments).
* `YMClosure.lean` (the root): `import YMClosure.BrandtAsAutomorphicForm` dropped.
* `YMClosure/RicciFlowConvergence.lean`: a doc comment with no declaration after it (an error at v4.33.1) made a module
  comment; `phi_minus_inv_phi` and `orbitA_laplacian_prod` re-proved (their `rw [div_sub_div …]`, `rw [sub_mul, …]` no
  longer match the goal at this pin), same statements.
* In the sphere-packing port (`plans_2026-11-02/sphere_packing_mathinc/port/SpherePacking/ModularForms/SlashActionAuxil.lean`,
  line 83): `open ModularForm hiding E₄ E₆` → `open ModularForm`. The port's renaming pass had added `hiding E₄ E₆` to
  every `open ModularForm`, but this file does not import Mathlib's `ModularForm.E₄`, so the `open` failed and every
  `ModularForm.*` lemma after it was unknown (7 errors); its `PORT_LOG.md` says it compiled. Noted in that `PORT_LOG.md`.

**Not fixable here without installing a package** (not done): `YMClosure/BrandtAsAutomorphicForm.lean` (its types are FLT's
`TotallyDefiniteQuaternionAlgebra.WeightTwoAutomorphicForm`, `Dfx`) and `YMClosure/ContinuumBridge.lean` (its `axiom
nissim_master_theorem` and two theorems are stated over OSforGFF's `FieldConfiguration`, `SatisfiesAllOS`). `lgt` is never
imported (named in docstrings only). `RHClose.lean` and `AxiomCheck.lean` are not theorem files; `RHClose.lean` imports the
whole `RHClose` library of the 2026-10-25 copy and was not compiled.

## 3. Per file

Compiles: `yes` = exit 0 at the pin as copied; `yes (pin)` = after the changes of §2. Axioms: `std` = every theorem on
`propext`, `Classical.choice`, `Quot.sound` only (some on fewer). Door: from Lean, against every door and open statement of
`dag/ROUTES.md` §2 and the intake doors; `no route` = no door or open statement takes any of its theorems or anything
equivalent.

| file | what it states (from the Lean) | thms | compiles | axioms | sorry | door |
|---|---|---|---|---|---|---|
| `RHClose/EisensteinFricke.lean` | `eisN N z = E₂ z − N·E₂(Nz)`; `eisN_fricke`: `eisN(−1/(Nz)) = −N z²·eisN z` at every `N ≥ 1`; `eisN_fricke_slash`: `E_N ∣₂ W_N = −E_N` | 4 | yes, on the port's `E2.Transform` (after the port fix) | std | 0 | wired by `EisensteinFrickeDoor` (§4) |
| `RHClose/EisensteinFrickeDoor.lean` (written here) | `eisNM_fricke` on Mathlib's `E2`; `gN_isEven`, `mellin_gN_symm`, `gN_neumann` apply the frozen `RH.BerryKeating` Fricke statements | 5 (+ lemmas) | yes | std | 0 | into `RH.BerryKeating.Boundary.IsEven`, `mellin_fricke`, `neumann_of_isEven`; no RH |
| `RHClose.lean` | import aggregator of the 2026-10-25 `RHClose` library, plus the line above | 0 | not compiled | — | — | no route |
| `Framework/Substrate/SpinlessBootstrap.lean` | closed-form identities of the spinless bootstrap paper read against the thesis (slopes 6, 12, `Λ_V`; the tip `sinh = 1`; `q^s + q^{1−s} = 2√q cosh((s−½)log q)`; the band edges; Mellin symbols with zeros on `Re = ½` or `D/4`; Kerr/CFT values; lattice determinants; jitterbug; glue counts; tetracode; the Frobenius-odd hop at 167; flips and partial flips) and one Hilbert-space bound, `letter_through_potential` (§4) | 96 | yes | std | 0 | no route |
| `Framework/Substrate/HagedornGibbsBias.lean` | polynomial identities: letter polynomials and their Hagedorn roots (`2 − √3`, `1/φ`), tanh form, reflection, Hopf resolution, letter count, Dynkin determinants, Bartholdi/backtrack factors, quartic closed forms, the AdS₅ horizon equation as `1 − λρ + 2ρ²`, the golden pair | 49 | yes | std | 0 | no route |
| `sheet_swap_icosian/SheetSwapIcosian.lean` | core Lean, `decide`: 120 unit icosians; a ℤ-basis of their span; `π′ ∈ 𝕀`, `π′² = −167`, `π′` anticommutes with `i+j+k`; Sage's `O₀` lands in 𝕀; one `π′wπ′⁻¹ ∉ ½ℤ[φ]⁴`. Checks the specific Sage numbers, not the general statements (its own write-up says so) | 5 | yes | `units_ok`, `span_ok`, `pi_ok`, `conj_out` none; `o0_ok` `propext` | 0 | no route |
| `YMClosure/CMSZLatticeAtH167.lean` | `Int.natAbs (-15) = 15`, `15 = 15`, `167 % 15 = 2`, `167 % 3 = 2`, `167 % 5 = 2` (`decide`); one theorem of type `True` | 7 | yes | std | 0 | no route (numerology) |
| `YMClosure/BrandtAsCMSZBigraph.lean` | four theorems of type `True`; `brandtToCMSZ := id` | 4 | yes | std | 0 | no route |
| `YMClosure/FourLevelPackage.lean` | the tables `167, 197, 263, 349` ↦ `15, 17, 23, 29` read back (`decide`) | 9 | yes | std | 0 | no route (numerology) |
| `YMClosure/IntegerMassGapPositivity.lean` | `(q+1)² > 4q` for `q ≥ 2`, and at six primes (`decide`) | 10 | yes | std | 0 | no route (numerology) |
| `YMClosure/SpinCountsByDecide.lean` | a table `8,16,24,32 ↦ 3,7,11,15` read back, its sum `36` (`decide`) | 8 | yes | std | 0 | no route (numerology) |
| `YMClosure/VacuumStability.lean` | `8 > 7`, `8 − 7 = 1`, `8·7 = 56`, `4·36 = 144`, `11+5+13+7 = 36`, … (`decide`) | 12 | yes | std | 0 | no route (numerology) |
| `YMClosure/KreinMassGap.lean` | the same integers again, `(q+1)² > 4q` at 2, 3, 5, 7, their order (`decide`) | 18 | yes | std | 0 | no route (numerology) |
| `YMClosure/FoldUnfoldOperator.lean` | `(q+1)² > 4q`; `14 = 14`, `1 + 14 = 15`, `8 + 1 = 9`; `Fold`, `Unfold` are the type of all linear maps | 11 | yes | std | 0 | no route (numerology) |
| `YMClosure/HeckeOperatorsFromFLT.lean` | FLT's abstract double-coset Hecke operator `A^V →ₗ[R] A^U` (Mathlib only, ported from FLT's `Abstract.lean`), `Module R (fixedPoints G A)`; then a grid of integer specs with `(q+1)² > 4q` | 15 | yes | std | 0 | no route |
| `YMClosure/StrongResolventContraction.lean` | `β ↦ 9 + 4/(β−4)` is a contraction of `[8, 11]` with constant ¼, so it has a unique fixed point there | 5 | yes | std | 0 | no route |
| `YMClosure/SpherePackingStubs.lean` | `π⁴/384 > 0`, `π¹²/12! > 0`; two `Prop := True` | 2 | yes | std | 0 | no route |
| `YMClosure/LeeYangProof.lean` | two-spin Lee–Yang (`lee_yang_two_spins`, `lee_yang_circle_two_spins`), three-spin real, the Blaschke identity, `∏(1+zᵢ) ≠ 0`; `eichler_is_ferromagnetic` is `0 ≤ Λ(n)` (von Mangoldt) | 18 | yes | std | 0 | no route (rh-lean has the n-spin theorem sealed) |
| `YMClosure/LeeYangAsano.lean`, `LeeYangClose.lean`, `LeeYangFull.lean`, `LeeYangNSpin.lean` | the two-spin kernel at each edge, and products `∏(1 + a zᵢ) ≠ 0` | 4, 2, 6, 4 | yes | std | 0 | no route |
| `YMClosure/LeeYangNSpinFull.lean` | `ruelle_core` / `lee_yang_n_spin_ferromagnetic`: `isingZ` with weight `exp(−β·boundary)` is `≠ 0` on the open polydisc | 15 | yes | 11 std; `ruelle_polydisc_bound`, `ruelle_core`, `lee_yang_n_spin_ferromagnetic`, `lee_yang_at_level_167` use `sorryAx` | 1 (`ruelle_polydisc_bound`) | no route: rh-lean's sealed `RH.Ruelle.NSpinFull.lee_yang_n_spin_ferromagnetic` is the same theorem with exponent `−2β`, proved |
| `YMClosure/YangMillsAtLevel167.lean` | `167 = 167`, `3+1 = 4`, `16 > 12`, `[7,8,11,12]` sums to 38; `ContinuumLimitExists` is `∃ S, S = RamanujanBand q`; `CascadeDictionary` is `vertexAt 8 = 4`; restates two-spin Lee–Yang | 22 | yes | std | 0 | no route (numerology) |
| `YMClosure/BrandtAsAutomorphicForm.lean` | `Framework_D := QuaternionAlgebra ℚ (−1) 0 (−167)`, FLT's weight-2 forms on it; `axiom eichler_brandt_dim`; `axiom hecke_commutative`, stated for every two ℤ-linear endomorphisms of the space (not only Hecke operators) | 3 | no: FLT | — | 0 | no route |
| `YMClosure/Theorem_YM1.lean`, `Theorem_YM2.lean` | `(√q − 1)² > 0` for `q > 1`, `(q+1) − 2√q = (√q−1)²`; four rates `> 0`; walk counts `3, 15, 87, 543` read back by `rfl` | 5, 6 | yes (pin) | std | 0 | no route |
| `YMClosure/Theorem_YM3.lean` | `[7,8,11,12]`, `1/√72 > 0`, `(1/√72)² = 1/72`, `11 = 7 + 4` | 10 | yes (pin) | std | 0 | no route (numerology) |
| `YMClosure/ClayCorollary.lean` | the conjunction of the three above; two `Prop := True` | 5 | yes (pin) | std | 0 | no route |
| `YMClosure/CascadeAsProjectiveLimit.lean` | `rung_q` is prime; the "continuum measure" is the infinite product of Dirac measures at `0` with its Mathlib projective-limit property | 6 | yes (pin) | std | 0 | no route |
| `YMClosure/BCSK25SurfaceSumLink.lean`, `Cha21AreaLawComposition.lean`, `CNS25_SigmaModel_FromBrandt.lean` | `½ ≤ (√3−1)² ≤ 1`; hypothesis structures with `True` fields; `Cha21AreaLaw q := Cha21Hypothesis q → True` | 2, 5, 5 | yes (pin) | std | 0 | no route |
| `YMClosure/Viazovska_E8_Cascade_d8.lean`, `CKMRV_Leech_Cascade_d24.lean` | `rung_d 0 = 8`, `196560 = 240·7·9·13`, densities `> 0`, `Prop := True` | 5, 6 | yes (pin) | std | 0 | no route (numerology) |
| `YMClosure/BrandtGJBridge.lean`, `NissimDeligneComposition.lean` | conjunctions of the gap `(√3−1)² > 0`, the fixed point of `StrongResolventContraction` and the two-spin kernel | 4, 3 | yes (pin) | std | 0 | no route |
| `YMClosure/RicciFlowSurgery.lean` | `15 = 12 + 3` and a table of core sizes (`decide`); `axiom framework_confinement`, `axiom confinement_ratio_gt_one` (no theorem uses them) | 21 | yes (pin) | std | 0 | no route (numerology) |
| `YMClosure/RicciFlowConvergence.lean` | `(q+1) − 2√q > 0`; `w ↦ w(1 − dtκ)` is Lipschitz; `φ − 1/φ = 1`, `(3 − 1/φ) + (3 + φ) = 7`, `(3 − 1/φ)(3 + φ) = 11`; `3²+4² = 5²`, `12² − 7 = 137`, …; `axiom b167_dead_edge_count` (unused) | 29 | yes (pin, 2 proofs repaired) | std | 0 | no route (numerology) |
| `YMClosure/YangMillsMeasure.lean` | `deligne_eichler_shifted_posDef`: for `B` with entries `≥ 0`, row sums `q+1`, `dᵢBᵢⱼ = dⱼBⱼᵢ` (`dᵢ > 0`) and `β > q+1`, `diag(d)(βI − B)` is positive definite; its inverse too; then `LatticeQFT` structures built from any positive definite `K` | 30 | yes (pin) | 26 std; 4 use `axiom gaussian_from_pd` (`∃ μ : ProbabilityMeasure, True`); `axiom serre_continuum_limit : True` | 0 | no route |
| `YMClosure/YangMillsExistence.lean` | conjunctions of the above, `(√2−1)² < (√3−1)² < (√5−1)² < (√7−1)²` | 7 | yes (pin) | 5 std; 2 use `gaussian_from_pd` | 0 | no route |
| `YMClosure/ContinuumBridge.lean` | `√q − 1 > 0`; `axiom nissim_master_theorem` over OSforGFF | 6 | no: OSforGFF | — | 0 | no route |
| `YMClosure.lean`, `AxiomCheck.lean` | root import (compiles, pin); `#print axioms` on 20 theorems (compiles; all std) | 0 | yes (pin) | — | — | — |

40 modules of this folder compile (38 with theorems; the root `YMClosure` and `AxiomCheck` have none); 2 do not
(`BrandtAsAutomorphicForm`, `ContinuumBridge`); `RHClose.lean` was not compiled. Totals over the 38: 475 theorems; 465 on the standard axioms only, 4 through `sorryAx` (one
`sorry`), 6 through `gaussian_from_pd`. Five `axiom`s compile here, three more are in the two files that do not.
**Most of `YMClosure` is integer identities proved by `decide` or `norm_num` and theorems whose statement is `True`, or a
conjunction of `(√q − 1)² > 0` with such identities.** It is kept here as it is and wired to nothing.

## 4. What is new to rh-lean, and whether any of it reaches a door

None of it reaches an RH door. `EisensteinFricke` is wired into frozen `RH.BerryKeating` statements (below). No theorem of this folder concludes RH, `ζ ≠ 0` or an equivalence, and none states the
hypothesis of a door or an open statement of `dag/ROUTES.md` §2 (searched there for Fricke, `E₂`, Eisenstein, `isingZ`,
ferromagnet, `PosDef`, `iharaEig`, Hagedorn, letter, `arsinh`, symbol, quaternion, fixed point: no hypothesis takes
any of them).

What rh-lean did not have, as mathematics:
* **`RHClose.EisensteinFricke.eisN_fricke`** — the level-`N` weight-2 Eisenstein combination is Fricke-odd at every `N`.
  Corrected 2026-11-17 (an earlier line here said rh-lean had no `E₂` and no statement using a Fricke sign; both wrong).
  Mathlib at the pin has `EisensteinSeries.E2`, `G2_S_transform` and `E2_slash_action`, so the sphere-packing port is
  not needed (the source's "Mathlib has no `E₂`" is out of date). `RHClose/EisensteinFrickeDoor.lean` (written here)
  restates it on Mathlib's `E2` (`eisNM_fricke`). It then wires it into the frozen Berry–Keating Fricke statements: on the
  axis `z = i u/√N`, `g_N(u) = √u·Re E_N(i u/√N)` is in `RH.BerryKeating.Boundary.IsEven` (`gN_isEven`), the sector of
  `periodizedReg`. The frozen `RH.BerryKeating.Modular.mellin_fricke` gives Mellin symmetry `s ↦ 1 − s` (`mellin_gN_symm`),
  and the frozen `RH.BerryKeating.Boundary.neumann_of_isEven` gives the Neumann datum, given differentiability on `(0, ∞)`
  (`gN_neumann`). All on standard axioms (`out/EisensteinFrickeDoor_axioms.out`). None concludes RH. Other Fricke statements
  in rh-lean are not joined yet: `RH.LocalWeil.FrickeParityGram` / `orbitVec_frickeOdd` (sign on Brandt vectors, photon =
  `+1` under `T p`, the opposite convention), `RH.NaturalHodge.frickeW`, `RH.HornWick.Shed.Level.photon_fr_even`, and
  `RH.FillM8.Deg501.pull_fricke` / `Map23.fricke67`. The Mellin transform of `E_N` is the photon L-function
  `ζ(s)ζ(s−1)(1−N^{1−s})` (`RH.PhotonSector.photon_LSeries`, `RH.Thesis.HeckeLOperator.heckeL_photon_zeta`); stating
  that link needs `E2`'s q-expansion (`E2_eq_tsum_cexp`), not done.
* **`SpinlessBootstrap.hecke_eigenvalue_cosh`**: `q^s + q^{1−s} = 2√q cosh((s − ½) log q)` for real `s`, `q > 0`. The
  frozen `RH.Thesis.GraphCasimir.iharaEig q s` is the right side; rh-lean has its values at `s = 0, 1` only
  (`photon_eigenvalue`, `photon_eigenvalue_one`). With this, `iharaEig q s = q^s + q^{1−s}` at every real `s` is one line.
  It reaches no door: no door takes `iharaEig`.
* **`SpinlessBootstrap.letter_through_potential`**: for `K` between `⟪v,e⟫²` and `⟪v,e⟫² + ℓ(‖v‖² − ⟪v,e⟫²)` and a symmetric
  contraction `D`, `⟪f, DKDf⟫ ≤ ℓ‖f‖²` whenever `Df ⟂ e`, and `⟪De,e⟫² ≤ ⟪e, DKDe⟫`. A transfer-step bound with no
  counterpart here; no route.
* **`YangMillsMeasure.deligne_eichler_shifted_posDef`** (proved): the shifted Brandt form `diag(d)(βI − B)` is positive
  definite for `β > q+1`, from non-negativity, row sums and reversibility alone. Close to the sealed
  `RH.YMDictionary.finite_massGap` (which works on a `BrandtTower`); no route.
* Smaller, in `SpinlessBootstrap`: `ramanujan_interval_inversion` (`(√q−1)²(√q+1)² = 1 ↔ q = 2`), `symbol3_zeros_on_critical_line`,
  `symbolD2_zeros_on_axis` (zeros of explicit low-degree polynomials), `partial_flip_term` (`1 − (1 − 2t)P`), the tetracode,
  the `[111]` stacking path. In `HagedornGibbsBias`: the tanh form, the reflection `z(y) + z(1/y) = 2`, the Bartholdi family,
  the quartic closed forms, the AdS₅ horizon equation as the Hecke factor; rh-lean's `plans_2026-11-16/hawking_page/` already
  has `z`, `yH = 2 − √3` (`yH_quad`, `z_yH`), the sector letter functions and their Hagedorn points (`sectors_golden`,
  `sectors_rational`), and `density_nonneg_iff`.
* `SheetSwapIcosian`: an explicit embedding of the order of `(−3, −167)` in the icosians with `π′² = −167` (`decide` on
  Sage's numbers); nothing in rh-lean is about icosians.

## 5. SpinlessBootstrap against rh-lean's reading of the same paper

rh-lean read hexagon:2611.00174v1 in `plans_2026-11-16/modular_bootstrap/` (`Paper.lean`, `StepThree.lean`, `Midpoint.lean`,
`Winding.lean`, sealed `Vendor/Whole/Nov16/Bootstrap.lean`, `StepThree.lean`, `Winding.lean`). Compared by name and content
(declaration lists of all five files, then `grep` over `intake/`, `Vendor/`, `Theorems/`, `Definitions/`). Already in rh-lean:
`xStar`, `Λ_V` (`lamV`, `inv_lamV`, `6 < lamV < 12`), `sinh`, `cosh`, `exp` at the tip and `e^{±2πx*} = 3 ± 2√2`
(`sinh_pi_xStar`, `cosh_pi_xStar`, `exp_pi_xStar`, `exp_two_pi_xStar`, `exp_neg_two_pi_xStar`), the uniformizing map and
its fold (`unif_tip`, `unif_fold`, `spectral_curve`), the Kerr rung of a prime with mass `(p+1)/4`, spin `√p/2` and
horizons (`RH.Bootstrap.Kerr.rung_D`, `rung_horizons`, `euler_term_kerr`), the touch at the spectral angle
(`RH.Bootstrap.StepThree.rung_touch`, `touch_is_photon`), the flipped term (`kerr_flip_term`), the half flip
(`plans_2026-11-16/shell_ladder/ShellLadder.half_flip`), `(√p − 1)²` three ways (`Midpoint.gap_three_ways`).

What rh-lean lacks (all theorems of the file, grouped; nothing in rh-lean states them):
* the slope as a function with `slope (1/2) = 6`, `slope 0 = 12`; `cosh(2 arsinh 1) = 3`, `2cosh(2πx*) = 6`;
* the Brown–Henneaux dictionary (`hellerman_is_hawking_page`, `hp_energy_is_quarter`, `btz_threshold_is_eighth`,
  `best_energy`, `hp_temperature_times_area`, `entropy_at_best_slope`);
* `uniformizing_discriminant` (`(Λ−1)² − 4Λ` factored over `3 ∓ 2√2`), `ramanujan_interval_inversion`;
* `hecke_eigenvalue_cosh`, `band_relation_is_hecke`, `sheet_exchange_is_functional_equation`, `photon_past_tip`;
* the Mellin symbols `symbol1`, `symbol3`, `symbolD1`, `symbolD2`, their parity and the location of their zeros;
* the Kerr/CFT values in the paper's variable (`kerrB`, `kerr_four_dim_self_dual`, `cell_b_sq`, `cardy_level`,
  `cell_central_charges`, `holomorphic_as_spinless`);
* the BTZ banner (`banner_dimension`, `bf_bound`, `probe_regime`, `probe_thresholds`, `banner_ladder_step`, `banner_values`,
  `hp_chaos_exponent_ratio`, `banner_phases`);
* the lattices as spectra (`lattice_determinants`, `level_two_rescaling`, `gaps_against_line`, `virasoro_against_twin`,
  `line_norms`, `virasoro_count_c12`, `e8_count_c4`, `free_fermion_line`, `shell_is_not_sqrt_q`, `modular_gap`);
* the jitterbug and the Bain path (`jitterbug_tight_frame`, `jitterbug_degree_four`, `jitterbug_icosahedron`,
  `jitterbug_magic_cosines`, `wick_magic_gap`, `bain_reflection`, `jitterbug_turn*`, `stacking_path_reflection`,
  `stacking_gap_minimum`);
* the glue sectors (`glue_weights`, `gluing_counts`, `gluing_counts_three_ways`, `stacking_label_square`, `tetracode`,
  `sector_group_orders`, `golden_S_matrix`, `rung_T_phase`);
* the Frobenius-odd sector at 167 (`frobenius_odd_hop`, `frobenius_odd_eigenvectors`, `no_conjugate_edge_no_phi`,
  `two_pair_odd_sector`, `odd_sector_census`, `golden_hecke_ladder`, `golden_trace_class_numbers`), the flips
  (`flip_is_root_exchange`, `three_flips`, `fcc_shells_flip`, `kerr_rung_three_omega`, `ergo_touch`, `eisenstein_touch_angle`);
* the 2026-11-16 Kerr section beyond what is listed above as present: `deligne_gap_is_extremality` in the form
  `(√q ∓ 1)² = 4(M ∓ a)`, `gap_pos_iff_horizons_distinct`, `partial_flip_term`, `half_flip_term`, `half_flip_ergosurfaces`
  (the half flip at every `t`), `touching_is_spectral_angle`, `letter_flip_fraction`, `partial_flip_decays`;
* `letter_through_potential`.

Of these, only `hecke_eigenvalue_cosh` and `letter_through_potential` are more than closed-form identities. None reaches a door.

## 6. Filed

`dag/backlog.tsv`: one row per Lean file, all `no route`. `scripts/intake_modules.tsv`: 39 rows, every module that compiles
except `AxiomCheck` (it only prints axioms), each with its `root`; before them, 15 rows for the port modules
`EisensteinFricke` needs. Tested with `test.sh` (the lakefile flags), not yet
with `scripts/intake_graph.py` (which compiles without them). `scripts/viewer.py` `AREA_OF_PREFIX`: the new namespaces.
Nothing sealed, nothing in the DAG.
