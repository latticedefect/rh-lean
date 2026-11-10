> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# The intake of 7–8 November on the proof path: every door, every open statement (2026-11-09)

Tom: "a lot of new exciting work got done needs to be rbought in to the sealed", "check them out", "can we plan the proof
path on stuff", "Write it up". Read the Lean, not this page, when they disagree; `dag/ROUTES.md` is generated from Lean and
is the authority on what is sealed, open and live (read here at `cc12f157`: 4071 frozen statements, 99 doors, 46
equivalences with RH, 8 open statements). This page changes nothing in the DAG: no statement, solution, lock,
`dag/nodes.yaml`, `dag/backlog.tsv` or `LIVE_PROOF.md` edit comes with it.

Status words:
- **SEALED**: a frozen statement with its proof (`dag/ROUTES.md`). **OPEN**: frozen, `by sorry`.
- **INTAKE**: in an intake file that compiles alone with `lake env lean` from the repository root at the pin; on 2026-11-09
  the kernel was asked for the axioms of every theorem of the file and answered `[propext, Classical.choice, Quot.sound]`
  or fewer. Not in the DAG.
- **READ**: read end to end on 2026-11-09, not compiled here (the file needs another tree or scratch modules).
- **NOTES**: stated by the folder's notes or a receipt, not re-checked here.
- **TO STATE**: not written in Lean. **READING**: an interpretation, nothing checked.

## 0. What was read and checked

Every unsealed Lean file of `intake/raw/plans_2026-11-07/` and `plans_2026-11-08/` (the 65 rows of `dag/backlog.tsv`
marked `UNFILED` or `TEST` for those days, and the tests and one script beside them), `plans_2026-11-01/paths/WeilHodge.lean`,
the two door sources `intake/raw/brandt_bridge/BrandtBridge/{PhotonRenorm,SymmetricLevels}.lean`, the notes of each folder
and `dag/plans/2026-11-07_weil_eichler_chain.md`: 69 files and the two sources, end to end.

- 54 files compile alone from the repository root. For 43 of them the kernel was asked about every theorem (about 900
  declarations); the other 11 (`connes_quadratic/` six, `kerr_superradiance/` three, `DoorsFromSource.lean`,
  `HarchDischarge.lean`) print the axioms of every theorem themselves. All are on the trio or fewer, except three
  declarations of `weil_positivity/HeckeMatch.lean` on `sorryAx` (`exists_primeHeckeSet_injective_cosets`,
  `geomFibreCount`, and the target theorem that uses both).
- 15 files do not compile alone and are READ only: seven of `weil_deligne/` (they need `StacksFrontier` or the chain
  layout scripts), eight `level_three/` leftovers (they import scratch modules).
- Not read: `intake/raw/lattice_collab/` (862 files), `intake/MANIFEST.md`, `intake/LOG.md`, the AxiomMath and Stacks byte
  copies, `weil_deligne/stacks_closure/`, `weil_positivity/axiommath_mathlib_only/`, the Python scratch scripts of
  `rung_two/`, the 583 generated-number lines of `level_three/kernel_block/MomentsTest.lean`.

## 1. The path today

```
RiemannHypothesis (Mathlib)
 └ RH.riemann_hypothesis ............................................ SEALED, rests on the open statement below
    └ RH.Stitch.riemannHypothesis_of_widen_core (hcore) ............... SEALED
       ├ base: RH.Stitch.B2.photonFree_le_two (levels 1 < x ≤ 2) ....... SEALED
       └ RH.Stitch.TransferStep.widen_core, every n ≥ 2 ............... OPEN (the one hole; at n it is PFLevel (n+1),
                                                                        sealed widen_core_iff)
RH.LevelThree.KernelBlock.pfLevel_three_kernel : PFLevel 3 ............ SEALED, loose (no route uses it)
```

`loogle_connections/Connections.lean` (INTAKE, 18 theorems) proves that the open inputs of the live, rung, fold,
curve-tower, de Bruijn–Newman, Li and window routes are one statement (`widen_core_iff_rungMap_all`,
`widen_core_iff_lambdaT_le_zero`, `widen_core_iff_li_nonneg`, `rungDefinite_all_iff_rh`, `curveTowerLimit_iff_rh`,
`allLevels_iff_rh`, `windowPositivity_iff_rh`), and that the photon routes ask for RH together with GRH for `χ₋₃`
(`photonTower_iff_zeroFree`). So there is one hole in several forms; the plan is about which forms the DAG records, and
the one chain in the intake that starts from the hole and aims at a contradiction (§4).

## 2. Stage 1 — the map says what is proved (no new mathematics)

| # | move | from | what it needs | effect |
|---|---|---|---|---|
| 1.1 | level 3 onto the live path | SEALED `pfLevel_three_kernel`, `widen_core_iff` | a new open statement, `widen_core` for `n ≥ 3` (name fixed at staging); the frozen `widen_core` closed by composition: `n = 2` from level 3 through `widen_core_iff`, `n ≥ 3` from the new node (the term and its check: §2a) | `FinalCheck`'s `sorryAx` traces to the `n ≥ 3` node; `RH.LevelThree` is no longer loose |
| 1.2 | close `RH.PhotonRenorm.riemannHypothesis_of_renormalized` and `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` | the source proofs in `brandt_bridge/BrandtBridge/PhotonRenorm.lean` (line 223) and `SymmetricLevels.lean` (line 131), READ; replayed verbatim against the frozen statements in `loogle_connections/DoorsFromSource.lean` (INTAKE) | the pipeline's Vendor path for the two source modules (each proof goes through a `def … : PhotonTower` whose `converges` field carries a proof, which is why unit 8 generated statements only). The statements were generated from `@406163015`, the intake copy is `@677706748`: the unit says which it uses | two OPEN doors become SEALED doors with hypotheses; the root does not move |
| 1.3 | file the refutation of `RH.NaturalHodgeWiring.windowRealisation_tower` | `natural_hodge/RealisationNoGo.lean` `windowRealisation_tower_false` (7 Nov, INTAKE) and `loogle_connections/WindowTowerRefuted.lean` `not_windowRealisation_tower` (8 Nov, INTAKE) | one of the two as `Refutations/R_<id>.lean`, which nothing builds or counts yet (§2a); `Refutations/README.md` still says "on its own `refute/<id>` branch", against the no-branches rule of 2026-11-06; `LIVE_PROOF.md` §8 has the 8 November proof only | the node stays frozen with its refutation; the route's door (§7 row 53) has a false hypothesis |
| 1.4 | rest `RH.RungRoute.rungMap_all` on the hole | `rungMap_all_iff_rh` (INTAKE, `Connections.lean`) and SEALED `RH.riemann_hypothesis` | `Connections.lean` sealed first (§3 item 2.3); then a composition. Tom's decision (§10) | `rungMap_all` stops being a separate open node |

On 1.3, the two proofs fail the statement in different ways. The 8 November proof uses only the field `weil_eq` at level 2
and the finite target of `v 2` (a rank count on `2H + 2` bumps against `weilForm_pos_le_two`). The 7 November proof uses
`weil_eq` with `hecke` at the level prime and `fricke_fixed`, at any level, and no finiteness: the two fields force `v` to
vanish on the Fricke defect `heckeW_p g − g`, where `frickeVisible` proves the Weil form positive. A corrected statement
has to survive both arguments; enlarging the target alone does not.

After stage 1 (with 1.4): open statements are the hole for `n ≥ 3`, `RH.Golden.goldenRH`, and the two Connes–Consani
nodes `RH.Thesis.CC.Skel.sonin_trace_identity`, `eps_form_bound`; one statement is refuted.

## 2a. How each move wires in (Tom: "but did you think about how those would wire in"; checked 2026-11-09)

Today's wiring, read off the solutions. The root's solution applies `RH.riemann_hypothesis_of_zeta_ne_zero` to the leaf;
the leaf's solution is `RH.Hub.leaf_iff_mathlibRH.mpr (RH.Stitch.riemannHypothesis_of_widen_core (fun n hn h =>
RH.Stitch.TransferStep.widen_core n hn h)) s hs` (`dag/plans/2026-11-06_wire_leaf.md`). `widen_core` is the only open
statement that any solution consumes: no file of `Theorems/` or `Solutions/` names `goldenRH`, `rungMap_all` or
`windowRealisation_tower` outside its own statement. Each of those sits beside a door that takes the same proposition as a
hypothesis; closing or refuting one moves nothing else.

Method. Each term below was appended to the frozen statements it uses (and, where it uses an intake theorem, to that
intake file with its `#print` lines dropped) and piped to `lake env lean --stdin` from the repository root at the pin; no
file was written. Import closures were computed from the `import` lines of the repository's modules.

**1.1, level 3 onto the live path.** The same move as the wiring of the leaf: a statement node for the open input, and
the closing line of the frozen `widen_core` set to a composition.

```lean
theorem core_two :
    ∀ g : ℝ → ℝ, IsWindow (((2 : ℕ) : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm ((2 : ℕ) : ℝ) g :=
  (RH.Stitch.TransferStep.widen_core_iff (n := 2) le_rfl).mpr
    ((show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num) ▸ RH.LevelThree.KernelBlock.pfLevel_three_kernel)

-- hge3 : the new open statement, the step for n ≥ 3, in the shape of widen_core with `3 ≤ n`
theorem widen_core_wired (hge3 : _) (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (Nat.eq_or_lt_of_le hn).elim (fun h2 => h2 ▸ core_two) (fun h3 => hge3 n h3 h)
```

- Both elaborate (with `hge3` written out in full); `#print axioms`: `[propext, Classical.choice, Quot.sound]` with `hge3`
  a hypothesis. With `hge3` an open statement the line gains `sorryAx`, from that node.
- The term is frozen statements applied to each other except for `by norm_num` (the cast `3 = ↑2 + 1`) and
  `Nat.eq_or_lt_of_le` (the split). If a composition may not carry them, `core_two` and `widen_core_wired` go through a
  small sourced unit first and the closing composition is a plain application.
- No cycle: the import closures of the statements of `widen_core_iff` (112 repository modules) and of
  `pfLevel_three_kernel` (100) contain neither the statement of `widen_core` nor the root.
- The leaf's solution is unchanged (it already applies `widen_core`). `FinalCheck` prints the same line.

**1.2, the two photon doors.** `DoorsFromSource.lean` is the check: the source bodies, with the `def … : PhotonTower` as a
local definition, typecheck against the frozen `RH.PhotonSector.riemannHypothesis_of_photonTower`,
`RH.PhotonRenorm.E_ne_zero`, `RH.PhotonRenorm.E_differentiable` and the frozen structures; trio. Two mechanisms: the
Vendor path (`scripts/pipeline/vendor.py`; the folder's notes name it), or a generated solution that carries the
definition internally (eight files of `Solutions/` already carry internal definitions). `Definitions/` has no
`toPhotonTower`; as a node it would be a new definition, a freeze.

**1.3, the refutation.** Both intake theorems state `¬ windowRealisation_tower_statement`, the negation of the frozen
statement verbatim. Three things are missing:
- `lakefile.lean` declares the libraries `P2M`, `Certificates`, `Vendor`, `Definitions`, `Theorems`, `Solutions` and the
  executable `FinalCheck`; there is no `Refutations` library, so `lake build` would not compile `Refutations/R_<id>.lean`.
  The lakefile is frozen; a change needs Tom's yes.
- `scripts/routes.py` reads "open" from `dag/routes.jsonl` and has no notion of a refutation: the node stays in the open
  count until the route scripts read `Refutations/` (`scripts/graph.lean` already mentions it).
- The README's branch wording (§2, 1.3).
Without the library the alternative is an ordinary sealed statement `¬ windowRealisation_tower_statement` in `Theorems/`
with its generated solution; the open count then still shows the refuted node.

**1.4, `rungMap_all` on the hole.** `RH.Connections.rungMap_all_iff_rh.mpr RH.riemann_hypothesis` has the frozen type of
`rungMap_all`; it elaborates; `#print axioms`: `[propext, sorryAx, Classical.choice, Quot.sound]`, the `sorryAx` being the
hole's. A plain application once `rungMap_all_iff_rh` is sealed. No cycle: the root's import closure (121 repository
modules) does not contain the statement of `rungMap_all`, and the closure of `Connections.lean`'s imports (630) contains
neither it nor the root.

**2.1, route 1.** As a door: `riemannHypothesis_of_no_null_vector` applies the sealed
`RH.Stitch.riemannHypothesis_of_widen_core`; nothing else moves. As the live path (§10, decision 3): the `n ≥ 3` node of
1.1 closed by `RH.Connections.NullWindow.widen_core_of_no_null_vector n (Nat.le_of_succ_le hn) h (hno n hn h)`, with `hno`
a new open statement (no critical null vector for `n ≥ 3`); it elaborates, trio with `hno` a hypothesis.

**2.2, the shell.** Correction to the first reading of this plan: the file has no door. `widen_core_of_crossBound`
concludes the step at one `n ≥ 10¹⁰`, not RH, so sealing it alone adds no route to `dag/ROUTES.md` §2 and its statements
would be loose. Three ways (§10, decision 4):
- a door, TO STATE: RH from the step for `2 ≤ n < 10¹⁰` and `CrossBound n` for `n ≥ 10¹⁰` (from the sealed
  `riemannHypothesis_of_widen_core`);
- on the live path: the hole for `n ≥ 10¹⁰` closed by `fun g hg hM => RH.Connections.WidenShell.widen_core_of_crossBound n
  hn h (hC n hn h) g hg hM`, with `hC` an open `CrossBound` statement (it elaborates, trio with `hC` a hypothesis); the
  hole is then two open nodes, `3 ≤ n < 10¹⁰` and `CrossBound` from `10¹⁰`;
- loose, explained by this page.

**2.3, 2.4, the equivalences.** Nothing to wire: they enter `dag/ROUTES.md` §3. No door uses them, so §4 counts them as
loose unless something consumes them (1.4 consumes `rungMap_all_iff_rh`). `sectors_no_harch`, `riemannHypothesis_of_poincare`,
`rh_of_toeplitz_kernels` and `rh_of_spectral` conclude RH and enter §2 as doors with their hypotheses.

## 3. Stage 2 — the hole's sharper forms, sealed as doors and equivalences

| # | what | Lean (INTAKE) | hypothesis left | note |
|---|---|---|---|---|
| 2.1 | route 1, the null window at the critical level | `null_window/NullWindow.lean` (117 theorems): `null_vector_of_failure`, `widen_core_of_no_null_vector`, `riemannHypothesis_of_no_null_vector`, with `PosAt`, `IsNullVector` | for every `n ≥ 2` with `PFLevel n`, no critical level `y* ∈ [n, n+1]` carries a null vector of `W_n` | Tom 2026-11-08: "lets make a note to do that when me move from intake". The hypothesis is a reformulation of the step, not a weakening (the notes' assessment); only this direction is in Lean |
| 2.2 | the shell: the step as one cross-term inequality | `widen_shell/WidenShell.lean` (62): `shell_pos` (`n ≥ 10¹⁰`), `shell_split`, `posAt_succ_iff_crossBound`, `crossBound_of_relative`, `widen_core_of_crossBound` | `CrossBound n` (`B_n(a, e)² ≤ W_n(a) W_n(e)` for photon-free level-`n` windows `a` and shell windows `e`) | for `n ≥ 10¹⁰` and `PFLevel n` the step at `n` is exactly `CrossBound n`. One unit with 2.1 on shared definitions: the file re-declares `cross`, `weilB`, `PosAt`, `weilForm_add` and seven lemmas of `NullWindow.lean` in another namespace |
| 2.3 | the open inputs are one statement | `loogle_connections/Connections.lean` (18), `HarchDischarge.lean` (`sectors_no_harch`) | — | `sectors_no_harch` removes `harch` from two doors (§7 rows 58, 85); it is in the root namespace |
| 2.4 | further equivalent forms | `paths/WeilHodge.lean` (`weilHodgeIndex_iff_photonFree`, `rh_iff_weilHodgeIndex`); `zq_switch/MagicMap.lean` (`widen_core_iff_poincare`, `riemannHypothesis_of_poincare`); `fold_step/FoldStep.lean` (`rh_iff_abscissa`, `foldStepAt_four_iff_quasiRH`); `connes_quadratic/Helicity.lean` (`rh_iff_no_antiAligned`); `kerr_superradiance/WardSpectral.lean` (`spectral_iff_rh`) | — | each restates the hole or a sealed equivalence; none closes it |

Sealing 2.1 adds one route to `dag/ROUTES.md` §2 (its door); 2.2 has no door in the file and adds none as it stands (§2a).
`FinalCheck` does not change. Whether the live hole itself is moved onto route 1's hypothesis is Tom's decision (§10).

## 4. Stage 3 — route 1, link by link

The only chain in the intake that starts from a failure of the step and aims at a contradiction. `g*` is the null vector,
`y*` the critical level, `W_n` the Weil form at level `n`.

| link | statement | status | where |
|---|---|---|---|
| 1 | a failure of `widen_core` at `n` gives `y* ∈ [n, n+1]` and a null vector `g*` (even, `L²`, photon-free, `W_n(g*) = 0`) with the weak Euler–Lagrange equation `B_n(g*, h) = 0` on photon-free windows of level `y*` | INTAKE | `NullWindow.lean` `null_vector_of_failure`, `null_vector_euler_lagrange` |
| 2 | the Weil form at level `x` is the form of one real distribution on `[0, log x]`, and its matrix in the basis `U_n` is the sealed `SpecialQ` | INTAKE, in two files: `Prop41.lean` `specialQ_qWeil` (matrix side), `ArchLevy.lean` `weilForm_eq_pairing_convStar` (function side). Not one Lean statement: both files declare `archPair`, `convStar`, `levyW`, `levyW_nonneg`, `measurable_levyW`, `integrableOn_levyW_Ioi` in `RH.ConnesVSQuad` and cannot be imported together (the folder's NOTES line 18 says no name repeats) | `connes_quadratic/` |
| 3 | H1 of `RH.ConnesVS.theorem_6_1`: a lower bound on every truncation | INTAKE, for the unconstrained form (no photon constraint, no evenness) at `λ* = lamStar x` | `Prop41.lean` `H1_weil`, `theorem_6_1_weil` |
| 4 | `g*` is the ground state of that unconstrained form (the constraints inactive, `λ* = 0` at `y*`) | OPEN, TO STATE | — |
| 5 | H2: the ground state is simple and isolated (a gap `δ > 0`) | OPEN. `thesis_gaps/PinningLemma.lean` (INTAKE) proves simplicity and evenness for abstract ladders: its `prolate` and `weil` are free functions `ℝ → ℕ → ℝ`, tied to the prolate eigenvalues and the Weil spectrum by no theorem, under the budget `(1 + ρ)^4 < K` (`UniformPinningInput.budget`, open) | — |
| 6 | H3 (even truncations approximating the ground state), `ξ ∈ ℓ²`, `ξ` even | OPEN. `hU` is removed (`Gaps.lean` `hU_of_ne_zero`, `theorem_6_1''`, INTAKE) | — |
| 7 | then every zero of the transform of the ground state is real | SEALED `RH.ConnesVS.theorem_6_1`; function form `theorem_6_1_L2` (INTAKE) | unit 42; `Gaps.lean` |
| 8 | a failure of the step forces an off-line zero into `ĝ*` | OPEN, no source in the DAG, the intake or the thesis; the route's notes: "this is the content of RH" | — |

- Link 8 is where RH sits. Until something supplies it, route 1 says what a counterexample has to look like; it does not
  prove there is none. `RH.Wire.riemannHypothesis_of_weil_eq_onLine` (SEALED door, §7 row 92) is the statement it would
  have to reach (READING).
- Link 4 needs an argument at the critical level, not a general identification: by the receipts quoted in the notes the
  two minima differ at level 3 (whole form `2.487·10⁻⁸` at `x = 2.99`, `2026-10-30_ground_state`; photon-free
  `9.451·10⁻⁴` at `x = 3`, `2026-11-01_widen_budget`) (NOTES).
- Caveats recorded by the notes: the sealed `RH.ConnesVS.ftl2 ξ` vanishes on `2πℤ` for every `ξ` (the extra zeros are real,
  no sealed conclusion is wrong, the docstring of `ftl2` is false there); `g*` is not known to be smooth.

## 5. Targets that are not RH-strength

| target | what exists | what it gives |
|---|---|---|
| link 2 as one Lean statement | the two halves (§4 link 2) | `theorem_6_1_weil` stated on the DAG's `weilForm`; needs the six duplicate declarations resolved |
| shell positivity for `3 ≤ n < 10¹⁰` | `weilForm_shell_margin` (INTAKE); the bound turns positive near `2·10⁶` and is proved from `10¹⁰` (the constant `5.39` of `archKernel_ge_zero_val` is too crude below) | `posAt_succ_iff_crossBound` for those `n` |
| level 4 (`widen_core` at `n = 3`) by a kernel certificate | the thesis's arb certificate at `x = 4.99`, `J = 345`, `λ_cert = 7.91·10⁻¹⁸` (NOTES, `thesis_gaps/NOTES.md` §1); unit 50's method at `x = 7/2`, `J = 70` | the hole moves to `n ≥ 4`. Margins fall about `10⁻⁵` per unit of level, so this buys single levels only |
| Connes–Consani Theorems 7 and 11 | `sonin_trace_identity`, `eps_form_bound` OPEN with sealed reductions (`Fill.N1_of_M3_M5`, `Fill.N2_of_U`) | nothing on a route: `cc_theorem1_translated` concludes what the sealed `photonFree_le_two` already gives (NOTES, `loogle_connections/NOTES.md` §2c) |

## 6. The eight open statements

| open statement | what it is | intake of 7–8 November | plan |
|---|---|---|---|
| `RH.Stitch.TransferStep.widen_core` | the hole, RH (`widen_core_iff_riemannHypothesis`, SEALED) | level 3 is its `n = 2` case; forms 2.1, 2.2, 2.4; route 1 | 1.1, then stage 2 and §4 |
| `RH.Golden.goldenRH` | `ζ · L(χ₅) ≠ 0` on `Re s > ½`: RH and GRH for `χ₅` | `golden_residue/GoldenResidue.lean` (108, INTAKE): `dedekindZeta_eq` (`Re s > 1`), `LFunction_chi5_one`, `residue`, facts at `s = 1`; `zq_switch/GoldenRH.lean` (the golden form through level 4), `GoldenStep.lean` | stays open; it cannot rest on the hole. By the notes' receipts the golden form decays about `3.3×` per level and gives no fixed gap (NOTES) |
| `RH.NaturalHodgeWiring.windowRealisation_tower` | the natural Hodge route's input | false as frozen, two INTAKE proofs | 1.3; a corrected statement is TO STATE |
| `RH.PhotonRenorm.riemannHypothesis_of_renormalized` | a door | proof in its source | 1.2 |
| `RH.RungRoute.rungMap_all` | RH (`rungMap_all_iff_rh`, INTAKE) | `Connections.lean` | 1.4 |
| `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` | a door | proof in its source | 1.2 |
| `RH.Thesis.CC.Skel.sonin_trace_identity` | Connes–Consani Theorem 7 (published) | none | stays open, off every route (§5) |
| `RH.Thesis.CC.Skel.eps_form_bound` | Connes–Consani Theorem 11 (published) | none | stays open, off every route (§5) |

## 7. Every door of `dag/ROUTES.md` §2 against the intake

Hypotheses by the names `dag/ROUTES.md` prints (their types are there). "nothing": no file of 7–8 November supplies or
restates the hypothesis. "—": the door has no input to supply (the root, a conversion, or an unconditional fact).

| # | door | hypotheses | intake of 7–8 November | left |
|---|---|---|---|---|
| 1 | `RH.Stitch.riemannHypothesis_of_widen_core` (LIVE) | `hcore` | level 3 is `hcore` at `n = 2` (SEALED, loose); `widen_core_of_no_null_vector`, `widen_core_of_crossBound`, `widen_core_iff_poincare` restate the step (INTAKE) | `hcore` for `n ≥ 3` |
| 2 | `RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree` (LIVE) | `h` | `weilHodgeIndex_iff_photonFree`, `spectral_iff_rh` (INTAKE): equivalent forms | the same statement |
| 3 | `RH.Thesis.Transfer.zeta_ne_zero_of_base_and_transfer` (LIVE) | `hbase`, `hstep` | `hbase` is SEALED; `hstep` as row 1 | `hstep` |
| 4 | `RH.riemann_hypothesis` (LIVE) | none | — | the hole |
| 5 | `RH.riemann_hypothesis_of_zeta_ne_zero` (LIVE) | `hzf` | — | — |
| 6 | `RH.zeta_ne_zero_of_half_lt_re` (LIVE) | none | — | the hole |
| 7 | `RH.BerryKeating.Operator.riemannHypothesis_of_berryKeating` | `hA`, `hspec` | nothing | both |
| 8 | `RH.CascadeBridge.rh_of_cascadeBridge` | `C` | part (A), the per-level Hodge input: the Weil–Eichler tests of `weil_deligne/` and `weil_positivity/` (TEST rows of the backlog; external results as hypotheses; the link φ open; `HeckeMatch.lean` with two `sorry`) | (A) as `dag/plans/2026-11-06_tower_route.md`; (B) the window map, RH-strength |
| 9 | `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` | `h` | nothing | `h` |
| 10 | `RH.Companion.companionUnitary_imp_leaf` | `h` | nothing | `h` |
| 11 | `RH.Companion.companionUnitary_imp_mathlibRH` | `h` | nothing | `h` |
| 12 | `RH.Companion.companionUnitary_imp_thesisRH` | `h` | nothing | `h` |
| 13 | `RH.ConnectLeeYang.leaf_of_leeYang_stages` | `ha`, `hL`, `hL2`, `hLζ`, `hconv` | nothing | all |
| 14 | `RH.ConnectLeeYang.rh_of_deBruijn_sequence` | `hc`, `hd`, `hreal`, `hconv` | nothing | all |
| 15 | `RH.ConnectLeeYang.rh_of_leeYang_approximants` | `hPd`, `hσ`, `hc`, `hLY`, `hSI`, `hconv` | `connes_quadratic/Toeplitz.lean` (INTAKE): kernel polynomials of positive semidefinite Toeplitz matrices satisfy `hLY` and `hSI` (`kernel_poly_leeYang`); `rh_of_toeplitz_kernels` applies the door | `hconv` |
| 16 | `RH.ConnectLeeYang.rh_of_realRooted_polynomials` | `hroots`, `hconv` | nothing | both |
| 17 | `RH.ConnectLeeYang.rh_of_siteProd_approximants` | `hc`, `hσ`, `hC`, `hconv` | nothing | all |
| 18 | `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'` | `heven` | nothing | `heven` |
| 19 | `RH.ConnectRuelle.rh_of_leeYang_ising_approximants` | `hβ`, `hJnn`, `hJsymm`, `hσ`, `hω`, `hc`, `hconv` | nothing | all |
| 20 | `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal` | `hβ`, `hJnn`, `hJsymm`, `hσ`, `hc`, `hconv` | nothing | all |
| 21 | `RH.ConnectRuelle.rh_of_primon_stages` | `hL`, `hL2`, `hLζ`, `hβ`, `hJnn`, `hJsymm`, `hp`, `hconv` | nothing | all |
| 22 | `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit` | `h` | nothing | `h` |
| 23 | `RH.ConnectWeil.riemannHypothesis_of_matrices` | `hmat` | nothing new (the matrix form of row 1) | `hmat` |
| 24 | `RH.DeepRH.zeta_ne_zero_of_primeSum` | `hD` | nothing | `hD` |
| 25 | `RH.DeepRH.zeta_pole_corrected_door` | `hg` | nothing | `hg` |
| 26 | `RH.DimensionCollapse.rh_of_strip` | `h` | nothing | `h` |
| 27 | `RH.DoorCascade.rh_of_curveTowerLimit` | `h` | `curveTowerLimit_iff_rh` (INTAKE) | RH |
| 28 | `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_poly_lower` | `hC` | `li_nonneg_iff_rh` (INTAKE) | RH |
| 29 | `RH.DoorDeBruijn.LiXi.riemannHypothesis_of_li_subexp_lower` | `hC` | as row 28 | RH |
| 30 | `RH.DoorDeBruijn.LiXi.thesisRH_of_li_poly_lower` | `hC` | as row 28 | RH |
| 31 | `RH.DoorDeBruijn.LiXi.thesisRH_of_li_subexp_lower` | `hC` | as row 28 | RH |
| 32 | `RH.FoldOrbits.rh_of_foldStep` | `hF` | `fold_step/FoldStep.lean` (INTAKE): `foldStep_iff_abscissa`, `rh_iff_abscissa`, `foldStepAt_four_iff_quasiRH` | RH (SEALED `foldStep_iff_rh`) |
| 33 | `RH.FoldOrbits.rh_of_rungDefinite` | `h` | `rungDefinite_all_iff_rh`; restatements `rh_iff_no_antiAligned` (`Helicity.lean`), `rh_iff_corner` (`kerr_complex_time/KerrComplexTime.lean`); rung identities of `doubling/Doubling.lean` (all INTAKE) | RH |
| 34 | `RH.FoldOrbits.zeta_ne_zero_of_re_nonpos` | `h`, `htriv` | — | — |
| 35 | `RH.FoldOrbits.zeta_ne_zero_of_rh` | `hRH`, `h0`, `hne` | — | — |
| 36 | `RH.Golden.zeta_ne_zero_of_goldenRH` | `h` | `GoldenResidue.lean`, `GoldenRH.lean` (INTAKE; §6) | `GoldenRH` |
| 37 | `RH.GoldenFold.zeta_ne_zero_of_linearGoldenFold` | `F` | nothing | `F` |
| 38 | `RH.Hammer.DeBruijnWired.RH.Plans.FillM13.rh_of_lambdaT_le_zero` | `hne`, `h` | `lambdaT_le_zero_iff_rh` (INTAKE) discharges `hne` | `h` (`LambdaT ≤ 0`) |
| 39 | `RH.Hammer.JensenClosed.RH.Jensen.rh_of_jensen_hyperbolic` | `h` | nothing | `h` |
| 40 | `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magic2` | `H` | nothing | `H` |
| 41 | `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicE` | `H` | nothing | `H` |
| 42 | `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP` | `H` | nothing (`joint_limit/NOTES.md`: a reading, not Lean) | `H` |
| 43 | `RH.Hammer.WeilCohnElkies.riemannHypothesis_of_magicP_hodge` | `H` | nothing | `H` |
| 44 | `RH.HodgeRealisation.rh_of_hodgeRealisation` | `R` | nothing | `R` |
| 45 | `RH.Horn.rh_of_hornLimit` | `hL`, `hd`, `hb` | nothing | all |
| 46 | `RH.HornWick.rh_of_door` | `D` | nothing | `D` |
| 47 | `RH.HornWick.rh_of_shedIsWeil` | `h` | nothing | `h` |
| 48 | `RH.Hub.mathlibRH_imp_thesisRH` | RH | — | — |
| 49 | `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` | `_hL`, `hL2`, `hLζ`, `hF`, `hFne`, `hconv` | nothing (the photon doors pass through it) | all |
| 50 | `RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages` | `ha`, `hL`, `hL2`, `hLζ`, `hconv` | nothing | all |
| 51 | `RH.NaturalHodge.rh_of_natural` | `R` | `natural_hodge/TowerLimit.lean` (INTAKE): the Hodge hypothesis on the limit of a directed system of Brandt levels (`limit_hodgeHyp`, `limit_card_negEigen_le_one`) | the window map `U` with `weilForm = −B(Ug, Ug)` |
| 52 | `RH.NaturalHodge.rh_of_natural_even` | `E` | as row 51 | as row 51 |
| 53 | `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower` | `h` | `h` is false as frozen (§2, 1.3) | a corrected statement |
| 54 | `RH.NaturalOfMeasure.riemannHypothesis_of_density` | `hρ0`, `hρm`, `hint`, `hW` | nothing | all |
| 55 | `RH.NaturalOfMeasure.riemannHypothesis_of_measure` | `hint`, `hW` | nothing | both |
| 56 | `RH.P2M.riemannZeta_neg_odd_ne_zero` | `hn` | — | — |
| 57 | `RH.Paths.FirstFailure.rh_of_allLevels` | `h` | level 3 is `h` at `n = 3` (SEALED, loose); `allLevels_iff_rh` (INTAKE) | `h` for `n ≥ 4` |
| 58 | `RH.PencilGaps.riemannHypothesis_of_eichlerGram_sectors` | `hW`, `harch`, `hGe`, `hGo` | `harch` discharged (`sectors_no_harch`, from SEALED `RH.FreeItems.archIntegrable_conv`); the Weil–Eichler tests concern the `ramanujan` field of `RH.BrandtTower` | `hW`, `hGe`, `hGo` |
| 59 | `RH.PhotonSector.riemannHypothesis_of_photonTower` | `T`, `hzf` | `photonTower_iff_zeroFree` (INTAKE): the input is `(s − 1) ζ(s) L(s, χ₋₃) ≠ 0` on `Re s > ½` | RH and GRH for `χ₋₃` |
| 60 | `RH.RiemannRochAttack.rh_of_weilRR` | `R` | nothing | `R` |
| 61 | `RH.RiemannRochAttack.rh_of_weilRRQ` | `R` | nothing | `R` |
| 62 | `RH.RungRoute.riemannHypothesis_of_rungMaps` | `h` | `rungMap_all_iff_rh`, `rungMap_iff_zeroFree`, `rungMap_mono` (INTAKE) | RH |
| 63 | `RH.Shot.rh_of_selfAdjoint` | `hsa` | nothing | `hsa` |
| 64 | `RH.Shot.riemannZeta_ne_zero_of_real` | `h0`, `h1` | — | — |
| 65 | `RH.Shot.zeta_ne_zero_of_HSP` | `hA`, `hpos`, `hspec` | nothing | all |
| 66 | `RH.Shot.zeta_ne_zero_of_eulerProduct_converges` | `hconv` | nothing | `hconv` |
| 67 | `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` | `hconv` | nothing | `hconv` |
| 68 | `RH.Shot.zeta_ne_zero_of_hilbertPolya` | `hA`, `hspec` | nothing | both |
| 69 | `RH.Shot.zeta_ne_zero_of_selfAdjoint` | `hsa` | nothing | `hsa` |
| 70 | `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero` | `hsa`, `hreal` | nothing | both |
| 71 | `RH.Shot.zeta_ne_zero_of_tower` | `Tw`, `hspec` | nothing | both |
| 72 | `RH.Shot.zeta_ne_zero_of_transport` | `hlim`, `hsa`, `hpos`, `hspec` | nothing | all |
| 73 | `RH.Shot.zeta_ne_zero_of_weil_positivity` | `hW` | nothing | `hW` |
| 74 | `RH.Thesis.BanachWiden.riemannHypothesis_of_banach_approx` | `hpos`, `hbanach` | nothing | both |
| 75 | `RH.Thesis.BanachWiden.riemannHypothesis_of_fixedPoint_approx` | `hpos`, `hfix` | nothing | both |
| 76 | `RH.Thesis.BanachWiden.riemannHypothesis_of_ricciScaling_approx` | `hpos`, `hscale` | nothing | both |
| 77 | `RH.Thesis.BornHeight.riemannHypothesis_of_construction` | `C` | nothing | `C` |
| 78 | `RH.Thesis.Fib.zeta_ne_zero_of_golden_induction` | `hx₀`, `hbase`, `hstep` | `zq_switch/GoldenStep.lean` (INTAKE): `hcomp_iff`, `golden_quotient_mono`; by the receipts the gap per unit mass shrinks, so the comparison that would feed `hstep` cannot hold for every window (NOTES, inference from receipts) | `hstep` |
| 79 | `RH.Thesis.MoebiusDoor.rh_of_mertensSqrt` | `h` | nothing | `h` |
| 80 | `RH.Thesis.MoebiusDoor.riemannZeta_ne_zero_of_half_lt_re` | `h`, `hs`, `hs1` | nothing | `h` |
| 81 | `RH.Thesis.Polya.rh_of_realRooted_near_zero` | `h` | nothing | `h` |
| 82 | `RH.Thesis.Throat.zeta_ne_zero_of_throat_gram` | `hu`, `hint`, `hpos`, `hneg` | nothing | all |
| 83 | `RH.Thesis.riemannZeta_ne_zero_of_mem_Ioo` | `h0`, `h1` | — | — |
| 84 | `RH.WLevel.rh_of_wCascade` | `C` | nothing | `C` |
| 85 | `RH.WeilParity.riemannHypothesis_of_sectors` | `hW`, `harch`, `heven`, `hodd` | `harch` discharged (`sectors_no_harch`) | `hW`, `heven`, `hodd` |
| 86 | `RH.Window.leaf_of_thesisRH` | `h` | — | — |
| 87 | `RH.Window.zeta_ne_zero_of_definite_double` | `hV` | nothing | `hV` |
| 88 | `RH.Window.zeta_ne_zero_of_golden_fold` | `hK`, `hW` | nothing | both |
| 89 | `RH.Window.zeta_ne_zero_of_krein_double` | `hK`, `hW` | nothing | both |
| 90 | `RH.Window.zeta_ne_zero_of_photon_double` | `hu`, `hW` | nothing | both |
| 91 | `RH.Window.zeta_ne_zero_of_square_plus_nonneg` | `hR`, `hV` | nothing | both |
| 92 | `RH.Wire.riemannHypothesis_of_weil_eq_onLine` | `hW` | nothing; route 1's link 8 would have to reach it (READING) | `hW` |
| 93 | `RH.ZQSwitch.Rung.riemannHypothesis_of_rungMagic` | `H` | `zq_switch/MagicMap.lean` (INTAKE): `poincare_of_rungMagic`, `widen_core_iff_poincare`, `rungMass_two_neg`. No `RungMagic n` exists for any `n`; receipt `2026-11-07_rung_two_magic` is negative for finite cosines at `n = 2` (NOTES) | a certificate per rung |
| 94 | `riemannHypothesis_of_all_rungs` | `hD` | as row 33 | RH |
| 95 | `riemannHypothesis_of_collapseRung_two` | `h` | nothing | `h` |
| 96 | `riemannHypothesis_of_re_logDeriv_xi_nonneg` | `h` | nothing | `h` |
| 97 | `riemannZeta_ne_zero_re_zero` | none | — | — |
| 98 | `RH.PhotonRenorm.riemannHypothesis_of_renormalized` (OPEN) | `T`, `hzf` | the proof exists in the source (§2, 1.2); `renormalizedTower_of_zeroFree` (INTAKE) builds `T` from the zero-freeness of row 59 | after 1.2: RH and GRH for `χ₋₃` |
| 99 | `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` (OPEN) | `T` | the proof exists in the source (§2, 1.2) | after 1.2: a `SymmetricLevelTower`, with its field `visible_on_line` |

## 8. Intake with no door

| file | what the Lean says | why no door |
|---|---|---|
| `thesis_gaps/PinningLemma.lean` | simplicity and evenness of the minimiser for abstract ladders | not tied to the Weil spectrum (§4 link 5); it would serve link 5 once it is |
| `knots_primes/KnotsPrimes.lean` | `weilForm_eq_places` is the sealed `weilForm_eq_ground_state` with `Λ(n)/√n` renamed; abstract lemmas with paper labels | a relabelling; `shape_of_the_hole/NOTES.md` item 1 cites it as proved |
| `dedekind_gaussian/DedekindGaussian.lean` | a one-line door whose hypothesis is RH and GRH for `χ₋₄`; `weilFormK`, `PFLevelK` | the definitions are connected to `L(s, χ₋₄)` by no theorem |
| `jacobian_specZ/Divisors.lean`, `Orbits.lean` | divisor and orbit algebra on Mathlib alone | they touch no DAG object; `ThetaOrbits.lean` is the registered negative |
| `fold_rungs/` (five files), `brandt_joins/Joins.lean` | finite kernel computations at `p = 23`, `167`, bounded statements | they feed the Brandt and Hodge routes, which no route of `dag/ROUTES.md` uses yet |
| `kerr_superradiance/Superradiance.lean`, `ModeMap.lean`; the Kerr algebra of `KerrComplexTime.lean` | identities between Kerr parameters | no hypothesis of a door; the RH statements among them are sealed equivalences rewritten (row 33) |
| `flip_temperature/FlipTemperature.lean` | identities on the sealed flip and floor terms of `RH.Counting` | they serve the equivalence `rh_iff_floor_ge_flips`, not a door |
| `connes_quadratic/PhotonRow.lean` | no zero of `ζ` with `Re ρ > 0` takes the photon's Hecke value `p + 1` | excludes `Re ρ = 1` only; the band in between is RH (the folder's notes) |
| `rung_two/RungTwo.lean`; `level_three/` `Cutoff`, `Complement`, `Arch`, `MatrixForm`, `Cross`, `ZeroSquares`, `band_port/Bridge.lean` | conditional and partial routes to level 3 | superseded by unit 50 |
| tests and scripts (`kernel_block/ImportCheck.lean`, `LdlTest20.lean`, `MomentsTest.lean`, `closure/extract_band_graph.lean`, `DoorsFromSource.lean`) | — | not mathematics to seal |

## 9. Before any unit (what the pipeline has to handle)

- Duplicates: `ArchLevy.lean` and `Prop41.lean` (six declarations, one namespace); `WidenShell.lean` and `NullWindow.lean`
  (`cross`, `weilB`, `PosAt`, `weilForm_add` and seven lemmas, two namespaces); in the Weil tests `WeilConjecturesStatement`
  four times, `roof_le_full` twice, four lemmas of `WeilStepEnd.lean` again in `HasseElliptic.lean`.
- Most files `import Mathlib` whole; several import `Vendor.*` modules directly and use `_vendored` names; `HasseElliptic.lean`
  and `HeckeMatch.lean` open internals of `Vendor/FLT` solution files.
- Root-namespace theorems (`sectors_no_harch`, the `test_*` theorems); repeated global instances `Fact (Nat.Prime 5)`,
  `Fact (Nat.Prime 23)`, `Fact (Nat.Prime 167)`; `set_option maxHeartbeats` lines; `private theorem`s.
- Docstrings carry dates, receipts and history; every one is rewritten under the docstring rule (what the Lean says, then
  the route and hypothesis it serves: §7 is the source for that line).
- 26 files print no axioms; the unit's axiom step supplies them.
- `dag/backlog.tsv` covers both days (96 rows: 31 sealed, 19 tests, 46 unfiled); only its header line still says
  "plans_2026-10-30..11-06; generated 2026-11-06".

## 10. Decisions (Tom), pending

1. **1.1, level 3 onto the live path**: a new open statement for `n ≥ 3` and the frozen `widen_core` closed by composition.
   Recommended.
2. **1.4, `rungMap_all` rests on the hole**: recommended; it leaves the hole and `goldenRH` as the only RH-strength open
   statements.
3. **Route 1's hypothesis**: a door hypothesis with no new `sorry` (recommended until link 8 has a source), or the new
   live hole.
4. **The shell (2.2)**: a door to state (recommended: one theorem, tested in intake first), the live path with two open
   nodes, or loose.
5. **The refutation (1.3)**: a `Refutations` library in the frozen `lakefile.lean` and the route scripts taught to read it
   (what `docs/ARCHITECTURE.md` specifies), or an ordinary sealed statement of the negation.
6. **1.1's composition**: may it carry `by norm_num` and `Nat.eq_or_lt_of_le`, or do the two bridging lemmas go through a
   sourced unit first.

## 11. Order (each a unit: stage, fast check, freeze on Tom's word, full build, axioms, record, checks, commit and tag)

1. Level 3 onto the live path (1.1); every input is already sealed.
2. The two photon doors from their source (1.2).
3. The refutation of `windowRealisation_tower` (1.3).
4. `WeilHodge.lean` (2.4).
5. Route 1 and the shell, one unit on shared definitions (2.1, 2.2).
6. `Connections.lean` with `sectors_no_harch` (2.3); then `rungMap_all` (1.4).
7. `connes_quadratic/` with link 2 as one statement (§5), then the remaining equivalences of 2.4.
8. The rest by decision: `GoldenResidue.lean`, `MagicMap.lean`, the Kerr and fold-rung files, `TowerLimit.lean`.

## 12. Progress and corrections (2026-11-09, later; Tom: "Freeze it")

Done, read off the build and `dag/ROUTES.md` at `249d4049`:
- Unit 51 (`ba859fcb`): `paths/WeilHodge.lean`, two nodes and the bundle `Def_RH_Paths_WeilHodge` (the `WeilHodge.lean` part of 2.4).
- Unit 52 (`07e20d91`) and the closing line of `widen_core` (`249d4049`): move 1.1. Source
  `intake/raw/plans_2026-11-09/level_three_wire/LevelThreeWire.lean`; decision 6 taken the conservative way (the cast and the
  split are the nodes `widen_core_two`, `widen_core_of_ge_three`; the closing composition is a plain application).
- `dag/ROUTES.md` now: 4076 frozen statements, 99 doors, 47 equivalences, 8 open; the root reaches the one open statement
  `RH.Stitch.TransferStep.widen_core_ge_three` (the step for `n ≥ 3`); `RH.LevelThree` is used by a route. `FinalCheck` prints
  the same axiom line.

Corrections to this page, from the three read-only preparation runs (Opus agents; output in the gitignored `work_prep_route1/`,
`work_prep_connections/`, `work_prep_connes/`). Each was re-run in Lean here unless marked.
1. `sectors_no_harch` (§3 item 2.3, §7 rows 58 and 85): its proof applies row 85's door only; row 58's statement is imported
   and not used (the discharge of `harch` there typechecks when written separately). And `fun _ h _ =>
   RH.ConnectLeeYang.riemannHypothesis_of_evenSector' h` proves its exact type, so it follows from row 18's door: it supplies
   no door with anything new.
2. `photonTower_iff_zeroFree` and `zeroFree_of_photonTower` (§1, §7 row 59) carry the hypothesis `regularizedL 2 ≠ 0`, which
   this page left out (the prep reports it follows from frozen statements; not re-run here).
3. `windowPositivity_iff_rh` is the frozen `RH.RiemannRochAttack.h1_nonneg_iff_rh` (`rfl`): no new node.
4. §7 rows 33 and 94 are one proposition: `@RH.FoldOrbits.rh_of_rungDefinite = @riemannHypothesis_of_all_rungs := rfl`.
5. Route 1's definitions overlap the DAG: `cross` is `RH.ConnectWeil.crossAutocorr`, `PosAt x x` is `PFLevel x`,
   `PosAt n (n + 1)` is `RH.ConnectWeil.WidenCore n` (all `rfl`). `weilB` is not `RH.ConnectWeil.weilBilin` (the prep's
   `rfl` check fails; not re-run here).
6. `connes_quadratic/` (§4 link 2, §9): exactly the six named declarations repeat. With `ArchLevy.lean` first and
   `Prop41.lean` cut to its lines 1–41, 44–669, 686–709, 726–1229 plus one import, ArchLevy, Prop41 and Gaps compile in one
   environment with no message.

The pipeline, as read end to end (`file_unit.py`, `stubs_plan.py`, `vendor.py`): `stage` writes the spec's config and the work
folder only; `freeze` writes definitions, statements, the vendored module, the solutions with their closing lines, the
roots and the lock; the default drop list has no `HELPER`; a node carrying the name of an existing open statement would be
closed by `vendor.py`, but `record` would append a second registry entry for it (move 1.2 needs that changed first).

## 13. What is connected, measured (2026-11-09, at `015e477c`; Tom: "a lot of stuff gets dropped but the its not wired to the proof path")

Units 53 and 54 (`1be24201`, `015e477c`): the null-window route in two stages, one node (`widen_core_of_no_null_vector`, with
`weilB`, `PosAt`, `IsNullVector`) and then its door (`riemannHypothesis_of_no_null_vector`), stated from the frozen statements
it applies. `dag/ROUTES.md`: 100 doors; the door uses 59 frozen statements and the node is used by it; the root still
reaches `widen_core_ge_three` only.

Why statements land loose: a vendored solution points at its `_vendored` copy, whose proof names other `_vendored` copies, so
frozen statements of one unit never name each other. `scripts/routes.lean` follows constants, so it counts a frozen
statement as used only where a proof names it directly. A one-off count (the same reachability as `scripts/routes.lean`,
from all 147 doors and equivalences at once, run through `lake env lean --stdin`, nothing written), over the 3931 frozen
statements that are not doors or equivalences (3335 of them have a `_vendored` copy):

| | named directly | only through the `_vendored` copy | neither |
|---|---:|---:|---:|
| used by some door or equivalence | 193 | 352 | 3386 |
| on the path to the root | 50 | 12 | — |

So `dag/ROUTES.md` §4 undercounts use by 352, and 3386 statements are reached by no door either way; the largest groups are
`RH.Hammer` 329, `RH.Thesis` 308, `RH.FillM8` 249, `RH.Connect` 212, `Thermo47` 134, `RH.SheetSwap` 98, `RH.Paths` 85,
`RH.TriangleFamily` 85, `RH.ZQSwitch` 81, `RH.CMStrip` 79, `RH.Bet` 73, `RH.BerryKeating` 72, `RH.Bridge` 70, `RH.RHCurves` 69.

The rule from here (Tom: "we go in stages and have multiple routes from the docuemnts"): a unit's nodes are the statements a
composition on a route applies, everything else stays a helper in the vendored module, and each unit comes with the stage
that connects it (a small source importing the frozen statements it applies), reported with the route map's lines for it.

## 14. State and next steps, written so a fresh context can continue (2026-11-09; Tom: "now you are going to compasct and loose")

Read this section first. It is the working state; §1–§13 are the record behind it.

### Done today, on main, not pushed (each with its build and checks in the commit message)
| commit | what |
|---|---|
| `ba859fcb` | unit 51, `paths/WeilHodge.lean` (an equivalence; not on any route's path) |
| `07e20d91`, `249d4049` | unit 52 and the closing line of `widen_core`: level 3 on the path to the root; the root now reaches `RH.Stitch.TransferStep.widen_core_ge_three` only |
| `1be24201`, `015e477c` | units 53 and 54: the null-window route, node (`widen_core_of_no_null_vector`, bundle `Def_RH_Connections_NullWindow`: `weilB`, `PosAt`, `IsNullVector`) then door (`riemannHypothesis_of_no_null_vector`) |
| `d44a27e4` | unit 55 (seven equivalences with RH from `Connections.lean`) and the closing line of `rungMap_all` (`rungMap_all_iff_rh` applied to the root) |
| `a054f688`, `50b52f6e` | intake: `NullWindow.lean` and `WidenShell.lean` restated over the frozen definitions |
After `d44a27e4`, `dag/ROUTES.md`: 4085 frozen statements, 100 doors, 54 equivalences, 7 open, 3724 loose by its count.

### In the tree right now, uncommitted: unit 56, the shell route's node
Frozen by `file_unit.py … unit56.spec.json freeze` and fast-checked (builds; scan clean; lock ok, 4086 statements):
`Definitions/Def_RH_Connections_WidenShell.lean` (`ShellWindow`, `CrossBound`), `Theorems/Thm_RH_Connections_WidenShell_widen_core_of_crossBound.lean`,
its solution, `Vendor/Nov08/WidenShell.lean`, the roots, `statements.lock`, and the staging files `dag/triage/u56_widen_shell.tsv`,
`dag/triage/docstrings_u56.tsv`, `scripts/pipeline/units/unit56.json`, `unit56.spec.json`. Not yet done for it: the full build,
axioms, `record`, the checks, the commit and the tag `sealed/RH_Connections_WidenShell_widen_core_of_crossBound`.

### Next, in order
1. The shell door, unit 57. Write `intake/raw/plans_2026-11-09/shell_door/ShellDoor.lean` (the text below compiled appended to
   `WidenShell.lean`: the trio), add its `dag/backlog.tsv` row (`UNFILED\t1\t0\t<path>`), commit both as intake, then a spec like
   `unit54.spec.json` (module `Plans.Nov09.ShellDoor`, `import_bundles`: `Def_RH_Connections_NullWindow`, `Def_RH_Connections_WidenShell`,
   chapter `c59_unit57_shell_door`), `stage`, `freeze`.
   ```lean
   import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
   import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
   import Theorems.Thm_RH_Connections_WidenShell_widen_core_of_crossBound

   namespace RH.Connections.WidenShell
   open RH.Thesis

   theorem riemannHypothesis_of_crossBound
       (hlow : ∀ n : ℕ, 3 ≤ n → n < 10 ^ 10 → RH.Thesis.Transfer.PFLevel (n : ℝ) →
         ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g)
       (hC : ∀ n : ℕ, 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) → CrossBound n) :
       _root_.RiemannHypothesis :=
     RH.Stitch.riemannHypothesis_of_widen_core fun n hn h =>
       RH.Stitch.TransferStep.widen_core_of_ge_three
         (fun m hm hPF g hg hM => (Nat.lt_or_ge m (10 ^ 10)).elim
           (fun hlt => hlow m hm hlt hPF g hg hM)
           (fun hge => widen_core_of_crossBound m hge hPF (hC m hge hPF) g hg hM)) n hn h

   end RH.Connections.WidenShell
   ```
2. For units 56 and 57 together: `lake build`; `#print axioms` on both statements; `record` for each; the checks; read the route
   map (expect 101 doors, the node used by the door); one commit for the pair; two `sealed/` tags.
3. The five mapping runs (read-only Opus agents, launched after `d44a27e4`) write to the gitignored `work_wire_thesis/`,
   `work_wire_hammer/`, `work_wire_tower/`, `work_wire_connect/`, `work_wire_rest/`: each a `wiring.tsv` (group, door, hypothesis
   served, bridge, status) and a `bridges.lean` of compiled bridge statements, from `work_wire/loose.tsv` (3,276 statements no door
   reaches). Re-run each `bridges.lean` with `lake env lean` before using any of it; a COMPILED bridge becomes a unit like 54.
   The three earlier preparation runs are in `work_prep_route1/`, `work_prep_connections/`, `work_prep_connes/`.
4. Waiting on Tom: the two photon doors (the vendored path on the missing declarations, with `record` changed so it does not
   append a second registry entry; or unit 8's `gen.py`); the refutation of `windowRealisation_tower` (a `Refutations` library
   in the frozen lakefile, or an ordinary sealed negation); `scripts/routes.lean` following `_vendored` copies (448 statements are
   used only through them); `connes_quadratic/` (layout in §12 item 6; it has nothing applying it yet).

### How a unit is run (as done for 51–56)
1. Triage `dag/triage/u<N>_<name>.tsv` (`file theorem verdict match route role evidence`; `NEW` only for statements a composition on a
   route applies, `HELPER`/`IN_DAG` for the rest), review `dag/triage/docstrings_u<N>.tsv` (`unit node verdict problem corrected words`),
   spec `scripts/pipeline/units/unit<N>.spec.json` (with `"drop": ["IN_DAG","IN_MATHLIB","COPY","HELPER"]`, `spans` to cut `#print` lines
   and any declaration a later stage restates, `import_bundles` for definitions frozen earlier). The source must be committed first.
2. `/usr/bin/python3 scripts/pipeline/file_unit.py <spec> stage`; read the node and bundle list in `unit<N>.json`.
3. On Tom's word: `… freeze`; read the generated files; fast check (`lake build` of the new bundle and statements, the scan, the lock).
4. `lake build` in the background (never with a timeout that could stop it); `#print axioms` through `lake env lean --stdin`; `… record`.
5. The checks: `forbidden-scan`, `lock-check`, `receipts-index.py`, `mk_roots.sh`, `lake build`, `lake build FinalCheck` (it fails by
   design; report its axiom line), `blueprint.sh`, `routes.lean` + `routes.py`, `graph.lean` + `viewer.py`. Commit and tag `sealed/<id>`.
6. The connecting stage: a small source importing the frozen statements it applies (a door, or the closing line of an open frozen
   statement: write `Solutions/S_<id>.lean` as a composition, then two `Edit`s on the frozen file, the import line and `by sorry`,
   then `lock-update.sh`, `mk_roots.sh`, a ledger row in `dag/transfer.yaml`). A frozen statement that rests on an open one gets no tag.
Tom's rule: one approval covers a unit and its connecting stage; do not ask twice.

### State after `72138980` (2026-11-09, later; supersedes "In the tree right now" and step 1–2 of "Next" above)
- Units 56 and 57 are committed (`72138980`) and tagged: the shell route, node `widen_core_of_crossBound` then door
  `riemannHypothesis_of_crossBound` (hypotheses: the step at `3 ≤ n < 10^10`, `CrossBound n` at `n ≥ 10^10`). `dag/ROUTES.md`: 4087
  frozen statements, 101 doors, 54 equivalences, 7 open, 3723 loose by its count; the root reaches `widen_core_ge_three` only.
  The tree is clean.
- All five mapping runs have reported (the fifth after `74967461`; 3,276 statements covered, 98 bridges); their `bridges.lean` files were re-run here on the tree at `72138980`: no error,
  no `sorryAx`, every bridge on the trio.

  | folder | statements covered | bridges compiled | judged reference only | its first picks |
  |---|---:|---:|---:|---|
  | `work_wire_thesis/` | 544 | 14 | 533 | `riemannHypothesis_of_S3_step` (the root's open statement as the `S3` inequality one level up), `riemannHypothesis_of_strong_widen`, `riemannHypothesis_of_dilation_galerkin` |
  | `work_wire_hammer/` | 404 | 17 | 350 | `widen_core_ge_three_of_dilation` with `dilationStep_all_iff_rh`; `rh_of_magicP_nat`, `rh_of_magic_nat`; `rh_of_lambdaT_le_zero'`, `rh_of_jensen_ge_three` |
  | `work_wire_tower/` | 534 | 13 | 413 | the matrix-Hodge doors `rh_of_weilGram_hodge`, `_hodge_e8`, `_index`; `rh_of_exists_eichlerGram`; `rh_of_natural_integer_levels`, `rh_of_reflection_nonpos` |
  | `work_wire_connect/` | 642 | 19 | 517 | `riemannHypothesis_of_renormalized_bridge` and `riemannHypothesis_of_symmetricLevels_bridge` (they prove the two open photon doors from frozen statements and one Mathlib-only helper: 7 open to 5); `matrices_iff_rh`; `rh_of_symmetric_levels_noNegPlane` |
  | `work_wire_rest/` | 1152 | 35 | 950 (162 more with a possible connection not written) | `rh_iff_xiZeros_re_le_half` with `rh_of_rungMap_two` (the rung route reduced to the rung `D = 2`); `rh_of_transfer_step` (the live door from `hstep` alone); `rh_of_trigFT_limit` (a door for the Connes–van Suijlekom chain) |

  The "reference only" verdicts are the runs' reading of the frozen statements against the door hypotheses; not checked here.
- Next: read the bridges before any is frozen (statement, docstring, what it applies); close the two photon doors with their
  bridges (a composition solution for each frozen open door, as for `widen_core` and `rungMap_all`); then the first picks above,
  one family per unit, each bridge a door or an equivalence whose proof applies frozen statements.

## 15. The 98 bridges, read (2026-11-10; Tom: "Read bridges first")

All five `bridges.lean` files were read end to end, each bridge against the doors of `dag/ROUTES.md` §2, the equivalences of §3
and the definitions its hypotheses use. Nothing is staged or frozen. Compiling was never the question (§14: all 98 compile on the
trio); the question was what each one adds. Classes:

- **A, closes an open statement**: the proof of a frozen open statement from frozen statements.
- **B, sharpens**: an existing door with a hypothesis removed or weakened, or the root's open statement in another form.
- **C, new form**: a door or equivalence whose hypothesis is none of the existing ones (several are two sealed equivalences composed).
- **D, re-route**: the hypothesis is the same as, or stronger than, that of something already sealed. Sealing it adds no route; it
  only makes the route map count the statements it passes through.
- **E, do not seal**: the hypothesis cannot hold, or is RH restated, or the evidence is against it.

| file | A | B | C | D | E | conditional on `OAIZeroFree` |
|---|---:|---:|---:|---:|---:|---:|
| `work_wire_connect/` (19) | 2 and their Mathlib-only helper | 1 | 1 | 10 | 4 | |
| `work_wire_thesis/` (14) | | 3 | 9 | | 2 | |
| `work_wire_hammer/` (17) | | 5 | 6 | 5 | 1 | |
| `work_wire_tower/` (13) | | 1 | 2 | 9 | 1 | |
| `work_wire_rest/` (35) | | 4 | 12 | 17 | | 2 |
| all (98) | 3 | 14 | 30 | 41 | 8 | 2 |

### Checked in Lean here (stdin, nothing written; every check on the trio)
1. **A frozen statement is vacuous as frozen.** `RH.Flips.widenCore_of_dilation_galerkin` takes
   `hnd : ∀ N : ℕ, NondegAlong (fun i : Fin N => ψ i) (n + 1)`; `NondegAlong` asks `pathPole ψ t ≠ 0` on `[2, n + 1]`, and at `N = 0`
   the pole vector is the empty function, which is `0`. So `hnd` is false for every `n ≥ 1` and every `ψ`. It is the only frozen
   statement with this "for every `N`" form (the other eight that mention `NondegAlong` or `EnergyAlong` take one family). It is
   used by no route. Not recorded in `LIVE_PROOF.md` §8 yet: Tom's call.
2. Thesis `riemannHypothesis_of_dilation_galerkin` inherits (1): its hypothesis cannot hold.
3. Hammer `rh_of_energyAlong`: its hypothesis asks `EnergyAlong` of every finite family, the empty one included: false.
4. Tower `rh_of_weilGram_index`: its hypothesis asks `poleVec φ ⬝ᵥ x₀ < 0` for every family; at `N = 0` this is `0 < 0`: false.
5. Tower `rh_of_weilPositive` is its hypothesis applied (`WeilCriterion` is by definition `WeilPositive → RiemannHypothesis`).
6. **The even sector alone.** The sealed `RH.ConnectLeeYang.riemannHypothesis_of_evenSector'` gives RH from `EvenSectorPositive`
   with no other hypothesis, so RH follows from a polarised Eichler Gram realisation of the even sector only:
   `riemannHypothesis_of_evenSector' (RH.PencilGaps.evenSectorPositive_of_eichlerGram_pol B ve hGe)`. The tower run's six sector
   bridges (and the sealed door `riemannHypothesis_of_eichlerGram_sectors`) carry the Weil criterion and the odd sector as well.
7. Rest `rh_of_xiZeros_re_le_half` is the sealed `riemannHypothesis_of_collapseRung_two` (`CollapseRung 2` is `Re u ≤ 1 − 1/2`).
8. Hammer `rh_of_lambdaT_le_zero'` is `RH.Connections.lambdaT_le_zero_iff_rh.mp`.
9. Rest `rh_of_strip` is the sealed `RH.DimensionCollapse.rh_of_strip` with its arguments reordered.
10. Rest `rh_of_shedLevels`: the sealed `RH.HornWick.rh_of_shedIsWeil` needs `ShedIsWeil L` only.
11. Hammer `rh_of_magicP_le_two` follows from the sealed `riemannHypothesis_of_magicP_hodge` without the bound `c ≤ 2`.
12. Hammer `rh_of_zero_free_via_lambda`: its hypothesis gives the zero-free half-plane of `riemann_hypothesis_of_zeta_ne_zero` directly.
13. Rest `covariance_bounds_iff_rh` is the sealed `mathlib_RH_iff_all_full_covariance_bounds` with its sides exchanged.

### Every bridge, by class
**A (3).** Connect: `riemannHypothesis_of_renormalized_bridge`, `riemannHypothesis_of_symmetricLevels_bridge` (their types are the two
frozen open photon doors exactly; 7 open to 5), helper `tendstoLocallyUniformlyOn_div_of_mul` (Mathlib only; goes inside the solution).

**B (14).**
- Connect: `rh_of_symmetric_levels_noNegPlane` (the field `visible_on_line` from a per-level certificate).
- Thesis: `riemannHypothesis_of_strong_widen` (the live door with every lower level given: a weaker hypothesis, through
  `first_failure`); `widen_core_ge_three_of_S3` and `riemannHypothesis_of_S3_step` (the root's open statement as `S3` one level up,
  through `widen_core_of_ge_three`).
- Hammer: `widen_core_ge_three_of_dilation` (the open statement as the dilation residual; a step, not yet a door);
  `jensen_one_hyperbolic` and `rh_of_jensen_ge_three` (the Jensen door with `d = 1, 2` discharged); `rh_of_jensen_moments_ge_four`
  (`d = 3` reduced to one inequality on `b 0 … b 3`); `rh_of_magicP_nat` (the certificate door at integer levels only).
- Tower: `rh_of_natural_integer_levels` (the natural door with the Hodge hypothesis at integer levels only, by `hodge_descends`).
- Rest: `rh_of_transfer_step` (RH from the transfer step alone, `hbase` discharged); `rh_of_re_logDeriv_xi_nonneg_band` (the
  log-derivative door on `1/2 < Re s < 1` only); `rh_of_locally_zeroFree_limit` (the Hurwitz door with zero-freeness only
  eventually on compacts); `goldenRH_of_rh_and_chi5_band` (the open `goldenRH` from RH and `L(s, χ₅) ≠ 0` on the band: names what
  is left, does not close it).

**C (30).**
- Connect: `matrices_iff_rh`.
- Thesis: `s3_all_iff_rh`, `s3_levels_iff_rh`, `s3_step_iff_rh`, `strong_widen_iff_rh`, `riemannHypothesis_of_shed`, `shed_iff_rh`,
  `rh_iff_offline_lt_two`, `riemannHypothesis_of_pairGram_posSemidef`, `riemannHypothesis_of_IR_nonneg` (a sufficient condition;
  nothing says it holds).
- Hammer: `rh_of_magic_nat`, `rh_of_magicD_nat`, `rh_of_fullLevel_domination`, `dilationStep_all_iff_rh`, `widenCore_all_iff_rh`,
  `energy_all_iff_rh`.
- Tower: `rh_of_reflection_nonpos`, `rh_of_natural_split`.
- Rest: `rh_iff_xiZeros_re_le_half`, `rh_of_rungMap_two`, `rh_of_isometry_rung_two`, `rh_of_contraction_rung_two`,
  `orbitFoldStep_iff_rh`, `completedRung_all_iff_rh`, `rh_of_hypConverges`, `rh_of_hornLimit_zetaForm`, `rh_of_d2_mellin_lines`,
  `rh_iff_periodizedReg_lines`, `rh_of_trigFT_limit` (its `h2`, a value of `xiLine`, is left as a hypothesis),
  `criticalZeros_on_line_iff_rh`.

**D (41).**
- Connect: `rh_of_leeYang_stages_via_widen_core`, `_via_photonFree`, `_via_stability`, `_via_L_ne_zero`, `_via_hurwitz` (the
  hypotheses of the sealed stage door); `rh_of_siteProd_approximants_via_iff`, `rh_of_ising167_centered_approximants`,
  `rh_of_evenSector_photonFree`; `rh_of_companion_conditions`, `companionUnitary_iff_rh_of` (photon-free positivity is among the
  hypotheses).
- Hammer: `rh_of_magicP_le_two`, `exists_realRooted`, `rh_of_lambdaT_le_zero'`, `rh_of_zero_free_via_lambda`, `rr_bot_all_iff_rh`
  (`False ∨ False`: window positivity restated).
- Tower: `rh_of_weilPositive`, `rh_of_eichlerGram_sectors_free`, `rh_of_eichlerGram_pol`, `rh_of_exists_eichlerGram`,
  `rh_of_oddLinear`, `rh_of_oddDiag` (check 6); `rh_of_natural_via_even` (the natural door's own hypothesis);
  `rh_of_weilGram_hodge`, `rh_of_weilGram_hodge_e8` (the matrix door's hypothesis and, on top, a photon vector for every family).
- Rest: `rh_of_xiZeros_re_le_half`, `rh_of_rungMap_two'`, `noSplit_all_iff_rh` (the sealed `noSplit_iff_rh` holds at each `D`),
  `ladderStatement_of_parts`, `cuspStatement_of_parts` (the frozen `ladderStatement_holds`, `cuspStatement_holds`),
  `rh_of_shedLevels`, `rh_of_strip`, `strip_of_rh`, `rh_of_d2Lines` (`D2Lines` is the hypothesis of `rh_of_d2_mellin_lines` by
  definition), `rh_iff_e8Lines_via_d4`, `zeta_ne_zero_of_rh`, `rh_of_goldenRH`, `rh_of_windowPositivity_goldenFold`,
  `windowPositivity_iff_rh_goldenFold` (the sealed `h1_nonneg_iff_rh`), `covariance_bounds_iff_rh`, `rh_of_jensen_via_e8`,
  `rh_of_jensen_via_d4` (the Jensen door's own hypothesis).

**E (8).** Checked: thesis `riemannHypothesis_of_dilation_galerkin`, hammer `rh_of_energyAlong`, tower `rh_of_weilGram_index`.
By reading, not checked: connect `rh_of_half_uniform_margin` (the hypothesis says every real part lies a positive margin below the
supremum, which no set satisfies, so it is "the supremum is at most 1/2" restated); connect `rh_of_strip_levels_zeroFree` (the run
itself notes `hLζ` is not expected); connect `rh_of_leeYang_ising_diagonal_Jmass`, `_Jsealed` (convergence of one fixed 15-spin
system to `xiLine`; nothing supports it). By the receipts (§7 row 78): thesis `zeta_ne_zero_of_golden_comb`.

**Conditional (2).** Rest `rh_of_OAI_re_logDeriv_xi_nonneg_band`, `rh_of_OAI_low_rungs`: both take `OAIZeroFree` (no zero with
`Re s > 41999/48000`), which no frozen statement proves.

### What follows from the reading
- Of the runs' own first picks (§14 table), `riemannHypothesis_of_dilation_galerkin` and `rh_of_weilGram_index` cannot hold, and
  `rh_of_lambdaT_le_zero'`, `rh_of_exists_eichlerGram`, `rh_of_weilGram_hodge`, `_hodge_e8` are re-routes.
- The 41 re-routes exist mostly because the route map does not follow `_vendored` copies (§13). Sealing them would raise the
  connected count without adding a route. The open decision on `scripts/routes.lean` is the direct answer to that.
- Order proposed, each a unit with its connecting stage: (1) the two photon doors closed by their bridges; (2) the root's open
  statement in its other forms, one unit: `riemannHypothesis_of_strong_widen`, `riemannHypothesis_of_S3_step`, a door from
  `widen_core_ge_three_of_dilation` (to be written: the step into `widen_core_of_ge_three` and the live door), `rh_of_transfer_step`,
  with their equivalences; (3) the sharpened doors: Jensen, `rh_of_magicP_nat`, `rh_of_natural_integer_levels`,
  `rh_of_locally_zeroFree_limit`, `rh_of_re_logDeriv_xi_nonneg_band`, `rh_of_symmetric_levels_noNegPlane`, and the even-sector
  Eichler door of check 6 (to be written) in place of the six sector bridges; (4) class C by family, as wanted.

### Done: the two photon doors (2026-11-10; Tom: "Close photon doors"; move 1.2)
The bridge proofs carry a Mathlib-only lemma and a structure built in place, so they are not frozen statements applied to each
other; as for `widen_core` (§2a), they went through a small sourced unit first and each door's closing line is a plain application.
- Unit 58, from `intake/raw/plans_2026-11-10/photon_doors/PhotonDoors.lean@9e7f1790` by the vendored path: two nodes,
  `RH.PhotonRenorm.exists_photonTower_of_renormalized` and `RH.SymmetricLevels.exists_photonTower_of_symmetricLevels` (each
  `∃ P : PhotonTower, P.LocallyZeroFree`); the lemmas `tendstoLocallyUniformlyOn_div_of_mul` and `isOpen_U` stay helpers in
  `Vendor/Nov10/PhotonDoors.lean`. No `import_bundles`: the unit 8 bundles have the older header, and the statements import
  their `Definitions` modules by the type pass.
- The connecting stage: `RH.PhotonRenorm.riemannHypothesis_of_renormalized` and
  `RH.SymmetricLevels.riemannHypothesis_of_symmetricLevels` closed, each `(node …).elim riemannHypothesis_of_photonTower`.
- `lake build`: completed successfully (16626 jobs); all four statements on the trio; `FinalCheck` unchanged. `dag/ROUTES.md`:
  4089 frozen statements, 101 doors, 54 equivalences, 5 open (`widen_core_ge_three`, `goldenRH`, `windowRealisation_tower`,
  `sonin_trace_identity`, `eps_form_bound`), 3720 loose by its count; each node is used by its door, and `E_ne_zero`,
  `E_differentiable`, `SymmetricLevelTower.locallyZeroFree` are now used by a route.
- Not touched: `LIVE_PROOF.md` (its dated count paragraph "after unit 16" still names the two doors among the open ones).
