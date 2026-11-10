> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 4, the tail route: RiemannHypothesis from `TailSubordinate`. Dependency graph and Gate A plan

**Gate A plan. Nothing here is frozen.** Date 2026-10-27. Planner: Claude Opus. Branch `replan/unit4-tail` from main 044198e.
Tom: "build it" (the bridge route: photon renormalisation, Lee–Yang over finite sets of primes, the photon levels reach the
strip (`LevelTower`), the window tail the one non-multiplicative piece; one input, `TailSubordinate`). This is his yes for the
route, superseding for this route the 2026-10-25 ruling that unit 4 was not started (`2026-10-25_unit4_zeta_spine.md` §0).

## 0. Result in five lines

1. The terminal theorem `OAI.Bridge.LeeYangPrimes.riemannHypothesis_of_tailSubordinate` reaches **714 declarations** of
   OpenAI's tree (499 theorems, 215 defs/structures/constructors), **6,160 source lines in 78 modules** (19 `OAI.Bridge`,
   59 `OAI.NumberTheory.DirichletL`), and nothing outside Mathlib and core (checked: no other package is reached).
2. **rh-lean already has almost none of it**: the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` (twin of
   `CMTower.riemannHypothesis_of_zeta_ne_zero`), the frozen defs `RH.Theta.theta` and `RH.CMStrip.scale` (same bodies as
   OAI's `CMStrip.theta`, `CMStrip.scale`), and three sealed unit-2 nodes with the same names and statements
   (`RH.CMStrip.{exp_theta_eq, integrableOn_rpow_mul_exp, scale_pos}`). OpenAI's trunk (the chain at ½, `HeckeReciprocal`,
   `HeckeSignal`, `HeckeDirichlet.LFunction_eq_dirichlet_product`, the `SevenEighths` Hecke family, theta products) is absent.
3. **Lee–Yang is not load-bearing.** `riemannHypothesis_of_tailSubordinate` is one line, `riemannHypothesis_of_level_boxes`;
   `prod_sites` and `euler_sites_nonzero` are not in its dependency graph. They are a separate 14-declaration piece.
4. **The root-facing statements cannot be frozen first.** Their types mention `photonTargetEta0`, a structure instance whose
   proof fields cite the theorems `bEta0_bound` and `theta_bEta0_fe`. The pipeline's rule J2 (`gen.py`, decided in unit 3)
   refuses a Def bundle whose body cites a theorem until that theorem's stub is sealed. Computed over the whole graph,
   the terminal theorem and `TailSubordinate` become generable only at **J2 round 5** (after five Gate A → Gate B alternations
   below them; §4). `theta_bEta0_fe` alone pulls in OpenAI's `HeckeTheta.pair` and the theta-product machinery (124
   declarations, 42 nodes, 55 defs).
5. **The generator has no OpenAI source kind.** `scripts/pipeline/gen.py` reads `<src>/BrandtBridge/<M>.lean` and rewrites
   `BrandtBridge.Bridge.` → `RH.` (or the per-declaration P2M layout). OpenAI's tree is `OAI/Bridge/<M>.lean` and
   `OAI/NumberTheory/DirichletL/...`, wrapper `namespace OAI`, sub-namespaces `Bridge.*`, `SevenEighths.*`, `ShortDraft*`, …,
   and contains Prop-valued instances and `_private` theorems cited from def bodies (§4). Stage 2 has not been run on it.

## 1. Sources and their state

| file (intake copy) | lines | live copy `new-physics/openai-math/lean/OAI/Bridge/` (HEAD d95f025cd) |
|---|---|---|
| `intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean` | 176 | byte-identical |
| `…/LevelTower.lean` | 164 | byte-identical |
| `…/PhotonWallBox.lean` | 402 | byte-identical |
| `…/PhotonLevelSignal.lean` | 671 | byte-identical |
| `…/PhotonLevel.lean` | 518 | byte-identical |
| `…/StrongFrontExp.lean` | 131 | byte-identical |
| `…/PhotonRenorm.lean` | 237 | byte-identical |
| `…/RHTie.lean` | 76 | byte-identical |
| `…/WilsonPencil.lean` | 96 | byte-identical |

No difference between the intake copies and the live files, so the intake copy is the source with nothing to record.
OpenAI's tree builds on Lean v4.34.1, Mathlib `d13f23b7`; the orchestrator's `#print axioms` there (2026-10-27) gives
`[propext, Classical.choice, Quot.sound]` for `riemannHypothesis_of_tailSubordinate`, `prod_sites`, `euler_sites_nonzero`,
`WilsonPencil.*`, `VisibleZeros.*`, `KappaRH.riemannHypothesis_of_kappaOne`. Not on the route: `WilsonPencil` (imports
`LeeYangPrimes`, nothing on the route imports it), `StrongFrontExp`/`StrongFront` (imported by `PhotonLevel` for the module
chain only; no reached declaration lives there), `GraphRH` (imported by `LeeYangPrimes` for `level_sites_nonzero`, off route).

Stage 1: `scripts/extract_decl_graph.lean` with the two EDIT lines set to `import OAI.Bridge.LeeYangPrimes` and prefix
`OAI`, run by `lake env lean` from OpenAI's built tree, output to the session scratchpad (`unit4tail/decl_graph.jsonl`,
41,443 declarations; nothing written in OpenAI's tree). Reachability: type and value dependencies, compiler auxiliaries
traversed, spanless rows dropped (the script's own rules).

## 2. The route, read from the Lean

```
RiemannHypothesis
└─ LeeYangPrimes.riemannHypothesis_of_tailSubordinate (hα hS hN hq) (htail : TailSubordinate levels)      [1 line]
   └─ LevelTower.riemannHypothesis_of_level_boxes                       (htail is its hypothesis verbatim)
      ├─ LevelTower.levelTower : PhotonSignalTower  (R_k := E · R_{k+K}; needs eventually_line_lower, R_tendsto, norm_E_ge_three)
      │   └─ PhotonLevelSignal: ‖R_k − L(η₀)‖ → 0 on Re s = 3 (norm_R_sub_L_le, err_tendsto, line_continuous, line_tendsto)
      │       └─ PhotonLevel (structure, R, M, F, the Mellin/theta identities) · PhotonTargetEta0 (b = r(n)/6, L_b = L(η₀))
      │           └─ OpenAI trunk: HeckeTheta.pair (theta FE), HeckeDirichlet, Continuation, LocalEulerIdentities, …
      └─ PhotonWallBox.riemannHypothesis_of_boxes (box contour: level_window, norm_edge/left/tail/middle, Gaussian)
          └─ RHTie.riemannHypothesis_of_photonWall
              └─ PhotonSignal.riemannHypothesis_of_eta0_signal (HalfConnect.SignalTower.ofPhoton, signal_isBigO)
                  ├─ PhotonSignal.LFunction_ne_zero_of_signal_small ── ForceHalf.nonzero_of_probe_bounds_at (the chain at ½)
                  │   └─ Socket.nonzero_of_common_signal_at ── HeckeSignal, HeckeReciprocal(Bound), HeckeZeroSupremum, Continuation
                  ├─ HeckeDirichlet.LFunction_eq_dirichlet_product   (L(η₀) = ζ · L(χ₋₃))
                  └─ CMTower.riemannHypothesis_of_zeta_ne_zero       = rh-lean's sealed RH.riemann_hypothesis_of_zeta_ne_zero
Lee–Yang (off the proof path): prod_sites ← site ← PhotonRenorm.quad_ne_zero; euler_sites_nonzero ← site_eq_heckePoly,
  norm_fugacity_lt_one, heckePoly (PhotonRenorm).
```

`polynomial_reciprocal_bound` (named in `LeeYangPrimes`' docstring) is **not** in the graph: the docstring's "Open"
paragraph is commentary, not a dependency.

## 3. Counts

| cluster | nodes (est.) | inline helpers | defs/structures | source lines |
|---|---|---|---|---|
| 1 root (`LeeYangPrimes`) | 4 | 3 | 3 | 90 |
| 2 box reduction (`LevelTower`, `PhotonWallBox`, `RHTie`) | 18 | 8 | 8 | 441 |
| 3 photon levels (`PhotonLevelSignal`, `PhotonLevel`, `PhotonTargetEta0`, `PhotonSignal`, `CMShift`, `PhotonRenorm`, `CMStrip*`) | 72 | 31 | 44 | 1,505 |
| 4 chain at ½, bridge side (`HalfConnect`, `ForceHalf`, `Socket`, `CMTower`, `DeBruijnLadder`, `HilbertPolya`, `Hurwitz`) | 8 | 7 | 10 | 246 |
| 5 OpenAI Hecke trunk (`DirichletL.Hecke.*`) | 109 | 84 | 59 | 2,102 |
| 6 OpenAI `DirichletL` support (Arithmetic, Continuation, GaussSum, Poisson, CubicSieve, Reciprocity, …) | 99 | 52 | 91 | 1,750 |
| **total** | **310** | **185** | **215** | **6,160** (incl. Lee–Yang) |

Node rule used for the estimate: a theorem of ≥ 10 lines or cited by ≥ 2 reached declarations, plus the named root-facing
theorems. Nine of the 310 are structure-field projections (they belong to bundles), so about **301 node statements**; the
unit-3 fixed-point promotion would move the number by tens. Def bundles: 215 def-level declarations in 62 modules, five
structures; at one bundle per concept, on the order of **60–80 bundles**. Of the 310, `DeBruijnLadder.{zeta_one_sub_eq_zero,
near_line_of_zero_free}` and `HilbertPolya.trivial_of_zero_of_re_nonpos` (72 lines) drop out: they are only under
`CMTower.riemannHypothesis_of_zeta_ne_zero`, which rh-lean replaces by its sealed twin.

Depth of the node graph from the root (longest path, helpers transparent): 34 levels. Gate A cannot go top-down (§4).

## 4. Rule J2 decides the order; the generator needs an OpenAI source kind

69 (def, theorem) pairs in the reached graph have a def whose body cites a theorem. Root-facing ones:
`PhotonEta0.photonTargetEta0 ← bEta0_bound, theta_bEta0_fe`; `LevelTower.levelTower ← R_tendsto, norm_E_ge_three,
start_spec, bound_three_pos, line_continuous, E_differentiable`; `LevelTower.start ← eventually_line_lower`;
`HalfConnect.SignalTower.ofPhoton ← six PhotonSignal theorems`. In the trunk: `HeckeTheta.pair ← ThetaProduct.rectangularPair_k`,
`ThetaProduct.{product, rescale, rectangularPair} ← rapid_*`, `scaledEvenPair_*_continuous`, `HeckeDirichlet.{character,
residue}`, `HeckeFamily.{idealCoeff, coordinateEquiv, omega, continuedLattice}`, `IdealCharacter.ofResidue`,
`HeckeReciprocal.regularizedL`, `HeckeOrigin.poleRemoved` and others. Several of the cited "theorems" are Prop-valued
**instances** (`instNeZeroNatPeriod`, `instIsCyclotomicExtension…`, `instIsPrincipalIdealRingO`) or `_private`/`_proof_n`
auxiliaries, which a `Theorems/` stub cannot stand in for (a stub is a `theorem`, not an `instance`).

Rounds under J2 (round r: a statement is generable once everything its type needs is sealed; a bundle once every theorem
its body cites is sealed): nodes by round 0: 180 · 1: 28 · 2: 22 · 3: 49 · 4: 10 · 5: 21. The terminal theorem's statement
and `TailSubordinate` are round 5; `photonTargetEta0` is round 5; `theta_bEta0_fe` is generable at round 0 and sealable at
round 4; `HeckeTheta.pair` is round 3; `levelTower` round 7 (it appears in no statement, so it is inlined, J3).

**Options (Tom's):**
- **(A) Bottom-up, as J2 forces.** Gate A round 0 (the 180 round-0 statements, or first only the 14 under
  `photonTargetEta0`, §6), Gate B them, then round 1, … The root-facing wave (terminal, `riemannHypothesis_of_level_boxes`,
  `TailSubordinate`, the leaf) comes at round 5. No rule changes.
- **(B) Relax J2 for this route**: a Def bundle may import an *open* statement stub; every statement above it carries
  `sorryAx` until the cited theorem is sealed (visible in `FinalCheck`). The root-facing wave can then be frozen now.
  This changes a pipeline rule decided in unit 3.
- **(C) Embed** the cited theorems in the bundles (unit-4 J2 option (ii)). The generator refuses Def-embedded theorems
  today, and `theta_bEta0_fe` brings 771 lines of OpenAI's theta machinery into a Definitions file. Not recommended.

Independently of the option: `gen.py` needs a third source kind for OpenAI's layout (module root `OAI`, wrapper
`namespace OAI` and `Bridge.` dropped, a namespace map for `SevenEighths.*`/`ShortDraft*`/the `Actual*` and `Cubic*`
namespaces, which the plan proposes as `RH.OAI.<ns>`), handling for Prop-valued instances cited from def bodies, and
Stage 2 (`scripts/extract_sketch_info.lean`) run on the 78 modules. That is a tool change; it is not made on this branch.

## 5. Attachment: option (b′), recorded

The unit-4 plan's (b′) (§0 there): the route goes below the existing open leaf; three declarations are added, none changed.
For this route:

- **X1 `RH.zeta_ne_zero_of_riemannHypothesis`** (tier Theorem; PROPOSAL, in no source; ≈ 8 lines: a zero with Re s > ½ is
  not a trivial zero and not 1, so RH forces Re s = ½):
  ```lean
  theorem RH.zeta_ne_zero_of_riemannHypothesis (hRH : RiemannHypothesis) :
      ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s ≠ 0
  ```
- **X2 `RH.LeeYangPrimes.tailSubordinate_tower_exists`** (tier Conjecture, the new open leaf; PROPOSAL):
  ```lean
  theorem tailSubordinate_tower_exists :
      ∃ (levels : ℕ → PhotonLevel photonTargetEta0) (A α : ℝ), α < 2 ∧
        (∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α) ∧
        Tendsto (fun k => (levels k).N) atTop atTop ∧ Tendsto (fun k => (levels k).q) atTop atTop ∧
        TailSubordinate levels
  ```
  **Decision recorded:** one combined leaf, not two. `TailSubordinate` takes the level sequence as an argument, and no
  source constructs a single `PhotonLevel photonTargetEta0` (grep over OpenAI's Bridge: every use is a binder), so the
  tower data (existence of CM(−108) levels with the Fricke identity, `‖S_k(n)‖ ≤ A n^α`, `N_k, q_k → ∞`) is open too. A
  split (a def `photonLevels := Classical.choose …` of an existence leaf, then `TailSubordinate photonLevels`) is a def
  citing a theorem, refused by J2. **Strength:** X2 implies RH (the terminal theorem); RH does not visibly imply X2 (it
  needs the levels constructed, and `TailSubordinate` from zero-freeness, which `LeeYangPrimes`' own docstring says
  "is RH for ζ·L(χ₋₃)" and leaves unproved). So the new leaf is at least as strong as the old one, as the unit-4 plan
  says of every (b′) leaf; the route buys the form of the input, not logical progress.
- **X3** (the solution source of `RH.zeta_ne_zero_of_half_lt_re`, not a node): `obtain ⟨levels, A, α, hα, hS, hN, hq, ht⟩
  := tailSubordinate_tower_exists; exact zeta_ne_zero_of_riemannHypothesis (riemannHypothesis_of_tailSubordinate levels hα
  hS hN hq ht) s hs`. Its solution is a closing-line edit to the frozen leaf stub (Gate B).

X1–X3 are in no source; the unit-4 plan puts them in "Step 0, outside rh-lean". Not written here.

## 6. Waves

| wave | J2 round | content | statements |
|---|---|---|---|
| **next (round 0, the J2 prerequisites of the root)** | 0 | the 14 round-0 nodes under `photonTargetEta0`: `PhotonEta0.{theta_bEta0_fe, card_fiber_le, normNat_cast_int}`, `ThetaProduct.{rapid_product_sub, rapid_rescale}`, `HeckeTheta.locallyIntegrableOn_sum`, `HeckeDirichlet.{modulus_ne_bot, quotient_unit_of_norm_unit}`, `CanonicalCoefficientClass.normCharacter_factorsModulo`, and five instance/private theorems (`HeckeFamily.instNeZeroNatPeriod`, three `instIsCyclotomicExtension…`, `ActualEisensteinCoordinates.hζ`) that need the generator's instance handling; with their round-0 bundles (`bEta0`, `normNat`, the theta-pair and Eisenstein-coordinate defs) | 14 + bundles |
| rounds 1–4 | 1–4 | the rest of the 124-declaration chain under `theta_bEta0_fe` / `bEta0_bound` (42 nodes, 55 defs), each round Gate A then Gate B | 28 |
| root-facing | 5 | Def bundles `Def_RH_PhotonLevels_PhotonTarget` (`PhotonTarget`, `completed`), `Def_RH_PhotonLevels_PhotonLevel` (`PhotonLevel`, `lam`, `M`, `F`, `R`), `Def_RH_PhotonEta0_Target` (`bEta0`, `normNat`, `photonTargetEta0`; J2 imports), `Def_RH_PhotonWallBox_Box` (`box`), `Def_RH_LeeYangPrimes_TailSubordinate`; Thm stubs `RH.LeeYangPrimes.riemannHypothesis_of_tailSubordinate`, `RH.LevelTower.riemannHypothesis_of_level_boxes`; X1; X2 | 4 |
| the box reduction, photon levels, chain at ½, trunk | 0–5 | clusters 2–6 of §3, by round | ≈ 250 |
| Lee–Yang (optional, off the proof path) | 0 | `Def_RH_PhotonRenorm_E` (`heckePoly`, `E`; same text as brandt `PhotonRenorm`, unit-4 plan D3), `Def_RH_LeeYangPrimes_Sites` (`LeeYang`, `fugacity`); `RH.LeeYangPrimes.{prod_sites, euler_sites_nonzero, site_eq_heckePoly}`, `RH.PhotonRenorm.quad_ne_zero` | 4 |

Root-facing statements, quoted from the source (names `OAI.Bridge.` → `RH.`, binders and conclusions unchanged; section
`variable (levels : ℕ → PhotonLevel photonTargetEta0) {A α : ℝ}`):

```lean
def TailSubordinate : Prop :=
  ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
    DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N)) ∧
    (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
    ∀ w ∈ box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)

theorem riemannHypothesis_of_tailSubordinate (hα : α < 2)
    (hS : ∀ k n, 1 ≤ n → ‖(levels k).S n‖ ≤ A * (n : ℝ) ^ α)
    (hN : Tendsto (fun k => (levels k).N) atTop atTop)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (htail : TailSubordinate levels) : RiemannHypothesis

theorem riemannHypothesis_of_level_boxes   -- LevelTower section: hα hS hN hq included as above
    (hbox : ∀ ω : ℝ, 0 < ω → ω ≤ 1 → ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∃ Gt : ℂ → ℂ,
      DifferentiableOn ℂ Gt (box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N)) ∧
      (∀ y : ℝ, Gt (((3 : ℝ) : ℂ) + y * I) = ((levels k).R (((3 : ℝ) : ℂ) + y * I))⁻¹) ∧
      ∀ w ∈ box (1 / 2 + ω) 0 √(5 * Real.log (levels k).N), ‖Gt w‖ ≤ M * Real.exp (w.im ^ 2 / 2)) :
    RiemannHypothesis
```
`box a T Y := Set.uIcc a 3 ×ℂ Set.uIcc (T - Y) (T + Y)` (PhotonWallBox:39). `RiemannHypothesis` is Mathlib's (inside
`namespace OAI` it resolves to the root constant; no `OAI.RiemannHypothesis` exists). The renames needed by the bundles:
OAI `Bridge.CMStrip.theta` → the frozen `RH.Theta.theta`, OAI `Bridge.CMStrip.scale` → the frozen `RH.CMStrip.scale`
(same bodies; a reference substitution in the generated text, as unit 2's `ι → iota`); non-ASCII declaration names on the
route (15: `Hurwitz.η₀`, `PhotonEta0.{Pη, cη, cη_pos, Pη_f₀, pair_f₀_eq}`, `PhotonSignalTower.{δ, δ_pos}`,
`PhotonWallBox.{K₀, K₀_pos, exp_sq_le_K₀}`, `HeckeTheta.{pair_f₀, pair_g₀, pair_g₀_eq_zero}`, `EisensteinTheta.parityPair_f₀`)
get ASCII forms as in unit 2; structure fields with non-ASCII names (`HeckeTheta` pair's `f₀`, `g₀`) are in the bundles.

## 7. Drift v4.34.1 / Mathlib d13f23b7 → v4.33.1 / 0df444a (checked by name, not by compiling)

Every Mathlib/core constant the route's 714 declarations use (2,848) was looked up in an `import Mathlib` environment at
our pin. 11 are absent:
- **source-level renames** (same signatures, checked by `#check` at both pins): `ite_eq_left` → `if_pos`, `ite_eq_right` →
  `if_neg` (both written in OpenAI's source, e.g. `EisensteinTheta.lean:120–133`, `IdealEuler.lean:202`);
  `ite_eq_left_of_eq_true` → `ite_cond_eq_true`, `ite_eq_right_of_eq_false` → `ite_cond_eq_false` (elaborator-produced).
- **elaboration artefacts, to be checked by compiling at Gate B**: `Int.instPreorder`, `Int.instPartialOrder`,
  `Ideal.instInfinite`, `NumberField.RingOfIntegers.instHasFiniteQuotients` (used through `HeckeFamily.Character.ofResidue`,
  `idealCoeff_norm_le_one`, `HeckeReciprocalBound.normWeight_le_of_re_ge`: a `Fintype`/finite-quotient instance path that
  may not exist at 0df444a), `PolynormableSpace.continuousSMul` (via `LFunction_eq_dirichlet_product`, `completed_eq`,
  `Continuation.product_identity_on_halfPlane`, `HeckeSignal.signalMellin_eq_amplitude`), `max_lt_iff._simp_2`, the private
  `Real.lt`.
Lists in the session scratchpad `unit4tail/missing_at_pin.txt`, `whouses.txt`.

## 8. What this plan does not do

No statement is frozen on this branch (§4: J2 round 5 for the root-facing wave; the generator lacks the source kind). No
file outside rh-lean was written. No `Theorems/`, `Definitions/`, `nodes.yaml`, ledger or lock change. The open leaf
`RH.zeta_ne_zero_of_half_lt_re` is unchanged and `FinalCheck` still prints its one `sorryAx`.
