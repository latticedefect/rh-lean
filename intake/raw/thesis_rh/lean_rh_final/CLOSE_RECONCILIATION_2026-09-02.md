# CLOSE RECONCILIATION — every top-level RH theorem in the tree, what each costs, which one is canonical

*2026-09-02, main session, by hand (Tom: "we have multiple, this is insane — so fix it").
Every axiom list below was printed TONIGHT from the built oleans
(`lake env lean` on scratch files, no build; run log 19:19–19:23). This file
supersedes the convention of `Canonical.lean` (2026-07-09), the sorry column of
`FINAL_DEPENDENCY_MAP.json` (2026-07-07, 38 modules, root `Close`) and the close
table of `LIBRARY_MAP.md` (2026-07-11). Additive: nothing is deleted or retired;
the older files stay as the record of their dates. Tree size tonight: 344 `.lean`
files; the live import cone of `Closed.lean` is 200 project modules.*

## 0. The one fact that organizes everything

The tree PROVES, pure trio (standard axioms only, no citation):

| theorem | statement |
|---|---|
| `TheSwing.stability_iff_rh` | `StabilityHypothesis ↔ RiemannHypothesis` |
| `TheSwing.towerLimit_iff_rh` | `(∀ x > 1, TowerLimitIdentity x) ↔ RiemannHypothesis` |
| `TheSwing.fourLegs_iff_rh` | `FourLegsHypothesis ↔ RiemannHypothesis` |
| `TowerLimitClosed.towerLimitIdentity_iff` | per level: tower-limit identity ↔ `W_x ⪰ 0` |
| `TheSwing.the_price` | the audit statement: all four names are one statement |

Consequence: **every "close" in the tree is this equivalence with RH plugged in
under one of its names.** A close that is unconditional in its TYPE carries RH as
a named axiom; a close that is pure trio in its PRINT carries RH as a hypothesis
in its type. There is no unconditional RH theorem in the tree, and the tree
itself proves why the named inputs are RH.

## 1. The table (printed tonight)

Legend: **type** = unconditional (`: RiemannHypothesis`) or conditional (hypothesis
in the binder) · **print** = `#print axioms` beyond the standard trio
(propext, Classical.choice, Quot.sound) · **what the extra input is**.

### RiemannHypothesis/ (our tree)

| # | theorem | file:line | type | print beyond trio | what the input is | status |
|---|---|---|---|---|---|---|
| 1 | `Closed.riemann_hypothesis_closed_ours` | Closed.lean:147 | unconditional | `tower_limit_identity_2026` | RH (kernel: `towerLimit_iff_rh`) | **CANONICAL CLOSE** |
| 2 | `Closed.riemann_hypothesis_closed_tower` | Closed.lean:117 | unconditional | `tower_limit_identity_2026` | same as 1 | same proof term as 1 via `weil_criterion_windows_proved`; superseded by 1 |
| 3 | `Closed.riemann_hypothesis_closed` | Closed.lean:86 | unconditional | `stability_theorem_2026` | RH (kernel: `stability_iff_rh`) | the 07-04 citation form; superseded by 1 |
| 4 | `riemann_hypothesis_via_transport_sorry` | Retirement.lean:494 | unconditional | **`sorryAx`** | a live sorry (`Retirement.transport`) | NOT a close; never cite |
| 5 | `rh_from_geometric` | Retirement.lean:507 | unconditional | `GeometricRH.geometric_prime_sieve` | bundled axiom (E8/Leech optimality + magic conditions ⟹ prime sieve); RH-strength | alternate route, one bundled axiom |
| 6 | `riemann_hypothesis_via_physics` | Retirement.lean:781 | unconditional | `sigma_localization_from_resolvent`, `sphere_packing_ramanujan_bridge` | leg-3 transfer (Connes 1999 OS + Eichler–Selberg; RH-strength) + leg-2 lift (Eichler–Shimura, classical) | alternate route, two cites |
| 7 | `riemann_hypothesis_via_sieve` | Retirement.lean:788 | unconditional | `WeilExplicit.li_criterion`, `ramanujan_dominance_implies_li_positivity` | Li 1997 (classical) + RH-strength dominance | alternate route |
| 8 | `riemann_hypothesis_via_euler` | Retirement.lean:819 | conditional `hE : EichlerSelbergHypothesis` | none | `hE` = ζ(s)ζ(s−1) ≠ 0 on ½<Re s<1 = RH under another name (converse classical, not formalized) | honest conditional form |
| 9 | `TheProof.riemann_hypothesis` | Close.lean:432 | conditional `hE` | none | as 8 | the 07-09 "canonical"; same content as 8 |
| 10 | `Canonical.riemann_hypothesis` | Canonical.lean | conditional `hE` | none | re-export of 9 | superseded by this file |
| 11 | `riemann_hypothesis_retired` | RetirementClosed.lean:86 | conditional `hE` | none | as 8 | same content as 8/9 |
| 12 | `riemann_hypothesis_of_four_legs` | FourLegs.lean:126 | conditional `FourLegsHypothesis`, `DominationHypothesis` | none | four legs = RH (kernel); domination is PROVED (`AnnihilatorAssembly.domination_annihilator`) so that binder is dischargeable | hypothesis form of 1 |
| 13 | `TowerLimitClosed.riemann_hypothesis_of_atomic` | TowerLimitClosed.lean:370 | conditional `AtomicZeroSide` | none | the atomic zero-side identity (RH-strength, census 08-31) | hypothesis form |
| 14 | `TheSwing.rh_of_atomic` | TheSwing.lean:168 | conditional `AtomicZeroSide` | none | as 13 | restatement of 13 |
| 15 | `Transport.riemann_hypothesis_confluence` | Transport.lean | conditional `TransportHypothesis` | none | the spectral joint (symmetric operator with eigenvalues i(2z−1) over the zeros) | operator route, hypothesis form |

### ClassicalRH/ (the sibling tree)

| # | theorem | file:line | type | print beyond trio | status |
|---|---|---|---|---|---|
| 16 | `WeilFromPhysics.riemann_hypothesis` | WeilFromPhysics.lean:187 | unconditional | `sphere_packing_ramanujan_bridge`, `sigma_localization_from_resolvent` | = 6 |
| 17 | `FreshClose.riemann_hypothesis` | FreshClose.lean:89 | unconditional | same two | literally `WeilFromPhysics.riemann_hypothesis` re-exported (07-10) |
| 18 | `CertificateClose.riemann_hypothesis_one_axiom` | CertificateClose.lean:53 | unconditional | `sigma_localization_from_resolvent` | leg 2 by kernel LDLᵀ certificate; ONE cite; the minimal print on the ClassicalRH side |
| 19 | `GeometricRH.riemann_hypothesis` | GeometricRH.lean:199 | unconditional | `geometric_prime_sieve` | = 5 |
| 20 | `WeilExplicit.rh_from_sieve` | WeilExplicit.lean:295 | ζ ≠ 0 for Re s > ½ | `li_criterion`, `ramanujan_dominance_implies_li_positivity` | = 7's engine |
| 21 | `WickFunctionalEquation.riemann_hypothesis_from_wick` | WickFunctionalEquation.lean:127 | unconditional | `weil_positivity_implies_rh` | one bundled axiom (palindromy + positivity + critical circle ⟹ RH); RH-strength |
| 22 | `Confluence.Transport.riemann_hypothesis_confluence` | Confluence/Transport.lean:117 | conditional `TransportHypothesis` | none | = 15 (the 428 original) |
| 23 | `MarkovReflection.riemann_hypothesis_from_markov` | MarkovReflection.lean:219 | — | (no olean; file broken, `sorryAx` per Canonical.lean 07-09) | NOT a close |

## 2. The decision

**Canonical close: `RiemannHypothesis.Closed.riemann_hypothesis_closed_ours`.**
Unconditional in type; print = standard trio + `tower_limit_identity_2026`;
Weil's criterion consumed as the PROVED `weil_criterion_of_domination` on the
PROVED knife `AnnihilatorAssembly.domination_annihilator`; and the tree proves
in the kernel that its one axiom is RH (`TheSwing.towerLimit_iff_rh`).

**Canonical THEOREM (the thing that is actually unconditional):
`TheSwing.stability_iff_rh` / `the_price`.** That is the artifact's content: the
explicit formula on windows proved, the knife proved, Weil's criterion proved,
and the whole thing an equivalence with RH. Every close is a corollary of it
with RH renamed.

Everything else in the table is kept, unedited, as an alternate route or a
historical form; none is deleted. Rows 4 and 23 are not closes and must not be
cited as such.

## 3. What is missing (the same answer in every row)

- Row 1: the axiom `tower_limit_identity_2026` — RH.
- Rows 8–11: `EichlerSelbergHypothesis` — RH under another name.
- Rows 12–14: the four legs / the atomic zero side — RH (kernel equivalence).
- Row 15/22: `TransportHypothesis` — the Hilbert–Pólya operator; RH-strength.
- Rows 5, 6, 16–19, 21: one bundled or two named citations, each carrying the
  local→global transfer (Connes OS + Eichler–Selberg) or a bundle containing it;
  the census (08-31) and `Canonical.lean` (07-09) both flag these as "very likely
  the same open content", never proved equal.

The non-RH-strength items that genuinely move the tree are unchanged from the
08-31 census: the FKS explicit-PNT-error program (8 sorries on one wall), the
knife-converse construction (2 staged sorries), the Hurwitz zeros-of-limits
theorem and ζ-zero enumeration (Mathlib-absent infrastructure), and the Eichler
trace identity in window coordinates at the correct normalization (Sage-first).

## 4. Live sorry census (code-position, grep 2026-09-02)

Retirement 5 · PaymentRegimes 4 · Close 4 · AnnihilatorAssembly 4 · KnifeT34 3 ·
EnvelopeDecomposition 3 · Routes/HeckeOperator 3 · OnoSaad 3 · PaymentTeeth 2 ·
one each: TowerLimitClosed, ScatteringRigidity, PoleCombDominance, PaymentFG,
PaymentEnvelope, PNTCite, KnifeConstruction, HeisenbergGate (untracked file),
ExplicitFormula, Collapse, Certificate, BoundaryDecayMechanism,
Confluence/ZetaThetaSelfDuality. (SpectralCalculus shows one hit; its 08-31 print
is pure trio — docstring mention, to be confirmed.) None of these is on the proof
term of row 1: its print is the trio plus the one axiom.

## 5. Tonight's leaves, for the record

`DigammaQuarter.lean` (ψ(¼) closed form; committed), `FlankStep.lean` (level
induction step; committed), `LevyBilinear.lean` (bilinear Lévy form; on disk,
worker-built, NOT verified by hand, NOT committed). None is in any close's import
cone; none changes any print above.

## Addendum 2026-09-02 (late) — the physics route was mis-filed above, and its Lean was broken by me

The table above lists no physics-route close. That was wrong twice over. (1) The
route exists in the tree: `BrandtTowerWitness.rh_of_scaffolds_deep` (trio +
`scaffold_stable_tower_law_deep`, domain `x ≥ bathtubThreshold ≈ 1.1925`) and
`FiniteBornPositivity.rh_of_born_scaffold` (trio + `scaffold_born_tower_transfer`,
the transfer only — nonnegativity of the Born witness is a theorem,
`bornWitness_nonneg`). (2) `BrandtTowerWitness.lean` had lost Part 7 (the bathtub
domain reduction, outer commit 878b8a16) in the 2026-08-31 OOM recovery's over-revert,
and my commit af8d9259 (2026-09-02, TaylorTails) sealed the loss in; `FiniteBornPositivity`
did not build against the tree. Restored tonight from 878b8a16 (510 lines), rebuilt
`--old` (92 s), both importers green, prints by hand as listed. The physics route is the
PROGRAM for discharging the one axiom — a witness whose nonnegativity and convergence are
both proved — and the price theorem does not forbid it; it says the witness earns its keep
by its construction. Rows 1–23 stand; this addendum corrects the framing that every route is
"RH renamed" as if nothing were to be built.

## Addendum 2026-09-03 — the night's new files, prints by hand (main session)

Every file below built `--old` as a single module and printed only the standard trio for every
listed theorem (`lake env lean` on scratch files `s*_axioms.lean`, no `sorryAx`, no custom axiom).
None of them is on the canonical close's proof term; none changes rows 1–23. The July maps
(`PROOF_SKETCH.md`, `CORPUS_MAP.md`, 2026-07-07) are STALE — this file is the current map.

| file | lines | what is proved (pure trio) | named hypothesis left |
|---|---|---|---|
| `RiemannHypothesis/TheClose.lean` | 149 | `stability_unconditional_band`; `stability_of_step_closure (hc) (hstep : StepClosure c) : StabilityHypothesis` | `StepClosure c` (= Stability at every rung; RH) |
| `RiemannHypothesis/BandKernel.lean` | 240 | `stability_band_299 (hM hδ hS)`; `archKernel_45_ge_neg_seven` | hM, hδ, hS (a digamma band bound + a 45×45 pencil; not RH-strength) |
| `RiemannHypothesis/KappaNoncollapsing.lean` | 275 | `groundEnergy`; `stabilityAt_iff_groundEnergy_nonneg`; `groundEnergy_antitone`; `rh_of_kappa`; `rh_of_kappaLaw` | `KappaNoncollapsing` / `KappaLaw` (RH) |
| `RiemannHypothesis/PolyaKernel.lean` | 373 | `Phi`; `polya_gamma_integral` (c = ½) | — (its three Props are now theorems, below) |
| `RiemannHypothesis/PolyaKernelSchwartz.lean` | 1088 | `polya_even`, `polya_smooth`, `polya_decay_two_sided`, `polyaSmoothEven_holds`, `polyaMellinIntegrable_holds` | Schwartz for Φ (open, not RH-strength) |
| `RiemannHypothesis/PolyaTransform.lean` | 732 | **`polyaTransform_holds : ∀ ρ, mellinWindow Phi ρ = ½·xi ρ`**; `polya_isNullOnZeros`; `polya_cutIdentity_unconditional`; `groundEnergy_le_tail_unconditional` | — |
| `ClassicalRH/LeeYang/{Proof,Full,Asano,NSpin,Close,NSpinFull,AsanoLemma,Brandt167}.lean` | ~1800 | `asano_general`; `ruelle_core` (n-spin Lee–Yang, isingZ sign corrected to exp(−2β·cut)); `lee_yang_at_level_167`; `brandt167_zeros_on_circle` | — |
| `RiemannHypothesis/LeeYangBridge.lean` | 232 | `approximant_zeros_real`; **`rh_of_leeYangRepresentation : LeeYangRepresentation → RiemannHypothesis`** (on `HurwitzZeros.im_eq_zero_of_limit`) | `LeeYangRepresentation` (Newman's condition on Φ; RH-strength) |
| `RiemannHypothesis/ThetaLeeYang.lean` | 313 | `jacobiTheta₂_half_add_half_tau`; `theta_half_periods`; `theta_zeros_re_half (h : ThetaZerosLattice)` | `ThetaZerosLattice` (triple-product converse; classical, not RH-strength) |
| `RiemannHypothesis/PrimonGasLeeYang.lean` | 79 | `finite_gas_zero_re`; `factor_zero_at`; `lineShift_iff_rh : LineShift ↔ RiemannHypothesis` | `LineShift` (= RH by definition) |
| `RiemannHypothesis/PairCorrelationFinite.lean` | 863 | `montgomery_finite`; `pairSum_eq` (Plancherel); `K_pureImag_ge_one` | `KeyProposition κ` (Lamzouri Prop 2.1; not RH-strength) |
| `RiemannHypothesis/PairCorrelationKey.lean` | 1484 | `master_inner`; `g_normSq_sub_h_normSq` (Krein index 1 per zero); `sum_alpha_eq_card`; **`keyProposition_holds_of (hBessel) : KeyProposition κ`**; `simpleReal_ge_of` | `hBessel` (the tensor Bessel step; S17c in flight → `PairCorrelationBessel.lean`) |

Doors, as named hypotheses in the kernel (each RH-strength; the tree proves or defines the
equivalence): `tower_limit_identity_2026` (row 1) · `StepClosure c` · `KappaLaw` · `AtomicZeroSide`
(rows 13–14) · `TransportHypothesis` (rows 15/22) · `EichlerSelbergHypothesis` (rows 8–11) ·
`LeeYangRepresentation` · `LineShift` · the physics scaffolds (`scaffold_stable_tower_law_deep`,
`scaffold_born_tower_transfer`). Open non-RH facts: `ThetaZerosLattice`, `KeyProposition` (one
lemma), Schwartz for Φ, the digamma band bound (`BandKernel`'s hδ/hS). Sorry census of §4 not
re-run tonight.
