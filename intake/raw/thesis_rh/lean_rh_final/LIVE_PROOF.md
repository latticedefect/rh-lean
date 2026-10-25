# LIVE_PROOF.md — the closing map of `lean_rh_final`

**Date: 2026-09-03.** This is the entry point for closing work. It supersedes `PROOF_SKETCH.md` and
`CORPUS_MAP.md` (both 2026-07-07, stale; kept in place, additive rule) and sits beside
`CLOSE_RECONCILIATION_2026-09-02.md` (the 23 closes reconciled) and `DEPENDENCY_MAP_2026-09-03.md`
(import cones, proof-term paths, sorry and axiom census; regenerate with
`python3 scripts/build_dependency_map.py <date>`; proof-term paths with `scripts/proof_paths.lean`).
Every claim here was verified on 2026-09-03 by an `#print axioms` run from a scratch file
(`lake env lean`) or by reading the named file. Tiers: **kernel** (pure trio print),
**computation** (Sage/arb receipt), **reading** (a statement about the record).

## 1. The statement

`RiemannHypothesis/Zeros.lean` (40 lines, imports only Mathlib's `RiemannZeta`):
`IsNontrivialZero s := riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1` and
`RiemannHypothesis := ∀ s, IsNontrivialZero s → s.re = 1/2`. Nothing else is in the file.

## 2. The one organizing fact (kernel)

There is **no unconditional `RiemannHypothesis` theorem** in this tree. `RiemannHypothesis/TheSwing.lean`
proves, pure trio:

```
stability_iff_rh  : StabilityHypothesis ↔ RiemannHypothesis        (line 153)
towerLimit_iff_rh : (∀ x > 1, TowerLimitIdentity x) ↔ RiemannHypothesis
fourLegs_iff_rh   : FourLegsHypothesis ↔ RiemannHypothesis
the_price         : every named close's hypothesis is RH itself
```

`StabilityHypothesis := ∀ x > 1, ∀ g, IsWindow x g → 0 ≤ weilForm x g` (`WeilForm.lean:111`), with
`weilForm x g = 2·poleMoment g² + (1/π)∫₀^∞ ĝ²·archKernel − 2·primeComb x g` (`WeilForm.lean:95`) and
`IsWindow x g` = smooth, even, supported in |w| ≤ log x / 2. Every close in the tree derives RH from a
Prop that this file, or a sibling, proves equivalent to RH.

## 3. The canonical close and what is on its proof term

`Closed.riemann_hypothesis_closed_ours : RiemannHypothesis` — print (2026-09-03, after the import swap):
`[propext, Classical.choice, Quot.sound, Closed.tower_limit_identity_2026]`.

The proof term touches 36 project modules (metaprogram `#proofpath`, 2026-09-03; `Retirement` on that
list is now `Domination`, see §9): Annihilator, AnnihilatorAssembly, AnnihilatorTail, ArchKernel,
ArchWeld, Assembly, Closed, CosGaussLadder, Domination, ExplicitFormula, ExplicitFormulaWindows,
GuinandWeil, Hadamard, KnifeConstruction, KnifeT34, KnifeT7Margin, KnifeT7MarginRadius,
KnifeT7MarginTaper, LineShift, MellinAtom, PairGramExpansion, PoleTerms, RealZeros, RightLineComb,
TaperAnnulus, TaperAssembly, TaperDriftBound, TaperMarginRadius, TaperWindow, TowerLimit, WeilForm,
Xi, XiConj, ZeroSideSwap, Zeros, ZoneTwoTaper. Import cone after the swap: **47 modules** (was 183).

## 4. Proved unconditionally on the live path (kernel, all pure trio)

| theorem | file | content |
|---|---|---|
| `Assembly.explicit_formula_windows_weighted` | Assembly.lean | `weilForm x g = Σ'_ρ m_ρ · Re(zeroTransform g ρ)`, summable; 15 modules on its term |
| `AnnihilatorAssembly.domination_annihilator : DominationHypothesis` | AnnihilatorAssembly.lean | every off-line zero of ξ buys a window with `weilForm < 0` (the knife; closed 2026-08-30) |
| `weil_criterion_of_domination` | Domination.lean | `DominationHypothesis → StabilityHypothesis → RH` (Weil's criterion, ours) |
| `weil_criterion_windows_proved` | CriterionClosed.lean | the criterion as a theorem, no citation |
| `TheSwing.exists_stability_region_unconditional` | TheSwing.lean | the two-band floor; comb empty for x < 2; bathtub X₁ ≈ 1.1925 (TheSwingBathtub) |
| `FiniteCertificate.headCertificate_of_finite` | FiniteCertificate.lean | Stability on (1, x₀] reduced to a finite Schur block on even polynomials + three numbers |
| arb script 265 (computation) | sage/ | discharges the block through x₀ = 4.99 (blocks at 2.99 / 3.5 / 3.99 / 4.99) |
| `Xi.xi_zero_iff`, `XiConj`, `RealZeros` | Xi.lean, XiConj.lean, RealZeros.lean | ξ's zeros = nontrivial zeros; conjugate pairs; the Klein-four orbit |
| `WidthInduction.rh_of_base_and_step` | WidthInduction.lean | base on (1, x₀] + `StepCondition` at every rung x₀·cⁿ ⟹ RH (S8, 2026-09-02zz) |

## 5. The doors — named Props, each RH-strength unless stated

| door | file | what it says | proved relation to RH | import cone |
|---|---|---|---|---|
| `tower_limit_identity_2026` (axiom) / `TowerLimitIdentity x` | Closed.lean / TowerLimit.lean | for every window, `weilForm x g` is the limit of a nonnegative sequence | `stability_of_tower_limit` (pure trio); `towerLimit_iff_rh` | 47 |
| `FourLegsHypothesis` | FourLegs.lean | per level: cuspidal certificate Q ≥ 0, Q = id + eis + ell, id → pole+arch, eis → −2·comb, ell → 0 | `riemann_hypothesis_of_four_legs`, `fourLegs_iff_rh` | 6 |
| `StepCondition x₁ x₂` | WidthInduction.lean / FlankStep | flank positivity + Schur cross-term bound across one width rung | `rh_of_base_and_step` | 87 |
| `StepClosure c` | TheClose.lean | the width-induction step, TheClose form | `stability_of_step_closure` | 88 |
| `KappaLaw` / `KappaNoncollapsing` | KappaNoncollapsing.lean | mixing-rate lower bound on the ground energy | `rh_of_kappaLaw` | 91 |
| `AtomicZeroSide` | TowerLimitClosed.lean | scoped sorry `atomic_zero_side` | `riemann_hypothesis_of_atomic` | 48 |
| `TransportHypothesis` | ClassicalRH/Confluence/Transport.lean, RiemannHypothesis/Transport.lean | dressed BBM eigenproblem self-adjoint in the η-weighted space | `Retirement.riemann_hypothesis_of_transport` (used by ConfluenceClose) | 10 (ClassicalRH) |
| `EichlerSelbergHypothesis` | ClassicalRH/KestenMcKay.lean | ζ(s)ζ(s−1) ≠ 0 in the strip | Canonical.lean / Close.lean (`TheProof.stability hE`) | — |
| `LeeYangRepresentation` | LeeYangBridge.lean | Ξ = locally uniform limit of rescaled ferromagnetic Ising partition functions in the fugacity e^{i s_k t} | `rh_of_leeYangRepresentation` (⟹ only, via Hurwitz on Ξ) | 62 |
| `LineShift` | PrimonGasLeeYang.lean | **defined as RH**; `lineShift_iff_rh := Iff.rfl`. Not a door. | — | 2 |
| `scaffold_stable_tower_law_deep`, `scaffold_born_tower_transfer` (axioms) | BrandtTowerWitness.lean, FiniteBornPositivity.lean | level-tower witness nonneg + convergent; Born transfer | `rh_of_scaffolds_deep`, `rh_of_born_scaffold` (trio + the scaffold) | 62 / 63 |

**Two sub-trees.** Every window-side door funnels into `StabilityHypothesis`. The zero-side doors
(`LeeYangRepresentation`, `TransportHypothesis`) go to RH directly. No file mentions both
`LeeYangRepresentation` and `StabilityHypothesis` (grep, 2026-09-03); the two sides are joined only at RH.

## 6. Zero-side objects proved unconditionally (kernel)

| theorem | file | content |
|---|---|---|
| `PolyaKernel.polyaTransform_holds` | PolyaTransform.lean | `mellinWindow Phi ρ = ½·xi ρ` for all ρ (Pólya's Φ has transform Ξ) |
| `polya_isNullOnZeros`, `polya_cutIdentity_unconditional`, `groundEnergy_le_tail_unconditional` | PolyaTransform.lean | Φ vanishes on the zeros in the window sense; cut identity; `groundEnergy x ≤ zeroForm(Φ·(1−χ)) / mass(Φ·χ)` for every smooth even cutoff χ in the window |
| `PairCorrelationKey.keyProposition_holds` | PairCorrelationBessel.lean | for every Fejér-type kernel and every conjugation-invariant finite multiset Z: `simpleReal Z ≥ 2|Z| − Re Σ K(z−s)²` (Lamzouri Prop 2.1; S17c, 2026-09-03dd) |
| `LeeYangBridge.rh_of_leeYangRepresentation` | LeeYangBridge.lean | a Lee–Yang representation of Ξ implies RH (Hurwitz `HurwitzZeros.im_eq_zero_of_limit`) |
| `asano_general`, `ruelle_core`, Brandt167 zeros on the circle | ClassicalRH/LeeYang/ | the Lee–Yang machinery itself |

## 7. What is known not to work (reading; each line sourced in `../proof.md`)

- **The level tower is zero-free** (H-283, 2026-09-02ww; W3 2026-09-02kk; H-266 2026-09-02j): every
  mass-normalized level-p Hecke witness tends, as p → ∞, to the square-index comb
  Σ_k Λ(k)k⁻¹·autocorr_g(2 log k), which contains no zero of ζ. Theorem-grade (Gross's trace formula +
  Serre equidistribution), confirmed to 5 digits. The same object was measured in July as the
  identity channel T(g) at 5–7 % of pole + arch (210, 2026-07-11). **Consequence:** `FourLegs`'s
  `plancherel` field, typed on the identity leg, cannot be met by the level tower as written; the tower
  index in `rh_of_level_identity` must be the width at fixed level (S7/S8).
- **A linear-square witness is equivalent to W ⪰ 0** (obstruction 225, 2026-08-25): no finite
  sum-of-squares witness is cheaper than Stability itself.
- **The FG three-move Tendsto is false** (2026-09-02, MirrorLimit): `poleMoment` is unbounded on
  windows; the concrete mirror-margin route diverges.
- **The primon gas at finite S has its zero lines at Re = 0**, not ½ (`factor_zero_at`); the truncated
  Euler product does not converge in the strip. The uniform shift is the S-uniformity of
  `14_number_theory/rh_proof/proof.md` §6.1 and is not in Lean under any name.

## 8. Axiom census (every `axiom` declaration in `RiemannHypothesis/` and `ClassicalRH/`, 2026-09-03)

**Proved elsewhere — the axiom copy is legacy, kept under the additive rule:**
`WeilForm.weil_criterion_windows`, `Confluence/StabilityTheorem.weil_criterion_windows` (→
`weil_criterion_windows_proved`); `Closed.domination_2026` (→ `domination_annihilator`);
`Confluence/ExplicitFormulaAxiom.explicit_formula_windows` (→ `Assembly.explicit_formula_windows_weighted`);
`KestenMcKay.km_log_potential_formula` (→ `KMLogPotentialProved`, 2026-07-11).

**RH-strength (the joint under another name):** `Closed.stability_theorem_2026`,
`Closed.tower_limit_identity_2026`, `BrandtTowerWitness.scaffold_stable_tower_law`,
`scaffold_stable_tower_law_deep`, `FiniteBornPositivity.scaffold_born_tower_transfer`,
`GeometricRH.geometric_prime_sieve`, `MarkovReflection.rh_from_markov`,
`WeilFromPhysics.sigma_localization_from_resolvent`, `OnoSaad.ono_saad_transfer`,
`Routes/HeckeOperator.eichler_selberg_zeta_transfer` (the June axiom), `WickFunctionalEquation.weil_positivity_implies_rh`.

**Citations of published theorems:** `WeilExplicit.weil_explicit_formula`, `WeilExplicit.li_criterion`,
`Routes/HeckeOperator.eichler_selberg_trace`, `jacquet_langlands`, `OnoSaad.trace_decomposition`,
`ramanujan_from_trace`, `GeometricDeligne.sphere_packing_ramanujan_bridge`,
`Confluence/MembershipTarget.brs_corollary_1_1`.

**Data / analysis scaffolds, not audited tonight:** `BrandtTowerWitness.scaffold_Tm167`,
`CascadeHecke.brandt_167`, `cascade_pairing_22`, `cascade_pairing_16`,
`LeibnizChebyshev.scaffold_squareWaveConverges`, `WeilExplicit.ramanujan_dominance_implies_li_positivity`.

None of these is on the proof term of any theorem listed in §4 or §6.

## 9. The "Close" files (eleven; none closes RH unconditionally)

| file | what it holds |
|---|---|
| `Closed.lean` | **canonical**: `riemann_hypothesis_closed_ours` (trio + `tower_limit_identity_2026`); `_closed_tower`, `_closed` on the legacy axioms |
| `CriterionClosed.lean` | `weil_criterion_windows_proved` (pure trio) |
| `TheClose.lean` | `stability_of_step_closure : StepClosure c → StabilityHypothesis` |
| `TowerLimitClosed.lean` | `riemann_hypothesis_of_atomic`; the scoped sorry `atomic_zero_side` |
| `ConfluenceClose.lean` | RH from `hE ∨ TransportHypothesis` (pure trio, joint in type) |
| `RetirementClosed.lean` | `riemann_hypothesis_of_domination` re-pointed to the explicit hypothesis |
| `NarrowWindowClosed.lean` | narrow-window gate (2026-09-02/03); no RH-concluding theorem, no axiom |
| `Close.lean` | the 07-08 `TheProof.stability hE` chain; 4 code sorries; legacy |
| `ClassicalRH/CertificateClose.lean` | `riemann_hypothesis_one_axiom` (sigma_localization) |
| `ClassicalRH/FreshClose.lean` | bridge + sigma_localization |
| `ClassicalRH/Confluence/CloseTarget.lean`, `ClassicalRH/LeeYang/Close.lean` | targets; no RH theorem, no axiom |

## 10. Sorries (code, comments stripped; 2026-09-03)

Sixteen modules carry 25 code sorries: OnoSaad 3, Routes/HeckeOperator 3, Certificate 1, Close 4,
Collapse 1, EnvelopeDecomposition 3, ExplicitFormula 1 (a stale duplicate of Assembly's proved result),
HeisenbergGate 1, KnifeConstruction 1, KnifeT34 1, PaymentFG 1, PaymentRegimes 3, PaymentTeeth 2,
Retirement 4, ScatteringRigidity 1, TowerLimitClosed 1. **None is on any live proof term** (§3, §4, §6;
`sorryAx` absent from every print).

**Dead file:** `ClassicalRH/Routes/SpherePackingWire.lean` imports `Framework.*`, a package this Lake
project does not require; it has never built here and nothing imports it (found by the serialized
rebuild, 2026-09-03). Every other import prefix in the tree resolves (Mathlib, SpherePacking,
PrimeNumberTheoremAnd, RiemannHypothesis, ClassicalRH).

## 11. Build discipline and the clean environment

- **2026-09-03 swap:** `DominationHypothesis` and `weil_criterion_of_domination` moved from
  `Retirement.lean` (87 imports) to `Domination.lean` (imports `WeilForm`, `Xi`); `AnnihilatorAssembly`,
  `Closed`, `FourLegs`, `PinningWire` import `Domination`. `ConfluenceClose` and `RetirementClosed` still
  import `Retirement` (they use it). Cones: Closed 183 → 47, TheSwing 186 → 50, TheClose 200 → 88,
  KappaNoncollapsing 203 → 91, LeeYangBridge 197 → 62, PolyaTransform 206 → 95.
- **Recipe (Lake 5.0.0, no `-j` flag):** one build lane on the machine;
  `LEAN_NUM_THREADS=2 timeout 900 lake build --old <Single.Module>` after any edit; `#print axioms`
  from a scratch file via `lake env lean`; commit. Full re-verification = the serialized deps-first
  rebuild (`scripts/` order from the map; one plain `lake build <M>` per module, so at most one module
  compiles per step).
- New work goes in **leaf files**; never edit a widely imported file without the swap-style rehearsal.
