# SPAN AUDIT: Frobenius / Hecke / Brandt / prime-level data into ζ's Weil positivity (2026-11-01)

Tom: "don't we have a shit ton of work that defines that span". Scope (Tom, mid-task): only what is inside this
repository: the sealed DAG (`Theorems/`, `Vendor/`, `Definitions/`, `dag/nodes.yaml`) and `intake/`. Thesis files are read
from `intake/raw/thesis_rh/lean_rh_final/` (byte-identical to the thesis), OpenAI from `intake/raw/openai_bridge/`.
Nothing under `new-physics/` was read. Paths below are relative to `intake/raw/` unless they start with `Theorems/`.
Read-only except this folder. No `lake build`. One Lean file checked through the LSP: `Span.lean` (this folder).

Sources used for coverage: the thesis's own machine list of RH terminals
(`thesis_rh/lean_rh_final/RHClose/verification/September27Engine/rh_terminals_2026-09-27.txt`, 118 theorems in
`RHClose`/`RiemannHypothesis`/`ClassicalRH` concluding RH, with residual hypotheses); inventory List 2
(`plans_2026-11-01/inventory/INVENTORY.md` l.20237ff, 699 entries, 278 match the span keywords); a fresh grep of every
`riemannHypothesis*`/`rh_of*` theorem in `openai_bridge/lean/OAI/Bridge/` (54) and of `plans_2026-10-3*/`,
`plans_2026-11-01/`, `brandt_bridge/`; and the existing verdict documents (`LIVE_PROOF.md` §8; Door 1–4 ledgers and
`doors/ghost/NOTES.md`; `plans_2026-10-31/survey/OAI_SURVEY.md`; the thesis's `RHClose/PROOF-PATH.md`,
`RHClose/CURRENT_GOLDEN_DEPENDENCY_AUDIT_2026-09-13.md`). Where a verdict below rests on one of those, it says so.
INVENTORY_SOURCES List 2 (185) is the `new-physics` delta: out of scope; its OpenAI names were audited on the intake copies.

## 0. Bottom line

* **No span attempt has a remaining hypothesis that is both smaller than RH and sufficient for RH.** Every theorem that
  reaches RH from Hecke/Brandt/prime-level data does so through a hypothesis that is RH-strength (usually *equivalent* to
  RH because some free datum, a vector, a lift, a coefficient map, a gauge, a measure, can be chosen to encode the answer),
  circular, or false.
* The recurring mechanism, now a Lean theorem (`Span.lean`, `free_scale_match_iff`): when the Hecke side enters only as a
  nonnegative quadratic form with a free vector, "graph energy − analytic residual → 0" is **equivalent** to "the analytic
  limit is ≥ 0", i.e. to `SharpGap`, i.e. RH. The Brandt/Hecke data drop out of the statement entirely.
* The one genuinely arithmetic, non-RH input in the whole span is the **fixed-tooth class-error limit** on the actual
  supersingular tower (`ss_fixedPair_limit`, an Eichler–Selberg consequence): it carries the *prime* half of the Weil
  form (the Λ(n) comb) out of Brandt traces. It is plausibly true but cannot be stated at the pin (its tower is a `sorry`
  def; the construction is in `lean_flt_base`, FLT v4.33.0), and it does not reach RH: what remains after it is the sign
  of the finite residual, which is RH (`SSCarrierSign`).
* Proved here (`Span.lean`, all `[propext, Classical.choice, Quot.sound]`): the thesis **axiom** `scaffold_Tm167` is a
  theorem (it never needed to be an axiom; no RH content); three verdict certificates (`free_scale_match_iff`,
  `free_representation_iff`, `tolerant_gap`/`not_tolerant_of_window`).

## 1. Counts

Grouped records (theorems sharing one open hypothesis are one record; theorem counts in brackets).

| verdict | records | theorems |
|---|---|---|
| RH-STRENGTH | 23 (T1 T2 T3 T5 T7 T8-sharp T9 T10 T13 T14 T15; O1 O2 O3 O5 O6 O7; R1 R2 R3 R5 R6 R7) | ~96 |
| FALSE | 4 (T4, T8-tolerant, T16a, O4) + 3 secondary readings (R1 with actual B₂(p) spectra, R2 for `L = ξ`, R3 with scalar gauges) | ~21 |
| CIRCULAR | 5 (T6 T11 T12 T17 R4) | ~18 |
| PLAUSIBLY PROVABLE | 2 (`scaffold_Tm167`: proved; `ss_fixedPair_limit`/`hfixed`: sub-span, not provable at the pin) | 1 axiom + ~8 conditional theorems |

(R1–R3 carry two verdicts: RH-strength with free data, false with the actual arithmetic data. Counted under RH-STRENGTH,
listed again as secondary FALSE readings. T16 is a sub-span: its conclusions are prime-energy limits, not RH.)

## 2. Records

Legend: **DAG** = status in `dag/nodes.yaml`/`Theorems/` ("—" = not in the DAG). "SG" = `SharpGap` (thesis
`RHClose/PolyaSpectralGap.lean:34`): `∀ x > 1, ∀ f, IsWindow x f → (1/8)·variance f polyaMeasure ≤ polyaWeightedEnergy f`,
proved `SharpGap ↔ RH` (`sharpGap_iff_rh`, l.50), equal to `GoldenFamilyGap` (`GoldenEighth.lean:209`, the `1/8` is the
golden orbit phase `Tr²/(4q)`, `q = 2`). The thesis also records `λ_min = 1/8` exactly: SG is saturated, its extremiser is
inadmissible (PROOF-PATH.md, 2026-09-21, "Why domination always expires").

### Bank T — thesis (`thesis_rh/lean_rh_final/`)

**T1. Golden prime-wave Dirichlet/residual match (free scale).** RH-STRENGTH, *equivalent to RH*.
* `RHClose/InvoluteQToP.lean:719 rh_of_golden_prime_wave_dirichletMatch`; `:840 rh_of_golden_prime_wave_closure`;
  `:865 rh_of_golden_prime_wave_residualMatch`; `RHClose/ToothResolvedCarrier.lean:128 rh_of_golden_toothResolvedDirichletMatch`.
* Conclusion: `RiemannHypothesis.RiemannHypothesis` (via `goldenFamilyGap_iff_rh`).
* Open hypothesis: `(hmatch : GoldenPrimeWaveDirichletMatch G rung)`, def (l.703):
  `Function.Surjective rung ∧ Tendsto (fun k => G.levelPrime (rung k)) atTop atTop ∧ ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f →
  ∃ metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)), ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
  Tendsto (fun k => primePowerWaveEnergy (G.tower (rung k)) (metric k) (v k) - goldenPolyaLevelResidual G rung f k) atTop (nhds 0)`.
  `ResidualMatch`/`Closure` are the same with `primeWaveGram … (inner k) (v k) (c k)`; the tooth version with `u k`. Plus the
  structure `G : GoldenPrimeWaveFamily F` itself, which has no inhabitant anywhere (CURRENT_GOLDEN_DEPENDENCY_AUDIT).
* Reason: `primePowerWaveEnergy` is a nonnegative quadratic form in `v` (`primePowerWaveEnergy_nonneg`, l.289) and the
  residual converges to `energy − Var/8` (`goldenPolyaLevelResidual_tendsto`, proved). By `Span.free_scale_match_iff`
  (Lean), the existence of such `v` is *equivalent* to `energy − Var/8 ≥ 0`, i.e. SG (as soon as each rung's form is not
  identically zero; if it were, the match would force `energy = Var/8` for every window, false). The Hecke tower, the
  golden orbits, the Ward row sums contribute nothing to the content.
* DAG: —.

**T2. Banach contraction of the golden discrepancy.** RH-STRENGTH.
* `RHClose/BanachResidualClosure.lean:104 rh_of_golden_prime_wave_banachMatch`, `:162 …_fixedPointMatch`, `:223 …_ricciScalingMatch`.
* Open: `(hbanach : GoldenPrimeWaveBanachMatch G rung)`: the T1 data `∃ inner v c` plus
  `∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ k, |goldenPrimeWaveDiscrepancy … (k + 1)| ≤ κ * |goldenPrimeWaveDiscrepancy … k|`
  (fixed-point: `∃ K T, ContractingWith K T ∧ T 0 = 0 ∧ ∀ k, disc (k+1) = T (disc k)`; Ricci: `disc (k+1) = exp (−flowStep k) * disc k`, `δ ≤ flowStep k`).
* Reason: each implies T1's `ResidualMatch` (proved in the file), hence SG. The contraction is on a discrepancy whose
  vector is free; it adds a rate, not a reason. Same as rh-lean's `BanachWiden` (`κ = 0` admissible, Door 3 ledger).
* DAG: — (the rh-lean analogue `RH_Thesis_BanachWiden_*` is sealed as a conditional).

**T3. Window-lift estimates and tooth spectral floors (suppliers of T1).** RH-STRENGTH.
* `RHClose/GoldenDiagonalPencil.lean:370 rh_of_golden_windowLiftEstimates` (`hlift : GoldenWindowLiftEstimates G rung`);
  `RHClose/ToothResolvedCarrier.lean:338 rh_of_golden_toothResolvedWindowLiftEstimates`;
  `RHClose/GoldenPrimeToothWeight.lean:175 rh_of_golden_primeToothSpectralFloors` (hyps: `hsupport`, and two `Tendsto` fields
  `toothResolvedPrimeEnergy … → …`, `toothResolvedWeightedNormSq … → …` per window; quoted in `rh_terminals_2026-09-27.txt`).
* Reason: they produce `GoldenPrimeWaveDirichletMatch` (T1) by energy-matching and variance-norm limits with free lifts and
  scale; the module doc of `RHClose.lean` says "those two limits and the all-level arithmetic supplier remain hypotheses".
  Any hypothesis that implies T1 implies SG. Read at signature level (the shape is the T1 shape with the vector built
  from a lift).
* DAG: —.

**T4. Complete two-orientation second-moment limits.** FALSE.
* `RHClose/GoldenHorizonTraceClose.lean:153 riemannHypothesis_of_goldenHorizonSecondMomentLimits` (`L : GoldenHorizonSecondMomentLimits G rung`);
  `RHClose/AnthropicFLTTraceAdapter.lean:202 riemannHypothesis_of_anthropicFLTSecondMomentSupplier` (`A : SecondMomentSupplier G rung`,
  converted by `toGoldenHorizonSecondMomentLimits`).
* Open (structure fields, l.102): `orientationEnergy_tendsto : … Tendsto (fun k ↦ horizonOrientationEnergy (G.tower (rung k)) (metric k) (coefficient x f k)) atTop (nhds (polyaWeightedEnergy f))`
  and `coherentTrace_tendsto : … Tendsto (fun k ↦ coherentHorizonTraceSquare (G.tower (rung k)) (coefficient x f k)) atTop (nhds (variance f polyaMeasure))`.
* Refutation: the finite parallelogram gives `(1/2)·coherent ≤ orientation` at every rung, so the two limits force
  `StrongHalfGap : (1/2)·Var ≤ E` (Lean: `CanonicalHeckePacketTrace.lean:299 strongHalfGap_of_goldenHorizonSecondMomentLimits`,
  and `:325 no_goldenHorizonSecondMomentLimits_of_halfGap_counterexample`). `StrongHalfGap` is false: measured `E/Var = 0.125`
  (thesis receipt 369), `λ_min = 0.124–0.146` variationally (372–375), and SG is saturated at `1/8` (PROOF-PATH.md 2026-09-21,
  "`StrongHalfGap` is FALSE … So `GoldenHorizonSecondMomentLimits` has no supplier"). Numerical premise, Lean consequence.
* DAG: —.

**T5. Three-colour / octant / Krein / lattice / clipped / SS-carrier limit suppliers.** RH-STRENGTH.
* `RHClose/ThreeColorHalfClose.lean:168, :286`; `ThreeColorGoldenConstructor.lean:354 riemannHypothesis_of_goldenPackets`;
  `KreinThreeColorClose.lean:43 riemannHypothesis_of_quarterTrace_and_energy`, `:224 …_octantDoubleCopy`; `LatticeWindow.lean:120`;
  `OctantHeckeBridge.lean:136 riemannHypothesis_of_wardBornKrein`; `OctantRealization.lean:135`; `OctantPolyaLimits.lean:160`;
  `OctantVarianceProfile.lean:285`; `OctantEnergyProfile.lean:554`; `ClippedGlobalClose.lean:121, :131`; `SSCarrierClose.lean:25`.
* Open (representative, `ThreeColorHorizonLimits`, l.89): `fullColorMoment_tendsto : … Tendsto (fullColorMoment x f) atTop (nhds (variance f polyaMeasure))`,
  `firstColor_half : … firstColorMoment x f k = (1 / 2 : ℝ) * fullColorMoment x f k`,
  `secondColor_half : … coherentHorizonTraceSquare (G.tower (rung k)) (coefficient x f k) = (1 / 2 : ℝ) * firstColorMoment x f k`,
  `orientationEnergy_tendsto : … → nhds (polyaWeightedEnergy f)`. `ClippedCompleteWaveLimits` (l.38): free
  `coefficient : (x : ℝ) → (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (ℕ → ℝ)` with `clippedCoherentTrace … → positivePolyaCovariance f` and
  `clippedOrientationTrace … → polyaWeightedEnergy f`. `SSCarrierClose`: the same two limits on the stubbed tower.
* Reason: each is "a free coefficient map makes a Hecke second moment converge to a fixed multiple of Var and the
  orientation energy converge to E", plus a proved finite inequality whose constant times the multiple is exactly `1/8`;
  the conclusion is SG. In `ThreeColorHorizonLimits` the two colour moments are free sequences (`ℕ → ℝ`), so fields 1–3
  only say `coherent → Var/4`: the "colour halvings" are decorative. These hypotheses imply SG with no arithmetic input;
  the Hecke side is a positive form that the free coefficients steer. The octant/Krein/lattice variants differ only in
  which finite inequality (`1/16·double copy`, Born–Krein twist) supplies the `1/8`.
* DAG: —.

**T6. Octant strict gap.** CIRCULAR.
* `RHClose/OctantClose.lean:27 riemannHypothesis_of_octant_null_and_strictGap`; `OctantRealizationConverse.lean:478 riemannHypothesis_of_octantStrictGap`;
  `OctantTowerNull.lean:623 riemannHypothesis_of_octant_strictGap`.
* Open: `(hgap : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, IsWindow x f → variance f polyaMeasure = 0 ∨ (1 / 8 : ℝ) * variance f polyaMeasure < polyaWeightedEnergy f)`.
* Reason: `hgap` is SG with strict inequality, i.e. the conclusion (SG ↔ RH) assumed; the tower fields (`hnull`, `hHP`) are
  proved finite facts.
* DAG: —.

**T7. Sign of the finite residual on the actual supersingular tower.** RH-STRENGTH (and holed).
* `RHClose/SSCarrierSign.lean:21 rh_of_ss_residual_nonneg`.
* Open: `(hsign : ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, ∀ hf : IsWindow x f, ∀ᶠ R in atTop, ∀ᶠ k in atTop, 0 ≤ finiteResidual (towerSeq k) (metricSeq k) R f … (gamma k))`;
  hidden: `SupersingularTowerInput.lean` `tower`, `metric` (`sorry` defs) and `ss_fixedPair_limit` (`sorry`).
* Reason: `finiteResidual → cutoffResidual → weilForm (Φ·f)` (proved modulo the stub), so `hsign` says the finite
  approximants of the Weil form are eventually nonnegative: implies Weil positivity; conversely under RH `W(Φf) > 0` for
  every nonzero window, so the approximants are eventually positive. Equivalent to RH. This is the cleanest statement of
  the span on the real tower: Brandt traces supply the prime half; the sign is RH.
* DAG: —.

**T8. Brandt window transfer (Ramanujan at q = 2 + a free lift).** Sharp: RH-STRENGTH. Tolerant: FALSE.
* `RHClose/verification/September21SharpRamanujanTransfer.lean:74 riemannHypothesis_of_sharpBrandtWindowTransfer`;
  `RHClose/TolerantGlobalTransfer.lean:102 riemannHypothesis_of_tolerantBrandtWindowTransfer` (`T : TolerantBrandtWindowTransfer`, l.76).
* Open (sharp): `(lift : (k : ℕ) → (ℝ → ℝ) →ₗ[ℝ] (Fin (height k) → ℝ))`, `(cusp : ∀ k f, ∑ i, (lift k f) i / (metric k).weight i = 0)`,
  `(ramanujan : … |∑ i, ∑ j, (T 2 i j) * (v i * v j) / weight i| ≤ 2 * Real.sqrt 2 * eichlerNormSq (metric k) v)`,
  `(norm_retention : … ∃ K, ∀ k ≥ K, ((3 + 2 * Real.sqrt 2) / 8) * variance f polyaMeasure ≤ eichlerNormSq (metric k) (lift k f))`,
  `(energy_budget : … ∃ K, ∀ k ≥ K, waveLaplacianQuadratic (tower k) (metric k) (lift k f) 2 ≤ polyaWeightedEnergy f)`.
  Tolerant: the same with retention `(3 / 4 : ℝ)`.
* Reason (sharp): Ramanujan gives `(3 − 2√2)·N ≤ L` (`sharp_eichlerNormSq_le_two_laplacian`), and `(3−2√2)(3+2√2)/8 = 1/8`
  exactly: Ramanujan's constant cancels the retention constant and the two remaining fields are SG with a free
  intermediate vector (tower, metric, lift all free in the statement). Implies SG; Ramanujan is the only arithmetic fact
  used and it is used as a constant.
* Refutation (tolerant): the same chain gives `E ≥ (3/4)(3 − 2√2)·Var ≈ 0.1287·Var > Var/8` (Lean: `Span.tolerant_gap`,
  `Span.not_tolerant_of_window`). One admissible window with `E/Var < 0.1287` refutes it; the thesis measures `0.125`
  (receipt 369) and records SG saturated at `1/8`. Numerical premise, Lean consequence.
* DAG: —.

**T9. Petersson dominance.** RH-STRENGTH.
* `RHClose/verification/September21PeterssonTarget.lean:62 rh_of_peterssonDominance`.
* Open: `(htrace : ∀ m n, peterssonGram weight heckeCoeff m n = (if m = n then 1 else 0) + err m n)`, `(hsupp …)`,
  `(hdom : PeterssonDominance weight heckeCoeff err supp)`.
* Reason: the thesis's own verdict (PROOF-PATH.md 2026-09-21, route (2)): "`PeterssonDominance` is ≥ RH in strength — the
  majorant sits on the wrong side — and `→ PolyaGap` in the δ-limit". `htrace` is the (true, classical) Petersson/Eichler–Selberg
  shape; the dominance is the content.
* DAG: —.

**T10. Pólya–Ricci window transfer.** RH-STRENGTH, *equivalent to RH*.
* `RHClose/verification/September20PolyaRicciWindowBridge.lean:46 rh_of_ricci_window_transfer`.
* Open: `(mu : Measure ℝ) [IsProbabilityMeasure mu] {m : ℝ} (hm : 0 < m)`, `(hdom : polyaMeasure ≤ ENNReal.ofReal ((3 / 2 : ℝ) / m) • mu)`,
  `(hL2 …)`, `(hSelberg : ∀ {x f}, IsWindow x f → (3 / 16 : ℝ) * variance f mu ≤ m * polyaWeightedEnergy f)`.
* Reason: `mu := polyaMeasure`, `m := 3/2` satisfies `hdom` with equality and turns `hSelberg` into SG. The "Ricci/Selberg"
  measure is free; the hypothesis contains SG as an instance and is implied by it.
* DAG: —.

**T11. `EichlerSelbergHypothesis` family.** CIRCULAR.
* `ClassicalRH/KestenMcKay.lean:736` def; consumers (from `rh_terminals_2026-09-27.txt`): `RH.riemann_hypothesis_via_euler`,
  `ClassicalRH.classical_riemann_hypothesis`, `RH.Canonical.riemann_hypothesis`, `RH.riemann_hypothesis_retired`,
  `RH.TheProof.riemann_hypothesis`, `RH.riemann_hypothesis_of_domination`, `RH.weil_from_physics_content`,
  `RH.classical_rh_via_retirement`, `ClassicalRH.Routes.WeilProof.weil_positivity_holds`,
  `RH.ConfluenceClose.riemann_hypothesis_confluence_close(_classical)`, `RH.classical_riemann_hypothesis_of_retirement` (12).
* Open: `def EichlerSelbergHypothesis : Prop := ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s * riemannZeta (s - 1) ≠ 0`.
* Reason: `ζ(s−1) ≠ 0` there automatically (`Re(s−1) ∈ (−1/2, 0)` has no zeros), so this is `ζ ≠ 0` on `1/2 < Re s < 1`:
  RH verbatim. The file itself says it was quarantined from an axiom and "confirmed RH-equivalent" (2026-07-06).
* DAG: —.

**T12. σ-localisation transfer.** CIRCULAR.
* `ClassicalRH/SigmaTransfer.lean` `riemann_hypothesis_of_sigma_transfer`; def l.38:
  `SigmaLocalizationTransfer : Prop := (∀ β : ℝ, 3 < β → (β • D167R − B167R * D167R).PosDef) → ∀ s, 1/2 < s.re → s.re < 1 → riemannZeta s * riemannZeta (s − 1) ≠ 0`.
* Reason: the premise is a proved finite fact at 167 (`resolvent_pd_167_kernel`), so the Prop is T11 (RH). The sealed
  `sigma_localization` (rh-lean `RH_Thesis_SigmaLocalization_sigma_localization`) only says `L(σ₁, s) = ζ(s)ζ(s−1)`: ζ sits in
  the photon line; the level-167 PD fact is cuspidal.
* DAG: — (`sigma_localization` itself is sealed; the transfer is not).

**T13. Brandt tower witness scaffolds / tower-limit identity (axioms).** RH-STRENGTH (one exception, proved).
* `RiemannHypothesis/BrandtTowerWitness.lean:395 axiom scaffold_stable_tower_law`, `:452 axiom scaffold_stable_tower_law_deep`;
  `RiemannHypothesis/FiniteBornPositivity.lean:282 axiom scaffold_born_tower_transfer`; `RiemannHypothesis/Closed.lean:107 axiom tower_limit_identity_2026`;
  terminals `RH.BrandtTowerWitness.rh_of_scaffolds(_deep)`, `RH.FiniteBornPositivity.rh_of_born_scaffold`, `RH.Closed.riemann_hypothesis_closed*`.
* Open: `∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ bl : ℕ → BrandtLevel, (∀ N : ℕ, 0 ≤ Q5 (bl N) x g) ∧ Filter.Tendsto (fun N => Q5 (bl N) x g) Filter.atTop (nhds (weilForm x g))`
  (born: `bornWitness (bl N) g → weilForm x g`, `bornWitness ≥ 0` proved).
* Reason: each gives `TowerLimitIdentity x := ∀ g, IsWindow x g → ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧ Tendsto Q atTop (nhds (weilForm x g))`,
  which is `weilForm x g ≥ 0` (constant `Q`; thesis `towerLimitIdentity_iff_weil_nonneg`; `Span.free_scale_match_iff` with `Q k = id`).
  Free Brandt levels add nothing.
* **Exception:** `BrandtTowerWitness.lean:360 axiom scaffold_Tm167 : ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167`.
  PLAUSIBLY PROVABLE → **PROVED** (`Span.scaffold_Tm167`, constant family; `S2_167_isHermitian` ported). No RH content.
* DAG: —.

**T14. Real-rooted / Eichler-matrix approximation of Ξ.** RH-STRENGTH, *equivalent to RH*.
* `RHClose/SpectralDoor.lean:169 rh_of_eichlerApprox`; `RHClose/HankelTower.lean:305 rh_of_hankel_converges`.
* Open: `EichlerApprox Xi_line` (l.161): `∃ n _ _ (A : ∀ k, Matrix (n k) (n k) ℝ) (d : ∀ k, n k → ℝ) (c : ℕ → ℂ), (∀ k, c k ≠ 0) ∧ (∀ k i, 0 < d k i) ∧ (∀ k, A k * diagonal (d k) = diagonal (d k) * (A k)ᵀ) ∧ TendstoLocallyUniformly (fun k z => c k * ((A k).charpoly.map (algebraMap ℝ ℂ)).eval z) Xi_line atTop`.
* Reason: Hurwitz gives RH. Conversely under RH `Ξ` is a locally uniform limit of real-rooted polynomials (thesis
  `realRootedApprox_Xi_line_of_rh`), each the charpoly of a real diagonal matrix, which satisfies the Eichler relation with
  `d = 1`. The "Eichler/Brandt" structure is satisfiable by any real spectrum.
* DAG: —.

**T15. Level-form identities (TowerLimitIdentity shape).** RH-STRENGTH.
* `RiemannHypothesis/Phi4Scalar.lean` `rh_of_level_identity`, `rh_of_level_identity_zero_side`; `RiemannHypothesis/WidthInduction.lean` `rh_of_level_identity_width`.
* Open: `∀ x, 1 < x → ∀ g, IsWindow x g → ∃ bl, (∀ N, 0 ≤ levelForm (bl N) S x g) ∧ Tendsto (fun N => levelForm (bl N) S x g) atTop (nhds (weilForm x g))`
  (signature from `rh_terminals_2026-09-27.txt`).
* Reason: as T13 (free levels, nonnegative approximants of the Weil form).
* DAG: —.

**T16. Twisted / BrandtV prime-energy transfer (sub-span: conclusion is a prime-energy limit, not RH).**
* (a) `RHClose/TwistedVEdgeTrace.lean:111, :137, :304`, `TwistedHorizonResidual.lean:73`, `TwistedCuspSynthesis.lean:138`,
  `BrandtPeterssonEdgeError.lean:328`: hypothesis `(hE : ∀ k, EichlerTraceTower (S k))`, def `BrandtEichlerTrace.lean:102`
  (`∀ N, 0 < N → Nat.Coprime N p → trace (realHeckeMatrix S N) = ∑ s, if s^2 ≤ 4N then levelHurwitz p (4N − |s|^2) else 0`).
  **FALSE** for the genuine carrier: the file's own correction (2026-09-25) "gives 65/3 for p = 5, N = 19, whereas the rank-one
  Brandt Ward law forces trace 20" (omits the conductor-divisible local term). Conclusions (e.g.
  `twistedCuspEnergy … → fullWeightedPrimeEnergy f`) stand only conditionally.
* (b) `TwistedVFixedPairLimit.lean:43, :174, :218, :259, :302`, `TwistedHorizonFixedPairLimit.lean:31`, `SSCarrierFixedPairLimit.lean:23`:
  hypothesis `(hfixed : ∀ i j : ℕ × ℕ, i ∈ ValidTooth → j ∈ ValidTooth → Tendsto (fun k => vClassError (S k) i.1 j.1 i.2 j.2) atTop (nhds 0))`,
  instantiated on the stub as `SupersingularTowerInput.lean:77 ss_fixedPair_limit` (`sorry`). **PLAUSIBLY PROVABLE** (see §3).
* DAG: —.

**T17. `lean_2` Euler-limit transfer (axiom).** CIRCULAR; the claimed mechanism is false.
* `thesis_rh/lean_2/ClassicalRH/Axioms.lean:75 axiom euler_limit_transfer : PerLevelNonvanishing → ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0`,
  used by `classical_riemann_hypothesis` (l.105).
* Reason: `PerLevelNonvanishing` is proved in the same file (`perLevelNonvanishing_proved`), so the axiom is RH. Its
  docstring's mechanism (Serre equidistribution + dominated convergence carries Ihara nonvanishing to ζ) is the
  refuted one: the Brandt `T₂` spectra equidistribute to Kesten–McKay, an absolutely continuous measure that does not see
  ζ's zeros (Door 4 ledger, "Equidistribution points the wrong way").
* `lean_2/ClassicalRH/EichlerSelberg.lean:41 axiom eichler_selberg_trace` (∃ nonzero weight-2 form `φ` with `T_v φ = φ`): no RH
  conclusion; not a span hypothesis (its own note says the full formula has eigenvalue `N v + 1`, so "= φ" is suspect as
  stated). Not counted.
* DAG: —.

### Bank O — OpenAI bridge (`openai_bridge/lean/OAI/Bridge/`, `brandt_bridge/BrandtBridge/`)

**O1. Zero-free level towers (Hurwitz).** RH-STRENGTH, *equivalent to RH*.
* `PhotonSector.lean riemannHypothesis_of_photonTower (hzf : T.LocallyZeroFree)`; `PhotonRenorm.lean riemannHypothesis_of_renormalized`;
  `SymmetricLevels.lean:127 riemannHypothesis_of_symmetricLevels (T : SymmetricLevelTower)` (target `symmetricLevelTower_exists` is a `sorry`, l.133);
  `KappaRH.lean:296 riemannHypothesis_of_kappaOne (hκ : ∀ k, KappaOne P k)`; `RHTie.lean riemannHypothesis_of_zeroFree_levels`;
  `PhotonLightUp.lean riemannHypothesis_of_levels_zeroFree`, `…_of_narrow`; `Hurwitz.lean riemannHypothesis_of_zeroFree_limit`; brandt_bridge copies.
* Reason: a locally zero-free sequence converging to (a ζ-multiple) on `Re s > 1/2` is equivalent to ζ zero-free there
  (Hurwitz); under RH the constant tower meets every field. LIVE_PROOF §8 DECISION (2026-10-20, `HARD_LOOK`): the open targets
  `photonTower_exists`, `renormalizedTower_exists`, `symmetricLevelTower_exists`, … are "there exist approximants with
  property P, P on the limit = RH". `KappaOne` additionally: link 5 NEG (the level's Weil form has 2–4 negative squares).
* DAG: `RH_PhotonSector_riemannHypothesis_of_photonTower`, `RH_BrandtProbe…`: sealed conditional; `RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels`,
  `RH_PhotonRenorm_riemannHypothesis_of_renormalized`: statement stubs (`by sorry`, no solution).

**O2. Signal / window bounds at `x^{1/2+c+ω}`.** RH-STRENGTH (stronger than RH).
* `CMTower.lean:390 riemannHypothesis_of_window_bounds` (`hwin : ∀ η hp, ∀ ω > 0, ∃ B X, 0 < X ∧ ∀ x ≥ X, ∀ᶠ k in atTop, ‖towerSignal (tower η hp) k σ₀ c x‖ ≤ B * x ^ ((1 / 2 : ℝ) + c + ω)`);
  `CMLevels riemannHypothesis_of_levels`, `CMShift …_of_shifted_levels`, `HalfConnect …_of_towers`, `HilbertPolya …_of_lemmaA`
  (`LemmaA`, l.72: unit-bounded matrix coefficients of the evolution converge to `x^{1/2+c}`-normalised signal),
  `PhotonSignal …_of_eta0_signal/_photon_signal/_photon_complexTime`, `RHTie …_of_photonWall`, `PhotonWallBox …_of_boxes`,
  `PhotonLevelSignal …_of_photonLevels`, `TowerProbe …_of_photon_towerZeros`.
* Reason: square-root cancellation of OpenAI's twisted prime signal for every primitive Hecke character `η` of `ℚ(ω)`
  is GRH for that family (it contains `L(η₀) = ζ·L(χ₋₃)`); the tower `Tower.window` field makes the finite levels agree
  with `lCoeff η` coefficientwise, so the bound is a statement about the limit L-function.
* DAG: —.

**O3. Uniform box bounds for `1/R_k` (tails).** RH-STRENGTH.
* `LeeYangPrimes.lean:157 riemannHypothesis_of_tailSubordinate` (`TailSubordinate`, l.150: `∀ ω ∈ (0,1], ∃ M ≥ 0, ∀ k, ∃ Gt, DifferentiableOn ℂ Gt (box (1/2 + ω) 0 √(5 log N_k)) ∧ Gt (3 + iy) = (R_k (3 + iy))⁻¹ ∧ ‖Gt w‖ ≤ M exp(w.im²/2)`);
  `TailEventually.lean:220, riemannHypothesis_of_tailGolden`; `PhotonLevelsRH` ×4; `PhotonContinuation …_strip_only`; `TailOpenAI …_of_strip`; `LevelTower.lean:141 …_of_level_boxes`.
* Reason: an analytic, uniformly bounded inverse of the level functions on boxes reaching `Re s = 1/2 + ω` passes to the
  limit as zero-freeness of `L(η₀)` there (Hurwitz + Vitali): RH-strength. The golden ladder `φⁿ` heights only enumerate boxes.
* DAG: — (other `RH_LeeYangPrimes_*` lemmas are sealed; not the RH theorem).

**O4. OpenAI's chain at θ = ½ (probe / motive / photon split).** FALSE (hidden hypotheses).
* `MotiveHecke riemannHypothesis_of_photonSplitZero_half`, `rh_of_photonSplitZero_half`; `EulerHalf` ×2; `HalfRange.riemannHypothesis_of_range`;
  `HalfChainMotive.lean:95 riemannHypothesis_half_motive (hM : NoCommonZeroAt (1 / 2))`; `ForceHalf.lean:137 rh_of_probe_half (h : UniformCommonProbeAt (1 / 2) c)`;
  `HalfFill rh_of_probePair_half`; `MotiveEuler rh_of_probe_motive_half`; `ContractSpine rh_of_photonSplit_half`; `HalfChain riemannHypothesis_half` (no explicit hypothesis).
* Reason: every one runs through `Bridge/HalfChain`'s `sorry` leaves (14 code-level `sorry`, e.g. `HalfChain/Detector/EulerRegion.lean:16`,
  `PrincipalSlotEstimate.lean:68`). LIVE_PROOF §8 preamble: "the ½ chain's 18 remaining leaves are all refuted (17 in Lean,
  `HalfEulerWalls`/`MarginWalls`, the 18th by exact arithmetic)"; `EulerHalf.strict_clause_fails`; the method tops out at
  `θ* ≈ 0.8749571`. The explicit hypothesis of `riemannHypothesis_half_motive`,
  `NoCommonZeroAt θ := ∀ η primitive, ∀ s, θ < s.re → s.re ≤ 2/3 → LFunction η s = 0 → primL η (6 * s − 3) ≠ 0`, is a
  no-common-zero statement that may well be weaker than RH, but the implication from it to RH is not established (false
  leaves), and proving it needs zero locations of Hecke L-functions that no method supplies. Not a candidate.
  (`ProbeOnly.zeta_ne_zero_of_probe_bounds` concludes only a strip `θ > 2/3`; not RH, not counted.)
* DAG: —.

**O5. Ward–Grassmann boundedness.** RH-STRENGTH, equivalent.
* `Corner.lean riemannHypothesis_of_wardBounded (hb : WardBounded)`, `WardBounded := TauCeti.IsLocallyBoundedOn (fun n s => wardProduct n s) Uh`;
  `WardGrassmann riemannHypothesis_of_wardConvergence`.
* Reason: local boundedness of `∏_{p<n}(1 − p^{−s})·exp K_{log n}(s)` on `Re s > 1/2` is Euler-product convergence there
  (DeepRH door); LIVE_PROOF §8 2026-10-20/24: "`WardBounded` is RH-equivalent by its own docstring"; OAI_SURVEY §4.3.
* DAG: —.

**O6. Weil sectors as Eichler Grams / visible zeros by no negative plane.** RH-STRENGTH.
* `WeilParity riemannHypothesis_of_sectors (heven : EvenSectorPositive) (hodd : OddSectorPositive)`; `Discharged riemannHypothesis_of_sectors'`,
  `riemannHypothesis_of_eichlerGram_sectors'`; `PencilGaps riemannHypothesis_of_eichlerGram_sectors (hGe hGo : ∀ g, IsTest g → …Eichler Gram…)`;
  `VisibleZeros visible_on_line_of_noNegPlane_tower` (per-level).
* Reason: `EvenSectorPositive ↔ RH` (Door 2, `evenSectorPositive_iff_rh`); "the Weil form on a sector is an Eichler Gram of
  Brandt vectors" is LIVE_PROOF §7 Link 5, RH-strength, and numerically false at actual levels (link 5 NEG: inertia
  2–4 negative squares; `dual_remainder` NEG at p = 5003).
* DAG: `RH_WeilParity_riemannHypothesis_of_sectors`, `RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors`,
  `RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram`, `RH_PencilGaps_windowPositive_iff_exists_eichlerGram`, `RH_KreinLanger_windowPositive_of_eichlerRealisation`: sealed conditionals.

**O7. Photon payment / collective moment.** RH-STRENGTH.
* `PaymentPhoton.lean:61 rh_of_photon_payment` (`hW : weilForm x g = Q x (Φ x g) + c x * ‖photon (d x) (Φ x g)‖ ^ 2` with free `Φ, Q, d, c`, `Q` negative only on the line of `d`, `hpay : 0 ≤ Q x (d x) + c x`).
  Free representation of the Weil form as a "paid" form: given `W ≥ 0` take `Q = W`-valued on a line, `c = 0` (same mechanism as `Span.free_representation_iff`).
* `PhotonCollective.lean:466 riemannHypothesis_of_collective (h : ∀ x y, 0 < y → y < 1/2 → mellin (fun j => conn j (1 + 2xI)) y ≠ 0)`:
  equivalent to `L(η₀) = ζ·L(χ₋₃)` zero-free on the half plane (OAI_SURVEY: "stronger than RH for zeta").
* DAG: —.

### Bank R — this repository (`plans_2026-1*`, `Theorems/`)

**R1. Brandt zero trace / Casimir transfer (Door 4).** RH-STRENGTH (free data) / FALSE (actual Brandt spectra).
* `plans_2026-11-01/doors/door4/Door4.lean:519 rh_of_brandtZeroTrace (h : BrandtZeroTrace C₀)`, `:60 rh_of_casimirTransfer`; `paths/Casimir.lean:88`.
* Reason: Door 4 ledger: `CasimirTransfer ↔ RH` (`casimirTransfer_iff_rh`, Lean); `BrandtZeroTrace` with arbitrary Ramanujan spectra
  ↔ RH (`rh_of_brandtZeroTrace`, `hankelLimit_of_rh`); with `λ j` the photon-free spectrum of `B₂(p_j)` and uniform weights it is
  false: Serre equidistribution to the a.c. 2-adic Plancherel measure, never the atomic zero measure (both determinate).
* DAG: —.

**R2. Lee–Yang / Hecke-polynomial Euler stages.** RH-STRENGTH; FALSE for `L = ξ`.
* `plans_2026-10-31/leeyang_hurwitz/LeeYangHurwitz.lean:41 riemannHypothesis_of_leeYang_stages` (`ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p`,
  `hL`, `hL2 : L 2 ≠ 0`, `hLζ : … riemannZeta s = 0 → L s = 0`, `hconv : stages a → L` locally uniformly on `Re s > 1/2`).
* Reason: zero-free stages + Hurwitz make `L` zero-free, and `hLζ` transports that to ζ: the convergence carries RH.
  `RH_ConnectLeeYang_stages_not_tendsto_xi` (sealed) refutes it for `L = ξ`.
* DAG: `RH_LeeYangHurwitz_riemannHypothesis_of_leeYang_stages`: sealed conditional.

**R3. Coupled primon gas.** FALSE for scalar gauges; RH-STRENGTH with a free gauge.
* `doors/door3/Door3Gas.lean coupledPrimonLimit_core`, `rh_of_coupledPrimonLimit`; `ruelle/PrimonStages.lean:46 rh_of_primon_stages`.
* Reason: Door 3 ledger: `no_scalar_gauge`, `gauge_law_sharp` (Lean) and `rh_iff_coupledPrimonLimit` (take `c = ξ`).
* DAG: —.

**R4. Hilbert–Pólya tower.** CIRCULAR.
* `Theorems/Thm_RH_Shot_zeta_ne_zero_of_tower.lean`: `(hspec : ∀ s, riemannZeta s = 0 → 1/2 < s.re → ∃ k v, v ≠ 0 ∧ Tw.A k v = (s * (1 − s)) • v)`.
* Reason: an eigenvalue of a self-adjoint operator is real, and `s(1−s)` real with `Re s > 1/2` forces `s` real, which ζ
  excludes there; the hypothesis is the location of the zeros.
* DAG: sealed conditional.

**R5. Window representations with a golden contraction / photon double.** RH-STRENGTH, *equivalent to RH*.
* `Theorems/Thm_RH_Window_zeta_ne_zero_of_golden_fold.lean` (`hK : ‖K x v‖ ≤ φ⁻¹ * ‖v‖`, `hW : weilForm x g = ‖A x g‖ ^ 2 − ‖K x (A x g)‖ ^ 2`), `…_of_photon_double`.
* Reason: `Span.free_representation_iff` (Lean): such `A, K` exist iff `W ≥ 0`; `A` and `K` are free (not even linear).
* DAG: sealed conditionals.

**R6. Golden RH / golden Euler product.** RH-STRENGTH (stronger than RH).
* `Theorems/Thm_RH_Golden_goldenRH.lean` (`by sorry`, Conjecture), `Thm_RH_Shot_goldenRH_of_eulerProduct_converges.lean`.
* Reason: `goldenRH_iff`: RH plus GRH for `χ₅`; Euler-product convergence on `Re s > 1/2` is the DeepRH door.
* DAG: `RH_Golden_goldenRH` open statement; the implication sealed.

**R7. Banach approximants of `widen_core`.** RH-STRENGTH.
* `plans_2026-11-01/banach/BanachWiden.lean:94/105/120`, `doors/door3/Door3.lean:501 rh_of_gram_banach_approx`.
* Reason: Door 3 ledger: `κ = 0`, `Q = weilForm` is admissible; the contraction is RH.
* DAG: `RH_Thesis_BanachWiden_*`: sealed conditionals.

**R8. The Frobenius bank itself** (`connect_flt`, `ricci_brandt`, `ramanujan167`, `cmfrob`, `levelinv`, `golden5`, `flt167`,
`connect_groups`, `hasse`): no theorem with a ζ conclusion. Their own `CONNECTIONS.md` states the gap: "The bridge from these
finite Hecke matrices to `weilForm` is a trace-formula identity that is not in Lean" (`connect_flt/CONNECTIONS.md:124`);
"Nothing here touches zeta: Ramanujan at level 167 is the Ihara RH of one graph" (`ricci_brandt/CONNECTIONS.md:62`). Not counted.

## 3. PLAUSIBLY PROVABLE items

1. **`scaffold_Tm167`** (T13). Smaller than RH: a finite existence statement at one level. **PROVED** in `Span.lean` by the
   constant family `fun _ => S2_167` and a port of `S2_167_isHermitian` onto the sealed `B167`, `eichlerWeights`,
   `B167_eichler_relation`. It removes one thesis axiom; it moves nothing toward RH (the axiom's own docstring: "asserts
   EXISTENCE only, carrying no numeric content beyond `m = 2`").
2. **Fixed-tooth class-error limit on the actual supersingular tower** (T16b): `ss_fixedPair_limit :
   ∀ i j : ℕ × ℕ, i ∈ ValidTooth → j ∈ ValidTooth → Tendsto (fun k => vClassError (towerSeq k) i.1 j.1 i.2 j.2) atTop (nhds 0)`.
   Smaller than RH: for fixed Hecke indices the Eichler–Selberg trace of a Brandt product is the mass term `~ (p−1)/12` plus
   class-number terms `H(4N − s²)` independent of `p` (once `p` is large and the conductor-divisible correction of T16a is
   included), so the normalised error is `O(1/p)`. Classical, no zero information. **Not attempted**: its subject `tower q`
   is a `sorry` definition at the pin (the construction is `lean_flt_base/FLTBase/SSCarrier.lean`, FLT, Lean v4.33.0, compile
   unfinished per its header), and the corrected trace formula (with the conductor term) is in no corpus. Even proved, it
   yields only the prime-energy limit; RH would still need T7's sign.

Considered and rejected as candidates: `NoCommonZeroAt (1/2)` (O4; small but unprovable and its route is false); Door 2's
`photonFree_two_three` and the ghost's `negExists_level` (finite and true, but Weil-side, no Hecke data; already in their ledgers);
Door 4's Hankel converse (true, but it is an RH-equivalence, not a span).

## 4. What `Span.lean` proves (scratch `lean_verify`, Lean v4.33.1 / Mathlib `0df444a`)

```
RH.Span.scaffold_Tm167           : [propext, Classical.choice, Quot.sound]
RH.Span.free_scale_match_iff     : [propext, Classical.choice, Quot.sound]
RH.Span.free_representation_iff  : [propext, Classical.choice, Quot.sound]
RH.Span.tolerant_gap             : [propext, Classical.choice, Quot.sound]
RH.Span.not_tolerant_of_window   : [propext, Classical.choice, Quot.sound]
```
File diagnostics: 0 errors, 0 warnings. Imports: `Mathlib`, `Vendor.Nov01.RicciBrandt.BrandtData`, `Definitions.Def_RH_Thesis_DelignePSD167`.

## 5. The single most promising span candidate

None of the RH-reaching hypotheses is a candidate. The closest thing to a non-circular span is the pair on the actual
supersingular tower (T7 + T16b): the arithmetic half `ss_fixedPair_limit` (above, classical, unprovable here only for lack
of the FLT tower at the pin) and the analytic half, which is exactly RH:

```lean
-- RHClose/SSCarrierSign.lean:21, the remaining statement once ss_fixedPair_limit is supplied
∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, ∀ hf : IsWindow x f, ∀ᶠ R in atTop, ∀ᶠ k in atTop,
  0 ≤ finiteResidual (towerSeq k) (metricSeq k) R f hf.smooth.continuous
        (RiemannHypothesis.PairGramExpansion.isWindow_hasCompactSupport hf) (gamma k)
```
It is RH-strength (equivalent: finite approximants of `weilForm (Φ·f)` eventually ≥ 0). So the span, as built, transports
the prime comb from Brandt traces faithfully and leaves the sign untouched. That matches the known obstruction: ζ is in the
photon/Eisenstein line (`σ₁ ↔ ζ(s)ζ(s−1)`), Ramanujan controls the cusp, and the cusp spectra equidistribute to Kesten–McKay.

## 6. Method notes
* Not every grouped theorem was opened; records say "signature level" where the verdict rests on the signature plus the
  module doc. Hypothesis quotes are from the source text (`:=` stripped), whitespace collapsed.
* The two FALSE verdicts T4 and T8-tolerant rest on the thesis's numerical receipts (369, 372–375) for `E/Var`; the Lean
  part is the implication to the too-strong gap.
* Nothing was committed; nothing outside this folder was written.
