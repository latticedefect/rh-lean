# Where phase_independence connects in the record

Tom, 2026-12-13: "look through the dag and th eintake and see where this work is impactful to be connected". Then "Wire tested
joins": the tested joins of §1–§3 are now in `PhaseJoins.lean` (built by `build.sh`, standard axioms); the scratch files remain as
the quick tests that preceded it.

This is a reading of the record against the results of this folder (`PhaseIndependence`, `PrimeTouch`, `GoldenWick`): the
prime touches, the golden touch and its Wick partner `θ₅`, the Hecke angles `λ = 2√q cos θ` with `e^{iθ} ∈ ℚ̄`,
`relation_iff_multiplicative`, and the doors from OpenAI's statements. Each join below names the record's Lean statement
(file:line, read), what this folder supplies, and its state: **tested** (a quick test in `scratch/` compiles on our pin with
`[propext, Classical.choice, Quot.sound]`), **node** (a named piece still to write), or **cited**. Quick tests are
`scratch/joins_try.lean` (`.out`), `scratch/finite_frobenius_try.lean` (`.out`) and `scratch/delta_angles_try.py` (`.out`,
Sage). For them `build.sh`'s scratch directory also holds `CrossThread`, `GoldenResidue` and `PrimeDimensions`, compiled from
their own folders, which were not edited; `Vendor.Whole.Nov16.LightCone`,
`Theorems.Thm_RH_Thesis_GraphCasimir_casimir_im_eq_zero_iff` and `Definitions.Def_RH_Golden_Chi5` were built with `lake build`.
The Lean quick tests `scratch/joins_try.lean` and `scratch/finite_frobenius_try.lean` are removed (no Lean under `scratch/`); they
are in git history at `4f9c1e2d5`, their `.out` files stay, and what they tested is wired in `PhaseJoins.lean`.

Ordered by what each join exposes, structure first.

## 1. The golden touch is the regulator of `ℚ(√5)`; the class number formula splits circle from hyperbola

Record:
- `RH.KerrComplexTime.golden_touch` (`Vendor/Whole/Nov07/KerrComplexTime.lean:570`): the golden Kerr hole's touch is `log φ`.
- `RH.GoldenResidue.regulator_K` (`plans_2026-11-08/golden_residue/GoldenResidue.lean:508`): `Units.regulator K = log φ`;
  `residue` (`:517`): `Res_{s=1} ζ_{ℚ(√5)} = 2 log φ/√5`; `LFunction_chi5_one` (`:1175`): `L(1, χ₅) = 2 log φ/√5`.
- `RH.GoldenRungs.unit_rungs` (`plans_2026-11-20/golden_rungs/GoldenRungs.lean:95`): a unit moves the real sheets by `k` rungs
  of `log φ`, the regulator; `YangMills.GoldenTree.golden_gap_eq_regulator`, `golden_residue_eq_dedekind`
  (`plans_2026-11-17/ym_gap_newer/GoldenArithmetic.lean:30, 39`); the same two as fields in
  `plans_2026-11-20/kerr_of_rh/KerrMechanism.lean:445, 451`; ym_gap's `BisectorWick.dvd_four_iff` (the gaps `m₂, m₃, m₅` are
  regulators of `ℚ(√2), ℚ(√3), ℚ(√5)`); `RH.NFGolden.heckeFE_golden` (`plans_2026-12-13/nf_explicit/NFGolden.lean`).

Tested (`scratch/joins_try.lean`):
- `golden_touch_eq_regulator` (unconditional): for `M > 0`, the golden Kerr touch `½ log(r₊/r₋)` equals
  `NumberField.Units.regulator K`.
- `golden_regulator_pi` (door, `OAILogIndependence`): the regulator of `ℚ(√5)` and `π` are algebraically independent over `ℚ`.
- `golden_residue_pi` (door, `OAILogIndependence`): `Res_{s=1} ζ_{ℚ(√5)}` (`= L(1, χ₅)`) and `π` are algebraically independent
  over `ℚ`.

What it exposes: in the class number formula the residue of a real quadratic field is `2h·R/√D`. Here `R` is the log of a
fundamental unit, a hyperbolic angle and the Kerr touch of its rung. The residue of an imaginary quadratic field is `2πh/(w√|D|)`,
a circle quantity. Under the door the golden residue and `π` are algebraically free. The photon/matter split of the touch
picture is the real/imaginary split of the quadratic fields. Classical (cited): Baker's theorem makes `L(1, χ)` transcendental for
every nonprincipal `χ`, unconditionally.

Wired: `PhaseJoins.lean` (`golden_touch_eq_regulator`, `golden_regulator_pi_of_logIndependence`,
`golden_residue_pi_of_logIndependence`). Node: extend to `ℚ(√2), ℚ(√3)` (ym_gap's `case_two`, `case_three`) when their regulators are in Lean.

## 2. `ζ` is not one Frobenius, nor finitely many: the number-field side of the dictionary

Record:
- `RH.GeometricClock.no_single_frobenius` (`plans_2026-11-21/geometric_clock/GeometricClock.lean:155`): no length `c` with
  `log p = c·n_p` for every prime; "where the geometry stops for `ζ`".
- `RH.PrimeDimensions.log_primes_independent`, `line_never_closes` (`plans_2026-11-21/prime_dimensions/`).
- `RH.UnifiedPole.dictionary` (`plans_2026-12-13/twin_gold_fqt/UnifiedPole.lean`): `(q^s)^ρ = (q^ρ)^s`, one statement in the
  function-field coordinate (one `q`) and the number-field coordinate.
- `RH.TouchStep.frequency_eq_touch`: `log n = 2·touch(n + 1)`, the prime sum's frequencies are twice the touches.

Tested (`scratch/finite_frobenius_try.lean`), wired in `PhaseJoins.lean` with `no_single_frobenius_of_no_finite` (the record's
statement recovered), unconditional: `no_finite_frobenius`: no finite family of lengths
`c₁, …, c_k` has every `log p` in `ℤc₁ + … + ℤc_k`. It uses `log_primes_linearIndependent` (this folder's `PrimeTouch`), a
finite-dimensional span and the infinitude of primes. It contains `no_single_frobenius`.

Doors already in this folder: `piPrimeLogs_of_logIndependence`, `prime_touches_of_logIndependence`. Under OpenAI's logarithm
statement the prime touches are algebraically free of `π` and of each other.

What it exposes: over `F_q` every norm is a power of `q`, so one Frobenius and one touch `½ log q` carry all of the zeta function.
Over `ℚ` the lengths `log p` span an infinite-rank `ℚ`-space: one independent direction per prime, the torus of
`PrimeDimensions`. Under the door they are also algebraically independent with `π`. This is the exact point where the
function-field coordinate of `UnifiedPole` has no single `q` on the number-field side.

## 3. The exponent ladder of a never-closing twist: positive deficit at every rung

Record:
- `RH.ExponentEveryLevel.rung_angle`, `dk_cos` (`plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean:80, 85`): for
  `λ² ≤ 4q` the rung `x` is `2q^{x/2} cos(xθ)` and its deficit is `4qˣ − rung² = 4qˣ sin²(xθ)`; the same angle in
  `RH.IcosianTower.rung_angle` (`plans_2026-11-21/icosian_tower/IcosianTower.lean:248`).
- `RH.CrossThread.never_aligned` (`plans_2026-11-21/cross_thread/CrossThread.lean:120`): `Irrational (θ/π)` gives
  `sin(kθ) ≠ 0` for `k ≥ 1`; `aligned_iff_dvd`, `cycle_iff_aligned`; `RH.TowerCycle.tower_cycle` (rational twists `π/(2·5ⁿ)`
  that do line up).

Tested (`scratch/joins_try.lean`), wired in `PhaseJoins.lean`, unconditional:
- `theta5_never_aligned`: `sin(kθ₅) ≠ 0` for `k ≥ 1`. This is `never_aligned` with its hypothesis discharged by
  `theta5_div_pi_irrational`.
- `theta5_rung_deficit_pos`: `4·5ˣ − (2√5ˣ cos(xθ₅))² > 0` for `x ≥ 1`, and `two_sqrt_five_cos_theta5` (`2√5 cos θ₅ = 2`).
  Through `dk_cos (√5) θ₅ x` this is the rung deficit `4·5ˣ − dk 2 5 x² > 0` of `λ = 2` at `q = 5`. That last rewrite was read,
  not compiled: `ExponentEveryLevel` imports the FLT tree. In integers: `dk 2 5 x = (1 + 2i)ˣ + (1 − 2i)ˣ`, and the deficit is
  `(2 Im (1 + 2i)ˣ)²`.

What it exposes: a ladder closes at rung `x` exactly when its twist lines up (`aligned_iff_dvd`). The golden Wick angle never
lines up, so its ladder has a strictly positive deficit at every rung, unconditionally. The same holds for the five
golden-matter angles of the receipt and for `Δ`'s angles (§4) once their irrationality over `π` is in Lean.

## 4. The holonomy door on the record's Frobenius = Hecke objects

Record:
- `RH.GeometricClock.ramanujan_on_circle` (`GeometricClock.lean:72`): `λ² ≤ 4ℓ` puts the Satake roots `satA, satB` on
  `|z| = √ℓ`.
- `RH.HeckeTouch.cusp_real_angle` (`plans_2026-11-22/hecke_touch/HeckeTouch.lean:90`): a photon-free eigenvalue of a
  `HalfStepFamily` under Ramanujan is `2√q cos θ`; `RH.FLTRamanujan.Levels.ramanujan_every_level` supplies Ramanujan at every
  prime level.
- `RH.GluedGenus.GlobalHolonomy` (`plans_2026-12-12/glued_genus/GluedGenus.lean:129`), `RH.Rank16Holonomy.DeligneDelta`,
  `CLSpectrum` (`plans_2026-12-13/rank16_holonomy/Rank16Defs.lean:62, 69`): the rank-16 holonomy is `ρ_Δ ⊗ (1 ⊕ ε ⊕ ε² ⊕ ε³)`
  plus powers of the cyclotomic `ε`.

This folder supplies `exp_angle_mem_qbar` (`λ, q` algebraic ⇒ `e^{iθ} = satA/√ℓ ∈ ℚ̄`), `holonomy_of_logIndependence` and
`relation_iff_multiplicative`.

Tested (`scratch/delta_angles_try.py`, Sage, exact): for Ramanujan's `Δ` at every prime `p < 100`, `e^{2iθ_p} = α_p/ᾱ_p` is not a
root of unity. Its valuations at the two primes above `p` are `±11` at the ordinary primes and `±5, ±7, ±9, ±9` at `p = 2, 3, 5, 7`
(`p | τ(p)`). The supports are disjoint, so `π` and `θ_p` (`p < 100`) are `ℚ`-linearly independent, which is the input of the
holonomy door. The same check for the five golden-matter angles is the receipt `2026-12-13_phase_independence_lindep`.

What it exposes: the cyclotomic part `εᵏ` of the genus holonomy has eigenvalues `pᵏ`, boosts with no angle (photon). The cusp
part `ρ_Δ` has eigenvalues on the circle `|z| = p^{11/2}`, twists (matter). Under the door the matter angles of `Δ` and `π`
satisfy no polynomial relation. The pattern in the valuations has a reason. `α_p ᾱ_p = p^{11}` with `11` odd, so at a split `p`
the two valuations cannot be equal, and an inert `p` is impossible (a ramified `p` would need its own check; none occurs below
100).

Nodes:
- (a) Eigenvalues of integer Hecke or Brandt matrices are algebraic: roots of a monic integer characteristic polynomial, from
  `HalfStepFamily.count`. Then `cusp_real_angle` feeds `exp_angle_mem_qbar` on every level.
- (b) Wired (Tom: "Wire the valuation lemma for Delta's angles"): `AngleValuation.lean` proves
  `heckeAngles_linearIndependent` for any finite family of Hecke values `tⱼ` at distinct prime powers `pⱼ^{mⱼ}` with
  `pⱼ^{mⱼ} ∤ tⱼ²`, by embedding into `PadicAlgCl pⱼ` and comparing the norms of the Satake roots (no ideal theory);
  `golden_matter_linearIndependent` is the receipt's check in Lean. `DeltaAngles.lean` applies it to `Δ` with the record's
  `RH.Rank16Holonomy.tau`: `deltaAngles_lt_twenty_linearIndependent` (`π, θ₂, …, θ₁₉`, unconditional) and the door
  `deltaAngles_lt_twenty_of_logIndependence`; `deltaAngles_linearIndependent_of` for any finite set of primes, given Ramanujan's
  bound (Deligne) and `p⁶ ∤ τ(p)` there.

## 5. The same door on the function-field side: Frobenius angles of every curve over `F_q`

Record:
- `RH.FFAllCurves.lightCone` (`plans_2026-12-12/von_koch/FFAllCurves.lean:28`): for every curve over `F_q`, unconditionally,
  the Lefschetz eigenvalues satisfy `‖α‖ = √q`.
- `RH.FFVonKoch.LefschetzMS` (`FFVonKoch.lean:457`): `card = 2g`, product `q^g`, and `N_m = q^m + 1 − Σ αᵐ`.

What it would give: the power sums `Σ αᵐ = q^m + 1 − N_m` are integers. By Newton's identities the polynomial `Π(X − α)` has
rational coefficients, so every `α` is algebraic, and `e^{iθ} = α/√q ∈ ℚ̄`. Then `holonomy_of_logIndependence` applies to the
angles of any curve, and `relation_iff_multiplicative` is the angle-rank dictionary of abelian varieties over finite fields:
linear relations among the angles are multiplicative relations among the `α/√q` (Zarhin; Dupuy–Kedlaya–Roe–Vincent's "angle
rank", cited). The contrast with §4 is structural. All `α` of one curve lie above the same `p`, so valuations do not separate
them; the angle rank can drop, and a supersingular curve has angles in `πℚ` (closed twists).

Node: algebraicity of the `LefschetzMS` eigenvalues (Newton's identities over `ℚ`), then the door. Not tested.

## 6. The golden spiral against the prime rungs

Record: `RH.SpiralTime` (`plans_2026-11-21/spiral_time/SpiralTime.lean`: golden spiral time, half steps of rate `log φ/2`
against `log x/log 2`); `RH.FifthsCircle.golden_returns`, `golden_return_gap`; `RH.HawkingRungs.golden_pair`,
`compressed_golden`; `RH.HorizonWindow`'s golden rungs (horizon speed `1/φ`); `RH.Bootstrap.Midpoint.golden_touch_dual`,
`golden_rung_root_five` (`plans_2026-11-16/modular_bootstrap/Midpoint.lean:337, 315`).

What it would give: `log φ` and all `log p` are `ℚ`-linearly independent, unconditionally. A relation would make a power of `φ`
rational, and `φᵃ = (L_a + F_a√5)/2` with `F_a ≠ 0` for `a ≠ 0`. Under the door the golden touch, the prime touches and `π`
are then one algebraically independent family: the golden spiral never synchronises with the prime rungs or with the circle.
Hurwitz's constant is `√5 = 2cosh(log φ)` (`euler_bridge`), and `golden_returns` is its extremal case (cited in `NOTES.md`).

Node: the linear-independence lemma and the combined door (Mathlib plus `PrimeTouch`). Not tested.

## 7. Photon and matter in one family

The prime touches are real (`PrimeTouch`). The matter angles `iθⱼ` and `iπ` are imaginary. A `ℚ`-linear relation splits into a
real relation, impossible by `log_primes_linearIndependent`, and an imaginary one, excluded by the holonomy hypothesis. So
under `OAILogIndependence`, `{touch(p + 1)} ∪ {θⱼ} ∪ {π}` is one algebraically independent family, given only the angles'
independence over `π`.

Node: the combined door (about 60 lines from what is here). Not tested.

## Not covered by these statements

- Zeros of `ζ` or of any `L`-function, Weil positivity on windows, `widen_core_ge_three`, `RH.ErgoBand.imAngle`. Transcendence
  of the phases says nothing about where zeros are.
- The Kerr phase `Γ(¼ + it/2)` and `RH.HawkingRungs.gamma_planck` (`|Γ(iy)|² = π/(y sinh πy)`): Schanuel and OpenAI's logarithm
  statement are about `exp`, not `Γ`; that `π` and `Γ(¼)` are algebraically independent is Chudnovsky (1976), cited. The
  archimedean side of the explicit formula (`Γ′/Γ`) likewise.

## How the search was done, and what was not read

- `dag/graph.jsonl` and `dag/intake_graph.jsonl` (both generated 2026-12-12 16:34) were scanned field by field (`hyps`,
  `concl`) for linear independence, irrationality, transcendence, the golden ratio, `arccos`/`arcsin`/`arctan`, angles over `π`,
  log ratios, density/Kronecker/equidistribution, roots of unity, and `exp(… I)`. The direct hits were `CrossThread.never_aligned`
  (an `Irrational (θ/π)` hypothesis), `FifthsCircle.log_three_div_log_two_irrational`, `GoldenResidue` (a `LinearIndependent ℤ`
  conclusion), `SpiralTime.turned_nonneg`, `TowerCycle`/`CrossThread` (`orderOf`) and `LeeYangOpening.unitRootProd_eq_zero_iff`
  (zeros at `e^{iφⱼ}`, seen, not examined).
- `dag/STATE.md` was searched for irrational, independent, never closes, Kronecker, equidistribution, dense, twist, holonomy,
  Sato–Tate, Satake, transcendence, phase, angle, torus and golden. Lines 116–125, 143–150, 226–236, 352 and 411–416 were read.
- `dag/ROUTES.md` (generated 2026-12-12) names none of the theorems joined here; all of them are intake.
- The Dec 12–13 intake (glued_genus, openai_erh, von_koch, nf_explicit, rank16_holonomy, twin_gold_fqt) is newer than the
  graphs. It was searched by grep and by reading module docstrings.
- Not read: `dag/ROUTES.md` beyond that grep; `LIVE_PROOF.md`; `Vendor/FLT`, `Vendor/P2M`; `brandt_bridge/BrandtTower.lean`'s
  Chebyshev `U` bounds (a possible prime-power Hecke join: `a(pᵏ) ∝ sin((k + 1)θ)/sin θ`, so a never-aligned angle would give
  `a(pᵏ) ≠ 0` for every `k`); `LeeYangOpening`; the rank16_holonomy files beyond their definitions; openai_erh beyond its folder
  names.
