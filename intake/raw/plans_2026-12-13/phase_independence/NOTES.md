# phase_independence — OpenAI's transcendence statements read on the touch, the golden twist, `φ^e` and the Hecke angles

Tom, 2026-12-13 (relayed by the session that started this one): "launch a new agent to do this.. give very good instructions
make sure in rh-lean", then "what if it is phi that connects them phi^e using the old diophantine work and euler's identities".

Build: `sh intake/raw/plans_2026-12-13/phase_independence/build.sh` (repository root, about 10 minutes, every `lean` capped at
`-M 10000 -j 2`; the header of `build.sh` lists the lake modules it needs). It compiles three intake modules read from their
folders (`RH.GoldenResidue`, `RH.GluedGenus`, and `Rank16Defs` of `RH.Rank16Holonomy`; `RH.PrimeDimensions`, `RH.GeometricClock`
and `RH.CrossThread` are built by `lake` in the tree) and this folder's `OAIStatements`, `PhaseIndependence`, `PrimeTouch`, `GoldenWick`, `PhaseJoins`,
`AngleValuation`, `DeltaAngles` and `ShtukaWire` into `.lake/phase_independence_scratch/` (with the shtuka chain ShtukaWire
imports, listed in the header of `build.sh`), then prints `#print axioms` for every theorem (`axioms.out`). Outputs: `*.out`.
128 theorems (98 without `ShtukaWire`), 0 `sorry`; 122 on `[propext, Classical.choice, Quot.sound]` and the six `τ(p)` values
(`tau_five` … `tau_nineteen`, `decide +kernel`) on `[propext]` alone.

On the intake map since 2026-12-13 (Tom: "make sure its wired and intergrated into the theoroms and dag"): the seven modules
are rows of `scripts/intake_modules.tsv` (`OAIStatements`, `PhaseIndependence` added by the glued_genus session; `PrimeTouch`,
`GoldenWick`, `PhaseJoins`, `AngleValuation`, `DeltaAngles`), compiled into `.lake/intake_build/` and read by
`scripts/intake_graph.py graph` into `dag/intake_graph.jsonl` (98 rows, with edges to `RH.CrossThread.never_aligned`,
`RH.GoldenResidue.regulator_K`, `RH.PrimeDimensions.log_primes_independent`, …); `dag/viewer/index.html` regenerated (area
"Zeta and xi, analytic"); `dag/STATE.md` §5 has the folder's row, and its §1 lines on `no_single_frobenius` and on the
prime-dimension torus are extended in place. `Joins.lean` was renamed `PhaseJoins.lean` for this (the module name `Joins` is
`plans_2026-11-07/brandt_joins`'s).

`PrimeTouch` and `PhaseJoins` import `RH.PrimeDimensions`, `RH.CrossThread` and `RH.GeometricClock` from the tree since 2026-12-13
(`Vendor/Whole/Nov21/`, moved raw under CLAUDE.md "The loop"). This folder's other files move into
`Vendor/Whole/Dec13/PhaseIndependence/` when unit 64 lands: it files `OAIStatements` and `PhaseIndependence` (and
`Rank16Defs`, which `DeltaAngles` imports), and the moved files will import those from the unit's modules.

## OpenAI's statements (the hypotheses)

From github.com/openai/math at `0a7d702ba75db81ba09de7600adeefcd637588c1` (2026-12-12T17:28:30Z, Apache-2.0; their pin
`leanprover/lean4:v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`; ours v4.33.1 / `0df444a`). Fetched with
`gh api repos/openai/math/contents/<path>` and read before copying. The files are comparator challenge statements (each body
is `sorry`); OpenAI reports proofs of them elsewhere in that repository. Nobody has independently built those proofs; they are
not ported here (different pin, a cone of about 6,000 modules). Checking them is a separate build of their repository at
their pin, outside this repository, and needs Tom's yes.

| `OAIStatements.lean` | their theorem | file | sha256 |
|---|---|---|---|
| `OAILogIndependence.{u}` | `OAI.NumberTheory.Transcendence.MixedTate.algebraicIndependent_logarithms` | `lean/ComparatorChallenges/ComplexLogarithms.lean` | `833b5198…a50e` |
| `OAIPiPrimeLogs` | `…MixedTate.algebraicIndependent_pi_primeLogs` | same file | same |
| `OAIEPi` | `OAI.NumberTheory.Transcendence.Exponential.algebraicIndependent_e_pi` | `lean/ComparatorChallenges/AlgebraicIndependenceEPi.lean` | `55b65695…ab53` |
| `OAISchanuel` | `OAI.NumberTheory.Transcendence.schanuel` | `lean/ComparatorChallenges/Schanuel.lean` | `8c13d781…4be3` |

Each `Prop` has the theorem's binders and body verbatim (with their `attribute [-instance] instCommCStarAlgebraComplex` and
`local notation "ℚ̄" => algebraicClosure ℚ ℂ` for the first two, `local notation "e" => exp 1` under `open Real` for the third,
`open IntermediateField` for the fourth). All four elaborate on our pin.

## Unconditional (Mathlib and the record only)

| theorem | says | axioms |
|---|---|---|
| `algebraicIndependent_subst` | an injective substitution `Xᵢ ↦ σ(Xᵢ)` keeps algebraic independence | std |
| `algebraicIndependent_mul_const` | nonzero scalings of the members keep it (any base field) | std |
| `qbar_of_rat`, `rat_of_qbar` | over `ℚ` iff over `ℚ̄` (complex numbers) | std |
| `algebraicIndependent_rat_mul` | over `ℚ`, scaling by nonzero algebraic numbers keeps it (moves `iπ` to `π`) | std |
| `algebraicIndependent_real_of_complex`, `transcendental_ofReal_iff` | real numbers vs their complex images | std |
| `algebraicIndependent_of_le_trdeg` | `x ⊆ ℚ(T)`, every `t ∈ T` in `ℚ[x]` or algebraic, `trdeg ℚ(T) ≥ |x|` ⇒ `x` algebraically independent (the Schanuel bookkeeping; Mathlib's `isTranscendenceBasis_of_le_trdeg_of_finite`) | std |
| `isAlgebraic_of_quadratic`, `isAlgebraic_goldenRatio`, `I_mem_qbar`, `negI_ne_zero`, `coe_negI` | algebraic numbers used below | std |
| `goldenRatio_eq_two_cos`, `exp_pi_div_five_pow_ten`, `log_goldenRatio_pos`, `exp_log_goldenRatio_complex` | `φ = 2cos(π/5)`, `(e^{iπ/5})¹⁰ = 1`, `log φ > 0`, `e^{log φ} = φ` | std |
| `euler_bridge` | `φ = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5}`, `sinh(log φ) = ½`, `cosh(log φ) = √5/2`, `e^{log φ} = φ`, `e^{iπ} = −1`, `(e^{iπ/5})¹⁰ = 1`, `φ` and `e^{iπ/5}` algebraic | std |
| `golden_kerr_touch_sinh` | the golden Kerr hole's touch (`RH.KerrComplexTime.golden_touch`: `½ log(r₊/r₋) = log φ`, `M > 0`, `a = 2M/√5`) has `sinh = ½`, `cosh = √5/2` | std |
| `real_add_imag_eq_zero`, `golden_twist_linearIndependent` | `log φ`, `iπ/5` are `ℚ`-linearly independent | std |
| `algebraicIndependent_add_pair` | `x, y` independent ⇒ `x + y, y` independent | std |
| `exp_angle_quadratic` | `e^{iθ}` is a root of `z² − 2cos θ · z + 1` | std |
| `exp_angle_mem_qbar` | `λ = 2√q cos θ`, `q > 0`, `λ, q` algebraic ⇒ `e^{iθ} ∈ ℚ̄` | std |
| `heckeAngle_spec` | integer `a`, `q > 0`, `a² ≤ 4q`: `a = 2√q cos θ` at `θ = arccos(a/(2√q))` and `e^{iθ} ∈ ℚ̄` | std |
| `golden_matter_angles` | the five golden-twist eigenvalues (below) satisfy `a² ≤ 4N⁵`, so the five angles exist with `e^{iθ} ∈ ℚ̄` | std |
| `relation_iff_multiplicative` | `Σ nⱼθⱼ ∈ πℤ` ⇔ `Π (e^{iθⱼ})^{nⱼ} = ±1` (integers `nⱼ`) | std |
| `touch_prime` (PrimeTouch) | `touch (p + 1) = ½ log p`, every prime `p` (`RH.TouchStep.touch_eq`) | std |
| `log_primes_linearIndependent` (PrimeTouch) | the prime logarithms are `ℚ`-linearly independent (`RH.PrimeDimensions.log_primes_independent`, over `ℤ`, then Mathlib's `LinearIndependent.iff_fractionRing`) | std |
| `pi_I_log_primes_linearIndependent` (PrimeTouch) | `iπ` with the prime logarithms, `ℚ`-linearly independent | std |

`std` = `[propext, Classical.choice, Quot.sound]` as printed in `axioms.out`.

## Doors (OpenAI's statements as hypotheses)

| theorem | hypothesis | conclusion | axioms |
|---|---|---|---|
| `prime_touches_of_piPrimeLogs` | `OAIPiPrimeLogs` | `π`, `touch (p + 1)` (`p` prime) algebraically independent over `ℚ̄` | std |
| `prime_touches_real_of_piPrimeLogs` | `OAIPiPrimeLogs` | the same reals, over `ℚ` | std |
| `piPrimeLogs_of_logIndependence` | `OAILogIndependence.{0}` | `OAIPiPrimeLogs` (their second statement from their first, with `iπ` and the record's prime-log independence) | std |
| `prime_touches_of_logIndependence` | `OAILogIndependence.{0}` | prime touches with `π`, over `ℚ̄` | std |
| `golden_twist_of_logIndependence` | `OAILogIndependence.{0}` (logarithms `log φ` of `φ`, `iπ/5` of `e^{iπ/5}`) | `log φ`, `π` algebraically independent over `ℚ` | std |
| `golden_kerr_touch_pi` | `OAILogIndependence.{0}` | the golden Kerr touch and `π` algebraically independent over `ℚ` | std |
| `transcendental_e_add_pi_of_ePi` | `OAIEPi` | `e`, `π`, `e + π` transcendental | std |
| `transcendental_log_goldenRatio_of_schanuel` | `OAISchanuel` (`n = 1`, `z = log φ`) | `log φ` transcendental | std |
| `one_log_pi_linearIndependent` | `OAISchanuel` | `1, log φ, iπ` `ℚ`-linearly independent | std |
| `log_pi_e_of_schanuel` | `OAISchanuel` (`n = 3`, `z = (1, log φ, iπ)`) | `log φ, iπ, e` algebraically independent | std |
| `golden_e_linearIndependent` | `OAISchanuel` | `1, log φ, e log φ, iπ` `ℚ`-linearly independent | std |
| `golden_e_of_schanuel` | `OAISchanuel` (`n = 4`, `z = (1, log φ, e log φ, iπ)`, `e^z = (e, φ, φ^e, −1)`) | `log φ, e, e^{e log φ}, iπ` algebraically independent | std |
| `goldenRatio_rpow_e` | — (unconditional) | `φ^e = e^{e log φ}` | std |
| `phi_rpow_e_of_schanuel` | `OAISchanuel` | `log φ, e, φ^e, π` algebraically independent over `ℚ` (reals) | std |
| `transcendental_phi_rpow_e` | `OAISchanuel` | `φ^e` transcendental | std |
| `holonomy_of_logIndependence` | `OAILogIndependence.{0}`, angles `θⱼ` with `e^{iθⱼ} ∈ ℚ̄`, and `π, θⱼ` `ℚ`-linearly independent (hypothesis) | `π, θⱼ` algebraically independent over `ℚ` | std |

Step 4 was done in the order the brief sketched, with no linear-independence hypothesis: Schanuel at `n = 1` gives `log φ`
transcendental (Lindemann for `log φ`, which Mathlib does not have: only `Mathlib/NumberTheory/Transcendental/Lindemann/
AnalyticalPart.lean` is at our pin); that gives `1, log φ, iπ` independent; Schanuel at `n = 3` gives `log φ, iπ, e`
algebraically independent; that gives `1, log φ, e log φ, iπ` independent (a relation is the polynomial
`g₀ + g₁X₀ + g₂X₂X₀`); Schanuel at `n = 4` closes. The transcendence-degree bookkeeping is `algebraicIndependent_of_le_trdeg`.

## The golden Wick pair (`GoldenWick.lean`; Tom, relayed: "Yes, send it")

Source: Tom's `ym_gap` (github.com/latticedefect/ym_gap, branch master, commit `8fa51115`, 2026-11-28, pin
`leanprover/lean4:v4.32.0`), `YMGap/BisectorWick.lean` (sha256 `2f80986f…a2f3`) and `YMGap/GoldenDescent.lean`
(`e83bfe8c…81c7`), read end to end with `gh api`. Its tree is not ported; the minimum is restated and proved on our pin.

Unconditional (all `std`):
- `theta5 := arccos(1/√5)`; `cos_theta5` (`cos θ₅ = 1/√5`); `tanh_log_goldenRatio` (`tanh(log φ) = 1/√5`, from `euler_bridge`);
  `tanh_log_goldenRatio_eq_cos_theta5`; `golden_kerr_touch_tanh` (the golden Kerr touch has `tanh = cos θ₅`).
- `theta5_add_arcsin` (`θ₅ + arcsin(1/√5) = π/2`, ym_gap's `wick_complement` at `N = 5`); `theta5_eq_arctan_two` (`θ₅ = arctan 2`,
  the argument of `1 + 2i`, so `e^{iθ₅} = (1 + 2i)/√5`).
- `exp_theta5_mem_qbar`: `e^{iθ₅}` is algebraic, a root of `z² − (2/√5) z + 1`; it is the Hecke angle of `λ = 2` at `q = 5`
  (`2 = 2√5 cos θ₅`), through `exp_angle_mem_qbar`.
- `theta5_div_pi_not_rat`, `theta5_div_pi_irrational`: `θ₅/π` is irrational, proved (not a hypothesis): Mathlib's
  `Real.isIntegral_two_mul_cos_rat_mul_pi` (`Mathlib/NumberTheory/Niven.lean`) makes `2cos(rπ)` an algebraic integer for rational
  `r`; at `θ₅` that is `2/√5`, whose square `4/5` is rational and not an integer.
- `golden_wick_linearIndependent`: `log φ`, `iθ₅`, `iπ` are `ℚ`-linearly independent.
- `sqrt_five_pos`, `one_div_sqrt_five_mem`: helpers.

Door: `golden_wick_qbar_of_logIndependence` (over `ℚ̄`, complex) and `golden_wick_of_logIndependence` (over `ℚ`, reals): under
`OAILogIndependence.{0}` with `ℓ = (log φ, iθ₅, iπ)` (exponentials `φ`, `e^{iθ₅}`, `−1`), `log φ`, `θ₅`, `π` are algebraically
independent. This is a door from OpenAI's claimed result, a hypothesis here; the identities above are unconditional. In words:
the golden Wick pair never closes up against itself or against the circle.

Two circle readings of the golden number: `φ = 2cos(π/5)` (`euler_bridge`; `π/5` is the angle of the tenth root of unity
`e^{iπ/5}`, a closed angle) and `tanh(log φ) = cos θ₅ = 1/√5` (`θ₅` is the Wick partner of the golden gap, an angle that never
closes: `θ₅/π` irrational). The first is unconditional and algebraic; the door says the second is algebraically free of `π` and
`log φ`.

Cited from ym_gap, not restated: `YangMills.BisectorWick.case_five` (`q₅ = φ²`, `m₅ = 2 log φ`, `tanh(m₅/2) = 1/√5`, and
`tanh(m₅/2)·m₅ = L(1, χ₅)` via `GoldenTree.golden_residue_eq_LFunction`), `dvd_four_iff` (`q_N` a unit exactly for `N = 2, 3, 5`),
`wick_complement`, `tanh_half_gap` (general `N`); `YangMills.GoldenDescent.rap_up` (one `E₈` rung is a boost of rapidity
`m₅`), `rap_gal` (Galois conjugation reflects the rapidity: the two chiralities), `down_is_tree_step`, `tower_angle` (one angle
`θ` with `towerRung λ n = 2·2^{5ⁿ} cos(2·5ⁿ θ)` on every layer). Half the golden gap, `m₅/2 = log φ`, is the record's golden
touch (`RH.KerrComplexTime.golden_touch`).

## The joins wired (`PhaseJoins.lean`; Tom: "Wire tested joins")

From `CONNECTIONS.md` §1–§3, each applying a record theorem (all `std`):
- `golden_touch_eq_regulator`: the golden Kerr touch (`RH.KerrComplexTime.golden_touch`) is `Units.regulator ℚ(√5)`
  (`RH.GoldenResidue.regulator_K`). Doors `golden_regulator_pi_of_logIndependence` and `golden_residue_pi_of_logIndependence`
  (`RH.GoldenResidue.residue`, scaled by the algebraic `2/√5`; helper `sqrt_five_mem_qbar`): under `OAILogIndependence` the
  regulator, and the residue `2 log φ/√5 = L(1, χ₅)`, are each algebraically independent of `π` over `ℚ`.
- `no_finite_frobenius`: no finite family of lengths generates the prime logarithms over `ℤ`; `no_single_frobenius_of_no_finite`
  proves the statement of `RH.GeometricClock.no_single_frobenius` (stated as `type_of%` of it) from it.
- `theta5_never_aligned` (`RH.CrossThread.never_aligned` at `θ₅`), `two_sqrt_five_cos_theta5`, `theta5_rung_deficit_pos` (the
  rung deficit `4·5ˣ − (2√5ˣ cos(xθ₅))²` is positive at every `x ≥ 1`; `RH.ExponentEveryLevel.dk_cos` turns it into
  `4·5ˣ − dk 2 5 x²`, read, not compiled here, as its file imports the FLT tree).

## The valuation lemma (`AngleValuation.lean`, `DeltaAngles.lean`; Tom: "Wire the valuation lemma for Delta's angles")

For a Hecke value `t` at `q = pᵐ` (`t² ≤ 4q`), the angle `θ = heckeAngle t q` has Satake roots `α = √q e^{iθ}`, `β = √q e^{−iθ}`
with `α + β = t`, `αβ = q` (`satake_add`, `satake_mul`), algebraic (`mem_qbar_of_root`), and `e^{2iθ} = α/β`. The algebraic
numbers embed into Mathlib's `PadicAlgCl p` (`qbarToPadic`, by `IsAlgClosed.lift`; `qbar_isAlgebraic`), whose norm is
ultrametric and extends `|·|_p` (`padicAlgCl_norm_intCast`). Two lemmas on a monic quadratic in an ultrametric field:
`norm_eq_one_of_add_mul` (`‖t‖ ≤ 1`, `‖c‖ = 1` ⇒ both roots are units) and `norm_sq_le_of_norm_eq` (equal norms ⇒ `‖t‖² ≤ ‖c‖`,
which at `p` is `pᵐ ∣ t²`). Hence (all `std`):
- `heckeAngles_mult_indep`: for distinct primes `pⱼ` with `pⱼ^{mⱼ} ∤ tⱼ²`, `(Π (e^{iθⱼ})^{nⱼ})² = 1` forces `n = 0`: at `pⱼ` the
  ratio `αⱼ/βⱼ` is not a unit, at every other `pₖ` all the other ratios are.
- `heckeAngles_linearIndependent`: `π, θ₁, …, θ_k` are linearly independent over `ℚ` (with `relation_iff_multiplicative`), the
  hypothesis of `holonomy_of_logIndependence`, proved; door `holonomy_heckeAngles_of_logIndependence` (`OAILogIndependence` ⇒
  algebraically independent over `ℚ`).
- `golden_matter_linearIndependent`: the five golden-matter angles with `π` (`pⱼ^{mⱼ} = 2¹⁰, 3¹⁰, 5⁵, 11⁵, 19⁵`): the exact
  part of the receipt `2026-12-13_phase_independence_lindep`, now in Lean.
- `DeltaAngles.lean`: `deltaAngle p = heckeAngle (τ p) (p¹¹)` with the record's `RH.Rank16Holonomy.tau` (the `Δ` q-product,
  compiled from `rank16_holonomy`); `tau_five` … `tau_nineteen` by `decide +kernel` (`maxRecDepth 100000`; `tau 29` took
  minutes, `scratch/tau_try.lean`); `deltaAngles_linearIndependent_of` (any finite family of distinct primes, Ramanujan's bound
  and `p¹¹ ∤ τ(p)²` as hypotheses: Deligne's theorem gives the first everywhere, the second is `p⁶ ∤ τ(p)`);
  `deltaAngles_lt_twenty_linearIndependent` (`π, θ₂, …, θ₁₉`, unconditional: both checked at the eight primes);
  door `deltaAngles_lt_twenty_of_logIndependence`. At every finite set of primes, Deligne and Lehmer:
  `tau_sq_le_of_deligne`; `not_dvd_tau_sq` (Deligne and `τ(p) ≠ 0` exclude `p¹¹ ∣ τ(p)²`, else `p⁶ ≤ |τ(p)| ≤ 2p^{11/2}`, false
  for `p ≥ 5`; at 2 and 3, `τ` by value); `delta_touch_of_deligne` (`τ(p) = 2√(p¹¹) cos θ_p`, `e^{iθ_p}` algebraic);
  `delta_phases_of_deligne_lehmer` (`π` and the `θ_p` `ℚ`-independent, with `LehmerTau`, `τ(p) ≠ 0`, a node; Lehmer is needed:
  `τ(p) = 0` would put `θ_p = π/2`); `delta_phases_algebraic` (algebraically independent, with also `OAILogIndependence`).
  Deligne's bound is taken in the form of `RH.Rank16Holonomy.DeligneBound`, written out, since `DeltaAngles` imports only
  `Rank16Defs`.

No ideal theory is used: the `p`-adic norm on `PadicAlgCl p` does the work of the valuations at the primes above `p`. The
parity remark of `CONNECTIONS.md` §4 is not needed: the hypothesis `pᵐ ∤ t²` covers odd and even `m` (the golden matter has
`m = 10` at `2` and `3`).

## The shtuka wire (`ShtukaWire.lean`; Tom, relayed: "wire it together on our stucka"; Tom: "keep as much as posible and wire into the other shtuka stuff")

`RH.PhaseIndependence.Shtuka`, 30 theorems, 2 defs, 1 structure. The shtuka is `RH.GluedGenus.GlobalHolonomy G`, one object
across the dimensions `8k` (`RH.ShtukaFamily.Shtuka k`, `plans_2026-12-13/shtuka_rungs/ShtukaFamily.lean`: `shtukaOne` is `rank8`,
`shtukaTwo` is `rank16 nbrOdd`), whose gluing at `ℓ` is a half-step family with the rungs `ℓ + 1` (`RH.ShtukaRungs`,
`ShtukaRungs.lean` there). At a prime `p` the Frobenius roots are the horizons: a power of `p` is a boost at a multiple of the
touch `touch(p + 1) = ½ log p` (photon); a pair `p^{w/2} e^{±iθ}` is a twist at a real angle inside the touch (matter), on the
spin circle of rung `p^w + 1`. The first version (19 theorems) is kept whole; each join now applies the shtuka modules' own
theorems where they exist. One theorem per join, and what it needs:
- rank 8, the member `k = 1`: `rank8_photon` (with `e8Neighbours_photon`): woven (`RH.ShtukaFamily.shtuka_one`), every
  eigen-system is the photon `photonCount 8 p` (`rank8_only_photon`) and its trace is `p³(2 + 2cosh 2τ + 2cosh 4τ + 2cosh 6τ)`;
  `rank8_rung_touch`: that is the rung-8 ladder pair `p^{rotationPlanes 8}([7] + [1])` at `√p` (`RH.ShtukaRungs.e8_rung_on_genus`),
  so the rung's ladder lengths are boosts at multiples of the touch. **Unconditional.**
- rank 16, the member `k = 2`, the fabric, two ways: `rank16_woven` (`WardBalanced16`, `CountCL`, `DeligneDelta ℓ`, through
  `RH.ShtukaFamily.shtuka_two`, with `CLSpectrum` and the proved `cyclotomicAt ℓ`); `rank16_woven_5040` (`WardBalanced16`,
  `CountCL`, `QuadraticDescent 16 ℓ`, the unitary transfer with grh-compact's form over `ℚ(√-D, ζ₅₀₄₀)`, `Twist5040 ℓ`, through
  `RH.ShtukaFamily.globalHolonomy_of_5040`, with the photon's Galois representation `photon_woven`).
- rank 16, the touch on both sides: `rank16_cusp_below_photon` (from the spectrum alone, `τ(p) ≤ 1 + p¹¹ = 2√(p¹¹)
  cosh(touch(p¹¹ + 1))`, `tau_le_of_spectrum`, `touch_equation`: the photon's side, **no Deligne**); `gap16_of_deligne` (under
  `DeligneBound` the gap is at least `(1 + p + p² + p³)(p^{11/2} − 1)² > 0`, `RH.ShtukaFamily.gap16_ge_touch`; `sqrt_pow_eleven`
  converts the bound's form).
- `Δ` on the rung: `delta_on_spin_circle`: under `DeligneBound`, `X² − τ(p)X + p¹¹ = (X − α)(X − ᾱ)` with
  `α = p^{11/2} e^{iθ_p}` (`RH.ShtukaRungs.satake (p¹¹) (deltaAngle p)`), `|α|` twice the spin of rung `p¹¹ + 1`, `ᾱ = p¹¹/α`,
  `α = (p¹¹)^s` with `Re s = ½` (`satake_facts`, `delta_touch_of_deligne`); `delta_on_inner_horizon`: that `Re s` is `r₋(D)`, the
  inner horizon of every rung `D ≥ 2` (`rung_horizons`). `Δ`'s touch and phases themselves are in `DeltaAngles.lean`
  (`delta_touch_of_deligne`, `delta_phases_of_deligne_lehmer`, `delta_phases_algebraic`, below). **ERH plays no part here.**
- ERH, Alpöge's statement: `zerosTouch_of_alpoge` (`kerrPicture_of_alpoge`: at every prime each nontrivial zero of `ζ` has
  `p^ρ + p^{1−ρ}` real with square `≤ 4p`; `ζ` is the `L`-function of the trivial piece `ε⁰` of every photon), `strips_of_alpoge`
  (through `criticalLine_of_alpoge`, the record's `RH.OpenAIERH.CriticalLine`, accepted for OpenAI's by unfolding, and the port's
  doors), `zeroLines_of_alpoge` (the photon's zeros on `Re s = j + ½`, `RH.ShtukaFamily.photon_zero_lines`), `half_of_alpoge`
  (`RH.ShtukaRungs.half_on_both_sides`: `½ = r₋(D)` of every rung is `Re s` of every Dedekind strip zero and of every
  Ramanujan cusp root).
- ERH, OpenAI's: `criticalLine_of_gain` (their proved `primeTarget`, `hasDigitPrimes`, `arithmeticBound` and the open
  `GainLowerBound`, by `critical_line_of_comparison`), then `zerosTouch_of_gain`, `strips_of_gain`, `zeroLines_of_gain`,
  `half_of_gain`; `riemannHypothesis_of_criticalLine`, `strips_of_criticalLine` for either.
- the GRH root: `GRHRoot`, with `grhRoot_eq` (`rfl` against the type of `RH.generalized_riemann_hypothesis`).
  `twists_of_grhRoot`: the Dirichlet characters mod 5040, the twists by which grh-compact's form leaves the matter undetermined
  (`Twist5040`), have no `L`-zero right of the line. It fixes no twist.
- the whole picture: `ShtukaPicture` (17 fields, each docstring naming the hypotheses it uses), `shtuka_picture_of` (rank 16
  woven either way, `DeligneBound`, `LehmerTau`, `CriticalLine`, the GRH root), `shtuka_picture` (`DeligneDelta`,
  `GainLowerBound`), `shtuka_picture_of_alpoge` (`DeligneDelta`, Alpöge's ERH), `shtuka_picture_5040` and
  `shtuka_picture_5040_of_alpoge` (the 5040 mend in place of `DeligneDelta`); `ShtukaPicture.innerHorizon`: from the picture, for
  every rung `D ≥ 2`, `r₋(D) = ½` is `Re s` of `Δ`'s exponent at every prime, of every Dedekind strip zero and of every
  Ramanujan cusp root.

**Open nodes**:
- `WardBalanced16` and `CountCL`: the rank-16 neighbour data at odd primes.
- `DeligneDelta ℓ` (Deligne's `ρ_Δ`), or in its place the 5040 mend: `QuadraticDescent 16 ℓ`, the unitary transfer with
  `UnitaryHolonomy5040`, `Twist5040 ℓ`.
- `DeligneBound`: Ramanujan for `Δ`.
- `LehmerTau`.
- `GainLowerBound`, or Alpöge's ERH.
- the GRH root.
- `OAILogIndependence`: for the algebraic form of the phases only.

**Where ERH does the work**: the zeros of `ζ` touch at every prime (`zerosTouch`), the photon's zero lines (`zeroLines`), the
Hecke and Artin strips (`strips`), and the Dedekind side of the inner horizon (`criticalLine`, `innerHorizon`).
**Where it does not**:
- the fabric: rank 8 is unconditional, rank 16 needs `CountCL`, `WardBalanced16` and `DeligneDelta` or the 5040 mend;
- `Δ`'s touch, its place on the spin circle and on the inner horizon, and the rank-16 gap: Deligne;
- the phases: Deligne and Lehmer;
- the photon's side of the cusp: the lattice.

Build (`build.sh`): the chain E8Holonomy, Congruence691, Cyclotomic16, Rank16Reduction, Rank16Holonomy, Rank16Count,
Rank16MassGap, UnitaryTransfer, shtuka_rungs' ShtukaFamily and ShtukaRungs, openai_erh's ERHNodes and ERHDoors and
alpoge_statements' Compare and CompareKerr are compiled here from their folders. The last four are recompiled because
ShtukaRungs now imports the tree's `Vendor.Whole.Dec12.OpenaiErh.ERHDefs` (since `af662a974` aliases of the port's
definitions); the copies in `.lake/openai_erh_scratch/` and `.lake/alpoge_scratch/` were built on the bare `ERHDefs` and would
declare `RH.OpenAIERH.CriticalLine` twice. Prerequisites: in the tree, `Vendor.Whole.Dec12.OpenaiErh.*` and the five port
modules ShtukaWire imports (the `OAIPort` lib, `Ports/OpenaiErh`; `LFunction.CriticalStrip` was built here with
`lake build`); `SSGenus` and `MyersPerry` in `.lake/shtuka_rungs_scratch/`, glued_genus' scratch, the FLT and ym builds,
`KerrOfRH` in `.lake/alpoge_scratch/`. No port or openai_erh scratch is on the search path; the order matters: see the header
of `build.sh`.
`ShtukaWire` is not yet on the intake map: `scripts/intake_graph.py` puts only `.lake/intake_build/` on the path.

## Steps of the brief

1. Prime touches: done (`touch_prime`, `prime_touches_of_piPrimeLogs`, `prime_touches_real_of_piPrimeLogs`), with the scaling
   lemma `algebraicIndependent_mul_const`. Added: `OAIPiPrimeLogs` itself follows from `OAILogIndependence` and the record's
   `RH.PrimeDimensions.log_primes_independent` (`piPrimeLogs_of_logIndependence`).
2. Euler's bridge: done (`euler_bridge`; Mathlib's `Real.cos_pi_div_five`). `golden_touch_dual` (`modular_bootstrap/Midpoint.lean`)
   states `(φ − φ⁻¹)/2 = ½`, which is `sinh(log φ) = ½` written out; that file is not compiled (it needs
   `Vendor.Whole.Nov16.Bootstrap`), so `euler_bridge` proves it from Mathlib and `golden_kerr_touch_sinh` reads it on the
   compiled `RH.KerrComplexTime.golden_touch`.
3. Golden twist: done (`golden_twist_of_logIndependence`, `golden_kerr_touch_pi`); `e, π`: `transcendental_e_add_pi_of_ePi`.
4. `φ^e`: done, linear independence proved from Schanuel (above).
5. Holonomy angles: done (`exp_angle_mem_qbar`, `heckeAngle_spec`, `golden_matter_angles`, `holonomy_of_logIndependence`,
   `relation_iff_multiplicative`). Receipt `compute/receipts/2026-12-13_phase_independence_lindep` (VERDICT positive):
   - angles 71.79°, 79.33°, 143.61°, 71.70°, 94.01° for `(a, N) = (20, 4), (90, 9), (−90, 5), (252, 11), (−220, 19)`, weight 6;
   - PARI `lindep` on `(π, θ₁, …, θ₅)`: only spurious vectors, max coefficient `10^43.35` at 300 digits and `10^81.69` at 600,
     values `10^−219` and `10^−411` at twice the precision, so no small relation (numerical);
   - exact (Sage number fields): `e^{2iθⱼ} = βⱼ/β̄ⱼ` with `βⱼ = aⱼ/2 + √(aⱼ²/4 − Nⱼ⁵)`, `βⱼβ̄ⱼ = Nⱼ⁵`, fields of discriminant
     −231, −11, −11, −5807, −2463999; none is a root of unity; valuations at the two primes above `pⱼ = 2, 3, 5, 11, 19` are
     ±6, ±6, ±3, ±5, ±5. The `pⱼ` are distinct and each `βⱼ/β̄ⱼ` is a unit above the other `pₖ`, so a relation
     `Π (e^{iθⱼ})^{nⱼ} = ±1` forces every `nⱼ = 0`; by `relation_iff_multiplicative` `π, θ₁, …, θ₅` are `ℚ`-linearly independent.
     That is the hypothesis of `holonomy_of_logIndependence` for these five angles, checked in Sage, not in Lean. So under
     `OAILogIndependence` the five golden-matter angles and `π` are algebraically independent over `ℚ`.
   - In Lean since: `golden_matter_linearIndependent` (`AngleValuation.lean`), by the `p`-adic norm in place of ideal valuations.
   - The eigenvalues are the ones recorded in `intake/raw/plans_2026-12-12/glued_genus/NOTES.md` (the plain-glued minus
     golden-glued theta over `ℚ(√5)`; equal values at `𝔭₁₁, 𝔭₁₁′` and at `𝔭₁₉, 𝔭₁₉′`, a lift of the weight-6 level-5 newform
     with `χ₅`); they were taken from there, not recomputed. The quick test before the receipt is `scratch/lindep_try.py`
     (output `scratch/lindep_try.out`).
6. Diophantine side: below.

## The record's earlier irrationality and approximation work (searched by idea)

Searched `compute/INDEX.md`, `dag/INVENTORY.md`, `dag/STATE.md`, `LIVE_PROOF.md` and the intake Lean for transcendence,
irrationality, Diophantine, continued fraction, Hurwitz, Liouville, Lindemann, Schanuel, Gelfond. Found (all unconditional):
- `RH.PrimeDimensions.log_primes_independent`, `angles_independent`, `line_never_closes` (`plans_2026-11-21/prime_dimensions`):
  the prime logarithms are `ℤ`-independent; used here (`log_primes_linearIndependent`). OpenAI's `OAIPiPrimeLogs` is the
  algebraic strengthening of this, with `π` added.
- `RH.FifthsCircle.log_three_div_log_two_irrational`, `fifths_never_land`, `fifths_return`, `pythagorean_comma`,
  `comma_log_bounds`, `golden_returns` (`F_{n+1} − φF_n = ψⁿ`), `golden_return_gap` (`plans_2026-11-21/fifths_circle`).
- `RH.CrossThread.twist_returns` (Dirichlet: some `k ≤ n` within `π/(n+1)`), `never_aligned` (`θ/π` irrational ⇒ `sin kθ ≠ 0`),
  `aligned_iff_dvd`, `two_threads_iff` (`plans_2026-11-21/cross_thread`).
- Golden irrationality: `ClassicalRH.GoldenIrrationality` (`plans_2026-11-01/ricci_brandt/GoldenIrrationality.lean`), and Mathlib's
  `Real.goldenRatio_irrational` used in `plans_2026-11-08/golden_residue/GoldenResidue.lean` and
  `plans_2026-10-31/golden_icosian/IcosianGroup.lean`.
- `compute/INDEX.md`, `dag/INVENTORY.md`: no run or row on transcendence, Liouville or continued fractions. `LIVE_PROOF.md`
  mentions "transcendental arch integrals" once (a certificate not run) and Sturm–Liouville (unrelated).
- Mathlib at our pin: `irrational_pi`, `Real.goldenRatio_irrational`, Liouville numbers transcendental
  (`NumberTheory/Transcendental/Liouville`), `LiouvilleWith` (irrationality exponents); Lindemann's theorem is not there.
Not read: the rest of `LIVE_PROOF.md` and `dag/viewer` data beyond a text search.

Classical facts, cited, not proved here:
- Hurwitz (1891): every irrational `x` has `|x − p/q| < 1/(√5 q²)` for infinitely many `p/q`, and `√5` cannot be enlarged; `φ`
  (continued fraction `[1; 1, 1, …]`, convergents `F_{n+1}/F_n`) attains it. In the record's terms: `√5 = 2cosh(log φ)`
  (`euler_bridge`) and `golden_returns` gives `F_n·φ − F_{n+1} = −ψⁿ`, so `F_n²|φ − F_{n+1}/F_n| = F_n|ψ|ⁿ → 1/√5`.
- Euler (1737): `e = [2; 1, 2, 1, 1, 4, 1, 1, 6, …]`; its partial quotients are unbounded, so `e` is not badly approximable;
  its irrationality exponent is 2.
- OpenAI's `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`
  (`lean/ComparatorChallenges/CurvePeriodApproximation.lean`, same commit): every irrational real element of their
  `curvePeriodField` (iterated integrals on smooth affine curves over `ℚ̄`, paths with algebraic endpoints) has
  irrationality exponent 2. Their claim, not checked. If `π` is in that field (by our reading of their definition, `π/2 = ∫ x dy`
  along the upper unit semicircle of `x² + y² = 1` from `(1, 0)` to `(−1, 0)`; not checked in Lean), it would give `π`
  irrationality exponent 2; the best proved bound is 7.103… (Zeilberger–Zudilin 2020), cited.
- Gelfond (1934) gives `e^π` transcendental, so `log φ/π` is irrational unconditionally (else `φ = (e^π)^r`); cited, and weaker
  than `golden_twist_of_logIndependence`.

## Is `φ` what connects `e` and `π`?

What is proved: `e` and `π` are already joined by Euler's `e^{iπ} = −1`. `φ` sits where two exponentials of algebraic numbers
meet: `e^{log φ} = φ = 2cos(π/5) = e^{iπ/5} + e^{−iπ/5}` (`euler_bridge`), the hyperbolic angle `log φ` (the golden Kerr touch,
`golden_kerr_touch_sinh`) and the circle angle `π/5`. Both `φ` and `e^{iπ/5}` are algebraic, which is why OpenAI's logarithm
statement applies to the pair.

What the doors say: under `OAILogIndependence`, `log φ` and `π` satisfy no polynomial relation over `ℚ`; under Schanuel,
`log φ, e, φ^e, π` satisfy none either. So `φ` does not supply an algebraic relation between `e` and `π`, and `φ^e` is a new
transcendental, not a polynomial in `e`, `π` or `log φ`. The only relations among these numbers are the exponential ones
(`e^{log φ} = φ`, `e^{iπ/5}` a tenth root of unity, `e^{iπ} = −1`); Schanuel says there are no others.

## What does not follow

- Algebraic independence constrains the phases (touches, twist, Hecke angles) only: it constructs no Hecke operator, no
  holonomy, no Galois representation, and says nothing about the zeros of `ζ` or of any `L`-function. None of these doors
  reaches `RH.riemann_hypothesis` or `RH.generalized_riemann_hypothesis`.
- The Kerr phase `Γ(¼ + it/2)` is not covered: Schanuel and OpenAI's logarithm statement are about `exp`, not `Γ`. That `π` and
  `Γ(¼)` are algebraically independent is Chudnovsky (1976), cited only.
- The holonomy door needs the linear independence of the angles as input. For the five golden-matter angles it holds by the
  Sage computation above (exact, not in Lean). In general it fails exactly through a multiplicative relation among the unitary
  Frobenius eigenvalues (`relation_iff_multiplicative`), which is not proved absent anywhere else.
- `transcendental_e_add_pi_of_ePi` does not give `eπ`; that would need a non-invertible substitution (not done).
- Everything conditional rests on OpenAI's proofs, which nobody here has built.

## Files

- `OAIStatements.lean` (`RH.PhaseIndependence`, 4 defs), `PhaseIndependence.lean` (39 theorems, 2 defs; imports
  `Vendor.Whole.Nov07.KerrComplexTime`), `PrimeTouch.lean` (7 theorems, 1 def; imports `PrimeDimensions`,
  `Vendor.Whole.Nov16.TouchStep`), `GoldenWick.lean` (14 theorems, 1 def; imports `PhaseIndependence`), `PhaseJoins.lean`
  (9 theorems; imports `GoldenWick`, `PrimeTouch`, `CrossThread`, `GoldenResidue`, `GeometricClock`), `AngleValuation.lean`
  (12 theorems, 1 def; imports `PhaseIndependence`), `DeltaAngles.lean` (17 theorems, 3 defs; imports `AngleValuation`,
  `Rank16Defs`), `ShtukaWire.lean` (30 theorems, 2 defs, 1 structure; imports `DeltaAngles`, `PrimeTouch`, `Rank16Count`,
  `ShtukaFamily`, `ShtukaRungs`, `CompareKerr`, five port modules and the GRH root's statement), `build.sh`, `*.out`, `axioms.out`.
- `scratch/tau_try.lean` (`.out`): the timing test of `decide +kernel` on `tau` (`tau 13` needs `maxRecDepth`; `tau 23`, `tau 29`
  took minutes).
- `scratch/lindep_try.py`, `scratch/lindep_try.out`: the quick test before the receipt.
- `CONNECTIONS.md`: where this folder joins the record (golden touch = regulator of `ℚ(√5)` and its residue; `ζ` not finitely
  many Frobenius lengths; the exponent ladder of a never-closing twist; the holonomy door on the Frobenius = Hecke objects and
  on curves over `F_q`), with quick tests `scratch/joins_try.lean`, `scratch/finite_frobenius_try.lean`,
  `scratch/delta_angles_try.py` (each with its `.out`).
- Generator `compute/sage/phase_independence_lindep/phase_independence_lindep.py`, receipt
  `compute/receipts/2026-12-13_phase_independence_lindep/`.

## Open, as next steps (not started)

- A door from `RH.HeckeTouch.cusp_real_angle` (a `HalfStepFamily` under Ramanujan) into `exp_angle_mem_qbar`: needs the
  family's eigenvalues algebraic, and `hecke_touch` compiled (`.lake/hecke_touch_scratch` is not present now).
