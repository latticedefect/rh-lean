# leech_lock — H103, the Leech (691) and Barnes–Wall (3617) locks as a door

Hint H103 (`dag/plans/2026-10-26_hints_register.md`), from the read of `new-physics/fresh_start/` against
`thesis_final/14_number_theory/` (receipts 202, 203 there; Lemma A). Files:

| file | what |
|---|---|
| `LeechLock.lean` | namespace `RH.LeechLock`; the generic weight-`k` lock, its door, the instances at 12 (Leech) and 16 (`BW₃₂`) |
| `LeechLock.out` | `lake env lean` output: one `#print axioms` line per theorem |
| `scratch/locks_check.py`, `.out` | the quick test (mpmath, run with `sage -python`), §5 |

## 1. The identity

For even `k` and a level-one cusp form `f` of weight `k`, `c = −2k/B_k`, `Θ = E_k − c f` (Mathlib's `E_k`, `q`-expansion
`1 + c Σ σ_{k−1}(n) qⁿ`), `Z(s) = L(Θ, s)`:

    ζ(s) ζ(s − (k − 1)) = L(f, s) + Z(s)/c        on ℂ ∖ {0, 1, k}.

* `k = 12`, `f = Δ`: `c = 65520/691`, `Θ = E₁₂ − (65520/691)Δ = Θ_Λ` (Leech), `r_Λ(n) = (65520/691)(σ₁₁(n) − τ(n))`,
  `ζ(s)ζ(s − 11) = L(s, Δ) + (691/65520) Z_Λ(s)`.
* `k = 16`, `f = E₄Δ`: `c = 16320/3617`, `Θ = E₁₆ − (16320/3617)E₄Δ = Θ_{BW₃₂}`, `ζ(s)ζ(s − 15) = L(s, E₄Δ) + (3617/16320) Z_BW(s)`.

In the strip `ζ(s − (k − 1)) ≠ 0`, so `ζ(s) = 0 ⟺ Z(s) + c L(f, s) = 0`; where `L(f, s) ≠ 0` (Lemma A) this is the
thesis's level set `Z(s)/L(f, s) = −c`. `Z` is normalised as `Σ_{v ≠ 0} (|v|²/2)^{−s} = Σ r(n) n^{−s}` (receipt 202's).

## 2. What existed (looked up before writing)

* **Mathlib `0df444a`** has almost everything: `ModularForm.E` with `EisensteinSeries.E_qExpansion_coeff`
  (`−(2k/B_k) σ_{k−1}(m)`); `CuspForm.discriminant` with `discriminant_qExpansion_coeff_one`; `ModularForm.L`, `ModularForm.Λ`,
  `ModularForm.weakFEPair` (the functional-equation pair, `WeakFEPair.functional_equation`), `CuspForm.isStrongFEPair`,
  `CuspForm.hasSum_L` (Dirichlet series for `Re s > k/2 + 1`, Hecke's bound `CuspFormClass.qExpansion_isBigO` inside);
  `CuspForm.rank_eq_zero_of_weight_lt_twelve`, `qExpansion_eq_qExpansion_discriminant_mul`,
  `CuspForm.ofMulDiscriminant`; `discriminant_eq_E₄_cube_sub_E₆_sq`. Not in Mathlib: Hecke operators, the
  multiplicativity of `τ`, any Euler product for a cusp form, the Leech lattice, `BW₃₂`.
* **Sealed `RH.LadderRing`** (`Theorems/Thm_RH_LadderRing_*`, unit of 2026-11-03): `leechForm = Θ_{E₈}³ − 720Δ`, its
  coefficients `1, 0, 196560, 16773120, …` (`qExpansion_leech_first_four`, `qExpansion_leech_coeff_values` for `n < 12`),
  `τ(n) = tauc n` for `n < 12` (`qExpansion_discriminant_coeff_tau`, `tau_values`). Used here (§3).
* **Sealed `Thermo47.leech_shells`**: `65520 (σ₁₁(n) − τ(n)) = 691 r_n` for `n = 1 … 4` with literal `τ` and `r`. Used here.
* **Sealed `RH.DLadder.ZE8_eq_zeta`**: the `E₈` rung, `Z_{E₈} = 240·2^{−s} ζ(s)ζ(s − 3)`. Weight 4 has no cusp form, so no
  lock. Its σ-Dirichlet series and identity-theorem continuation are the templates of §4 and §5 of the Lean file.
* **Sealed `RH.CascadeBridge.photon_carries_zeta`**: a Hecke-eigen photon vector has eigenvalue series
  `ζ(s)ζ(s − 1)(1 − q^{1−s})`. The weight-2 analogue of the photon side; not used.
* **Ported thesis Lean** (`intake/raw/openai_bridge/lean/OAI/Thesis/RHProof/`): `BW32Rootless.lean` has `axiom bw32_rootless : True`,
  `native_decide` for the primality of 691 and 3617, `dim_M16`; `CKMRV32.lean` has `axiom ckmrv_d32` (the LP bound). Neither
  states a lock. Here `bw_coeff_one` and `bw_theta_unique` prove the rootless coefficient statement with standard axioms.
* **Sphere packing** (`plans_2026-11-02/sphere_packing_mathinc/`): `Dim24/` was left out of the port (Tom's scope,
  2026-11-02). The read-only thesis copy (`thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/Dim24/Uniqueness/
  Rigidity/Classify/Niemeier/RootlessCase/`, Lean v4.28, Mathlib `8f9d9cf`) has `thetaSeries_is_modularForm_weight12`
  (an even unimodular lattice in `ℝ²⁴` has a theta series in `M₁₂(Γ(1))`) and the rootless coefficient two `196560`. With
  `leech_theta_unique` below, that is the step from the Leech lattice itself to `Θ_Λ`; it is not ported.
* **`plans_2026-11-12/breathing_ladder/NOTES.md` §5.1**: `65520/691 = 2/ζ(−11)`, the photon constant at weight 12.
* Searched: `compute/INDEX.md` (no run on the Leech or 691 lock), `dag/graph.jsonl` and `dag/intake_graph.jsonl` (found
  `RH.LadderRing`, above), `LIVE_PROOF.md` (Leech appears only as the cascade's rung and `Θ_Λ/Δ = j − 720`). Not read:
  the thesis's receipts 134/135 (named in its README as the lock's first appearance).

## 3. What is proved (`LeechLock.lean`, standard axioms only, no `sorry`)

All 64 theorems print `[propext, Classical.choice, Quot.sound]` (`LeechLock.out`; `lake env lean`, 2 min 44 s, most of
it `bernoulli 16`). Imports: Mathlib and the frozen statements `RH.riemann_hypothesis_of_zeta_ne_zero`,
`Thermo47.leech_shells`, `RH.LadderRing.qExpansion_leech_first_four`, `qExpansion_leech_coeff_values`,
`qExpansion_discriminant_coeff_tau`, `tau_values`.

Generic, any even `k ≥ 4` (the `4 ∣ k` ones marked):
* `theta_coeff`: the `q`-coefficients of `Θ = E_k − c f` are `1` and `c (σ_{k−1}(n) − a_f(n))`.
* `LSeriesHasSum_sigma`: `Σ σ_{k−1}(n) n^{−s} = ζ(s) ζ(s − (k − 1))`, `Re s > k`.
* `lock_identity_right` (`Re s > k + 1`) and `lock_identity` (`ℂ ∖ {0, 1, k}`): the identity of §1.
* `riemannZeta_shift_ne_zero`: `ζ(s − (k − 1)) ≠ 0` on `0 < Re s < 1`.
* `Lambda_reflect` (`4 ∣ k`): `Λ(f, k − s) = Λ(f, s)`.
* `lemmaA` (`4 ∣ k`): `L(f, s) ≠ 0` on `0 < Re s < 1`, given `EulerNonvanishing` (`L(f, w) ≠ 0` on `Re w > k − 1`).
* `eq_zero_of_coeff_zero_one`, `eq_theta_of_coeff` (`k < 24`): `Θ` is the only form `1 + 0·q + …` of weight `k`.
* The door: `zeta_eq_zero_iff_lockSum`, `riemannHypothesis_iff_lockSum` (no hypothesis); `zeta_eq_zero_iff_lock`,
  `lock_of_riemannHypothesis` (no hypothesis), `riemannHypothesis_of_lock`, `riemannHypothesis_iff_lock` (given
  `EulerNonvanishing`). Onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`.

Weight 12 (Leech):
* `lockConst_twelve` (`bernoulli 12 = −691/2730` by `decide +kernel`), `leech_coeff`, `leech_coeff_zero`, `leech_coeff_one`.
* `leech_theta_unique`, `leech_shells`: any level-one weight-12 form `1 + 0·q + …` is `Θ_Λ`, its coefficients are
  `(65520/691)(σ₁₁ − τ)` and its `L`-series is `Z_Λ`.
* **`leechForm_eq_thetaLeech`**: the sealed `RH.LadderRing.leechForm` is `Θ_Λ`; `ZLeech_eq_L_leechForm`,
  `leech_coeff_leechc` (its coefficients are the record's `leechc n`, `n < 12`).
* `tau_eq_tauc`, `tau_two`, `tau_three`, `tau_four` (from the sealed `LadderRing` values), and **`leech_coeff_thermo47`**: the
  frozen `Thermo47.leech_shells` says the `q¹ … q⁴` coefficients of `Θ_Λ` are `0, 196560, 16773120, 398034000`.
* `leech_identity`: `ζ(s)ζ(s − 11) = L(s, Δ) + (691/65520) Z_Λ(s)` on `ℂ ∖ {0, 1, 12}`; `LambdaDelta_reflect`; `lemmaA_leech`.
* **Doors**: `riemannHypothesis_iff_leechLockSum : RiemannHypothesis ↔ LeechLockSumOnLine` (no hypothesis);
  `riemannHypothesis_iff_leechLock (hE : DeltaEulerNonvanishing) : RiemannHypothesis ↔ LeechLockOnLine`;
  `leechLock_of_riemannHypothesis` (no hypothesis); `riemannHypothesis_of_leechLock`; `zeta_eq_zero_iff_leechLock`.

Weight 16 (`BW₃₂`): `f16 = E₄Δ`, `f16_coeff_one`, `lockConst_sixteen` (`bernoulli 16 = −3617/510`, `decide +kernel`, about
two minutes of the compile), `bw_coeff`, `bw_coeff_one` (rootless), `bw_theta_unique`, `bw_identity`
(`ζ(s)ζ(s − 15) = L(s, E₄Δ) + (3617/16320) Z_BW(s)`), `lemmaA_bw`, doors `riemannHypothesis_iff_bwLockSum` (no hypothesis) and
`riemannHypothesis_iff_bwLock (hE : F16EulerNonvanishing)`.

## 4. The hypotheses, and which are RH-strength

| input | where | what | strength |
|---|---|---|---|
| `DeltaEulerNonvanishing` | ratio door at 12 | `L(w, Δ) ≠ 0` for `Re w > 11` | classical (Mordell 1917: `τ` multiplicative with the Hecke recursion, so `L(w, Δ) = ∏ (1 − τ(p)p^{−w} + p^{11−2w})^{−1}`, absolutely convergent for `Re w > 7` by Hecke's bound). Not RH-strength; not in Mathlib (no Hecke operators). |
| `F16EulerNonvanishing` | ratio door at 16 | `L(w, E₄Δ) ≠ 0` for `Re w > 15` | the same for the weight-16 eigenform. Not RH-strength. |
| `LeechLockSumOnLine`, `LeechLockOnLine`, `BWLockSumOnLine`, `BWLockOnLine` | the doors' open input | the lock's level set in the strip lies on `Re s = ½` | **RH-strength: each is equivalent to RH by the door itself.** |
| Leech lattice ⇒ `Θ_Λ` | interpretation only | the Leech lattice's theta series is a level-one weight-12 form `1 + 0·q + …` | classical; in the thesis's Math Inc copy (`thetaSeries_is_modularForm_weight12`), not ported. Not a hypothesis of any door: the doors are about `Θ_Λ := E₁₂ − (65520/691)Δ`, which is `RH.LadderRing.leechForm`. |

So the sum-form doors have no hypothesis and their open input is RH; the ratio-form doors add one classical,
non-RH input (an Euler product) that exists only because the thesis divides by `L(s, Δ)`.

## 5. Quick test (`scratch/locks_check.py`, `sage -python`, 40 digits, 160 coefficients)

Integers exact. `L(s, f)` and `Z(s)` by the incomplete-gamma split at `t = 1` (receipt 202's method), each from its own
coefficients.
* Coefficients: `r(n)` integer and `≥ 0` for `n ≤ 160` at both weights; Leech `r(1 … 4) = 0, 196560, 16773120, 398034000`
  (Thermo47's); `BW₃₂` `r(1), r(2) = 0, 146880`.
* Continuations against direct sums: `L(14, Δ)`, `L(18, E₄Δ)` agree to 15 digits; the identity at `s = 0.3 + 7.1i`,
  `2.5 + 3.3i` holds to `10⁻⁴⁰`, at `0.8 + 40.2i` to `7·10⁻²⁷` (Leech), `1.5·10⁻²⁹` (`BW₃₂`).
* At `ρ₁ … ρ₁₀`: `|L + Z/c|/|L|` from `5·10⁻⁴⁰` (`ρ₁`) to `2.5·10⁻²¹` (`ρ₁₀`) for Leech, `2·10⁻³⁹` to `1.7·10⁻²³` for `BW₃₂`; the
  loss with height is cancellation in the incomplete-gamma sum at 40 digits (terms grow like `e^{πt/2}`).
  `|ζ(ρ − 11)|` and `|ζ(ρ − 15)|` are of the size of `|L|` (`10⁴ … 10¹³`), never small.
* Controls at `Re s = 0.7`, `t = γ₁, γ₂, γ₃`: `|Z/L + c|/c = 0.17, 0.26, 0.32` (Leech), `0.17, 0.26, 0.32` (`BW₃₂`): no lock.
* Lemma A on the grid `Re s = 0.1 … 0.9`, `t = 0 … 60` (step 1): `min |L(s, Δ)| = 1.2·10⁻³`, `min |L(s, E₄Δ)| = 2.6·10⁻²`, both at
  `s = 0.1` (the trivial zero of `L` at `s = 0` is near). `Σ_{2 ≤ n ≤ 160} |τ(n)| n^{−11} = 0.0136` and
  `Σ |a_{f₁₆}(n)| n^{−15} = 0.0068`: on `Re w ≥ k − 1` the series is within `0.014` of `1` on these terms, which would give
  `EulerNonvanishing` with no Euler product if `|a_f(n)| n^{−(k−1)}` had an explicit summable bound (Deligne's
  `d(n) n^{(k−1)/2}` gives one; Hecke's in Mathlib has no explicit constant).

Thesis's 202/203 (30 digits): `8·10⁻²⁹`, `3·10⁻²⁶`, `2·10⁻²⁴` at `ρ₁ … ρ₃` (Leech); `1.9·10⁻²⁹`, `5.7·10⁻²⁷`, `2.3·10⁻²⁵` (`BW₃₂`);
controls `0.17`. Reproduced. (Its line "196560 check: False" compares `r[1]` with 196560; `r[2]` is 196560.)

## 6. Reading

What differs from every other door here: a positive lattice sum (`r(n) ≥ 0`) against a Deligne-tempered cusp
`L`-function, with the photon product `ζ(s)ζ(s − (k − 1))` as their sum. What does not: the door is the theta identity
rearranged, it holds at every zero by construction (the quick test's lock is an identity, as the control shows), and
nothing in it moves the level set onto the line. The open input is RH itself. The lattice side has no Euler product,
so the one handle the thesis named, the "tension" between the Euler product of `L(Δ)` and the lattice sum, has no Lean
statement yet.

Sealing (not done; needs Tom's yes): the file carries its own doors onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`.
The command would be `/usr/bin/python3 scripts/seal_whole.py seal LeechLock`.
