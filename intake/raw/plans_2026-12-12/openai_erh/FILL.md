# FILL — their four inputs of Theorem 1.1 against our record (2026-12-12)

This is the node-by-node pass that `NOTES.md` ("Goal", "So the leverage is to fill their four nodes from our record") points
to. The rule is Tom's rule for outside proofs. Their statements are the specification. Each node is filled by a theorem of
ours, or a door of ours moves its `sorry` down to exactly what the record lacks.

**What this pass is.**
- It is a search and a reading. No Lean was written or run, and no door was added.
- Every name below was checked by grep in the file given.
- Status:
  - for intake theorems, from the folder's `.out` (`#print axioms`) or `dag/intake_graph.jsonl`;
  - otherwise, the file is named in the built tree (`Theorems/`, `Vendor/…`) or in Mathlib at `0df444a`.
- Their statement layer was read for this pass:
  - in full: `Primes/Target`, `Scale`, `Excess`, `Frob`, `Band`, `Chebotarev`, `Dirichlet`, `Digit/Defs`,
    `Activation/Statement`, `Comparison/Gain`, `Comparison/CriticalLine` and `Price/Defs`;
  - declaration lines only: `Comparison/LowSignal`, `TagTest`, `CoreTest`, `Price/View/Defs` and
    `Transcendence/Arith/Place/Defs`;
  - lines 1–80 only: `Transcendence/Tensor/Price`.
- Their proofs below that layer were not read.

## Verdicts

| node | verdict |
|---|---|
| `primeTarget` | **Nothing in the record proves it.** At `K = ℚ` the record has a weaker form, proved: the contrapositive of the one-sided Landau doors, for a cumulative sum. The band form, the persistence over `H` and `Chebotarev K` are missing. No door. |
| `hasDigitPrimes` | **Nothing in the record proves it for every `K`.** At `K = ℚ` it is a direct construction from Mathlib, not written. At the golden field the degree-one residue maps and class number one are in the record. In general it needs principal degree-one primes over arbitrarily large `q`. The classical proof gets these from the Hilbert class field, which is not in the record. |
| `arithmeticBound` | **Nothing in the record.** The record has no cold price, view, low signal, tag test or spectral algebra. Its integer form and determinant form (the product formula as a size bound) are proved. |
| `gainLowerBound` | **Nothing in the record.** Its integer counterpart `RH.LevelZ.system_on_windows` is itself open. In the quick tests, integer-point constructions reach only linear excess, and smooth profiles do better only by carrying the Möbius profile. |

## 1. `PrimeTarget`

**Statement** (`Primes/Target.lean`):
`¬ CriticalLine → ∃ K` Galois over `ℚ` with `Chebotarev K` such that, for every prime `q`, there are `h : Gal(K/ℚ)` and
fixed parameters `P` (`J ≥ 100000`, `c > 0`) with `s.Excess h` frequently in `Scale.large q P` (`b → ∞`).

What the pieces say:
- **The scale** (`Primes/Scale.lean`).
  - `m = b^J = q^u`. With `q` prime this forces `b = q^k`.
  - `X = m² b¹⁰⁰`.
  - `L` is a fundamental band for `q`. `core ⊆ L` has log length `≥ log q − m⁻³`.
  - `H` has between `c log m` and `c⁻¹ log m` intervals, each of log length `≥ c`.
  - All three bands lie in `[1/b, b]`.
- **`s.Excess h`** (`Primes/Excess.lean`, `BandExcess`). For **every** `s` in `H`, the sum of `primeWeight h⁻¹ p` over the
  primes `p ∈ (X/s)·core` is `≥ log q/[K:ℚ] + b/m`, and `b/m = b⁵¹ X^{−1/2}`.
- **`Chebotarev K`** (`Primes/Chebotarev.lean`).
  - `band`: for every band `B`, every `g` and every `c < logLength B/[K:ℚ]`, eventually as `s → 0⁺` the `primeWeight g`
    weight of `B/s` is `≥ c`.
  - `auxPrime`: for all large `m` there is a completely split prime with `m² ≤ log p ≤ 2m²`.
- **At `K = ℚ`.** This is read from their definitions (`Primes/Frob.lean`, `Place/Defs.lean`) and not checked in Lean.
  - The one place over `p` is unramified, `1` is its Frobenius (Fermat), and its weight `deg/[K:ℚ]` is `1`.
  - So `primeWeight 1 p = (p − 1)/p² · log p`.

**Candidates.**

| candidate | where | status | what it gives against the node |
|---|---|---|---|
| `RH.GzDoor.riemannHypothesis_of_Gz_bound` | `Vendor/Whole/Nov20/GzDoor.lean:364` | proved | Read backwards at `σ = 1`: if RH fails, some `ε > 0` has, for all `C, X0`, an `x ≥ X0` with `Gz x > C x^{1/2+ε}`. Here `Gz x = Σ_{n≤x} Λ(n)(x/n − 1) − x log x + (1 + γ)x` (line 116). That is a one-sided prime excess over the main term at arbitrarily large `x`. |
| `RH.UpperLandau.riemannHypothesis_of_Gz_upper` | `intake/raw/plans_2026-11-20/real_zeros/UpperLandau.lean:330` | standard axioms (its `NOTES.md`) | the same at `σ = 1`, with no real-zero input |
| `RH.WindowedLandau.lFunction_ne_zero_of_windows` | `intake/raw/plans_2026-11-21/windowed_landau/WindowedLandau.lean:1176` | no `sorry`, standard axioms (its `NOTES.md`) | Read backwards: a zero of `ζ` or of an `L(χᵢ)` of the family at `Re s > θ` leaves no windows `[Y, Y^{1+δ}]` beyond every point on which `RH.FamilyDoor.Gm ≤ C y^θ`. So, beyond some point, every such window contains an excess point. |
| `RH.AlpoSkeleton.formB_strip_cyc` | `intake/raw/plans_2026-11-20/alpo_skeleton/Skeleton.lean:312` | standard axioms (`Skeleton.out`) | the same at the cyclic level of each primitive character, windows `[Y, Y^{3/2}]`, `½ < θ < 1` |
| `RH.FamilyDoor.riemannHypothesis_of_Gm_bound`, `RH.FamilyDoor.everyCharacter_of_char_bounds` | `intake/raw/plans_2026-11-20/family_door/FamilyDoor.lean:759, 845` | standard axioms (`dag/intake_graph.jsonl`) | Dirichlet families, bound at all large `x`; they take `hreal` (no real zero in `(½, 1)`) as an input |
| `RH.OneSided.riemannHypothesis_of_oneSided_mertens` | `Theorems/Thm_RH_OneSided_riemannHypothesis_of_oneSided_mertens.lean` | proved | the same shape for the Mertens function, not for primes |
| `RH.QiCriterion.ne_zero_of_oneSided_dilAvgK`, `RH.GoldenResidue.goldenReg_ne_zero_of_oneSided` | `Vendor/Whole/Nov16/QiDoor.lean:138`, `Vendor/Whole/Nov15/GoldenDoor.lean:184` | proved | one-sided doors for `ζ · L(χ₋₄)` and `ζ · L(χ₅)`. These are the only Dedekind-type (`K ≠ ℚ`) one-sided doors found. |
| `RH.WindowedLandau.PoleData`, `RH.WindowedLandau.logDeriv_local` | `WindowedLandau.lean` (above) | proved | Our analogue of their interface `Primes.HasResidues` / `PrimeAnalytic` / `FrobAnalytic K` (`Primes/Dirichlet.lean`, `Primes/Frob.lean`), but on a different object. **Ours:** the Laplace transform of `G(e^u)` for a Riesz sum, meromorphic on `Re s > 0` with simple poles and a positive residue at real poles. **Theirs:** `Σ_p w(p) p^{1−z}`, continued to `Re z > ½` with simple poles, residue `1/[K:ℚ]` at `z = 1`, none elsewhere on `Re z = 1`, and `0 ≤ w p ≤ log p/p`. |
| Mathlib `Chebyshev.theta_le_log4_mul_x`, `Chebyshev.theta_ge` | `Mathlib/NumberTheory/Chebyshev.lean` | proved | Chebyshev's bounds only. The `band` clause of `Chebotarev ℚ` needs `Σ_{a/s ≤ p ≤ b/s} (1 − 1/p) log p/p → log(b/a)`, which is prime number theorem strength. Mathlib at our pin has no PNT and no Mertens theorem (grep). |
| `WeakPNT`, `chebyshev_asymptotic` | `intake/raw/thesis_rh/lean_rh_final/PrimeNumberTheoremAnd/Wiener.lean:2438`, `Consequences.lean:177` | Lean v4.28.0, not built on our pin | the PNT that `band` needs at `ℚ`. `Wiener.lean` has `sorry` at lines 323 and 343; whether `WeakPNT` depends on them was not checked. |
| Mathlib `Nat.exists_prime_lt_and_le_two_mul` (Bertrand) | `Mathlib/NumberTheory/Bertrand.lean:222` | proved | `auxPrime` at `ℚ`. A prime in `(n, 2n]` with `n = ⌈e^{m²}⌉` has `m² < log p ≤ 2m²`, and every prime splits completely in `ℚ`. Not written. |
| `chebotarev` (grh-compact's, ported) | `intake/raw/plans_2026-12-12/glued_genus/grh_port/src/Lib/ClassField/Chebotarev/FrobeniusFilter.lean:22` | standard axioms on our pin (`grh_port/AxiomsCheck.out`) | Qualitative: for open nonempty `W ⊆ Gal(Ω/K)` and finite `S`, a place `v ∉ S` of prime norm whose Frobenius elements lie in `W`. It gives neither the density `1/[K:ℚ]` in bands nor a split prime in every range `[e^{m²}, e^{2m²}]`. |
| `RH.ExplicitPull.psi_grh_bound` | `intake/raw/plans_2026-11-22/hecke_touch/ExplicitPull.lean:67`; its build needs `.lake/alpo_topshape_scratch`, which is absent (checked) | — | The converse direction: under GRH for a primitive `χ`, `ψ₀(χ, u) = O(√u log² u)`. Not a fill. It bears on point 1 of `NOTES.md` (whether `Scale.Excess` can hold at all). The file imports the outside tree's unconditional truncated explicit formula for primitive Dirichlet characters (`GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`), the usual tool for "zero ⇒ oscillation". That tree (`.lake/alpo`) is not in this checkout (`../glued_genus/NOTES.md`). |

**Verdict.** Nothing in the record proves `PrimeTarget`, and no door was written.
- At `K = ℚ` the record's Landau doors, read backwards, give a cumulative excess. A door from them to the `ℚ` case would
  still leave three things open:
  - **(P1)** the `band` clause of `Chebotarev ℚ`, which is PNT strength. `auxPrime` follows from Bertrand.
  - **(P2)** from cumulative to band, and from "some `x` per window" to "every `s ∈ H` at once". The record has a
    Riesz-weighted cumulative sum, above its main term at one point `x`. `BandExcess` needs an unweighted sum over a union
    of short multiplicative intervals (total log length about `log q`), above its main term by `b⁵¹X^{−1/2}`, at every
    dilation in `H`, at scales `b = q^k`. A search of the indexes for persistent, band or short-interval excess found
    nothing. On `ℚ(ζ_N)` the target is now a Lean statement on character sums: `ExcessJoin.excess_iff_charSums_of_large`
    rewrites `s.Excess σ_a⁻¹` as `log q / φ(N) + b / m ≤ Re(φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p in the band} χ(p) dLog p)` at every
    `t ∈ H` (standard axioms). (P2) is unchanged.
  - **(P3)** for `K ≠ ℚ`: Frobenius-weighted prime sums, `FrobAnalytic K`, and Hecke `L`-functions of cyclic
    subextensions. None of these is in the record.

## 2. `HasDigitPrimes`

**Statement** (`Primes/Digit/Defs.lean`): `∀ K n, ∃ P : DigitPrime K, n < P.q`.

A `DigitPrime K` consists of:
- a rational prime `q` and a height-one prime `p` of `𝓞 K`;
- generators `β j` of `p^j` with `β 0 = 1`, so `p` is principal;
- maps `red j : 𝓞 K →+* ZMod (q^j)` with kernel `p^j`, and sections `rep j`. So `𝓞K/p^j ≅ ℤ/q^j`: `p` has degree one, and
  is unramified (at `j = 2` a ramified `p` would give characteristic `q`, not `q²`);
- a constant `C > 0` such that:
  - `rep j x` and `β j` have width `≤ j·log q/[K:ℚ] + C` at every embedding;
  - `‖σ(β j)‖ ≥ exp(j·log q/[K:ℚ] − C)`.

**Candidates.**

| candidate | where | status | what it gives |
|---|---|---|---|
| `RH.OpenAIERH.primeEquiv`, `RH.OpenAIERH.absNorm_prime`; Mathlib `Rat.ringOfIntegersEquiv : 𝓞 ℚ ≃+* ℤ` | `ERHDoors.lean:99, 70` (standard axioms, `Axioms.out`); `Mathlib/NumberTheory/NumberField/Basic.lean:427` | proved | `K = ℚ`: the primes of `𝓞 ℚ` are the rational primes. A `DigitPrime ℚ` at any prime `q` is direct: `p = (q)`, `β j = q^j`, `red j` the cast to `ZMod (q^j)`, `rep j` the representative in `[0, q^j)`, `C = 1`; widths `j log q`, lower bound `q^j`. Not written. |
| `RH.GoldenResidue.classNumber_K`, `red`, `red_surjective`, `P`, `P_isMaximal`, `absNorm_P`, `chi5_of_root` | `Vendor/Whole/Nov08/GoldenResidue.lean:280, 573, 584, 626, 633, 629, 1061` | proved | `K = ℚ(√5)`. Class number one, so every prime is principal. At a prime `p` with a root `r` of `r² = 1 + r` mod `p` there is a surjective `𝓞 K →+* ZMod p` with maximal kernel of norm `p`; for `p ≠ 5`, such roots exist exactly when `χ₅(p) = 1`. Mathlib's `Nat.exists_prime_gt_modEq_one` or `Nat.forall_exists_prime_gt_and_eq_mod` gives such `p` beyond any bound. **Missing:** `j ≥ 2` (lifting the root to `ZMod (p^j)`), balanced generators of `P^j` (powers of the unit `φ`), and the representatives. |
| Mathlib `NumberField.Units.exist_unique_eq_mul_prod`, `NumberField.mixedEmbedding.fundamentalCone.exists_unit_smul_mem` | `Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean:506`, `CanonicalEmbedding/FundamentalCone.lean:229` | proved | Dirichlet's unit theorem, and a unit multiple of every element of nonzero norm in the fundamental cone (a fundamental domain for the units). This is the balancing step for `β j` in general `K`. That it gives `width_β'` and `β_lower'` with `C` independent of `j` is not written. |
| `chebotarev` (above), `RH.GluedGenus.chebotarev_frob` | `grh_port/.../FrobeniusFilter.lean:22`; `intake/raw/plans_2026-12-12/glued_genus/FrobBridge.lean:131` | standard axioms | degree-one places of `K` with Frobenius in any open `W`, beyond any finite set |
| grh-compact's global class field theory files | `grh_port/src/Lib/ClassField/Global/ArtinReciprocity.lean` (`artin_reciprocity_cyclotomic`, `artin_reciprocity`, `char_artinMap_principalIdele_eq_one`), `NormTheorems.lean` | compiled on our pin, in the cone of `chebotarev`; not read | They were not checked for a Hilbert class field with `Frob_v ↦ [v]`, which is what turns `chebotarev` into principal degree-one primes. |
| Mathlib `NumberField.dirichletDensity` | `Mathlib/NumberTheory/NumberField/DirichletDensity.lean` | definitions | Only the definition and the bounds `0 ≤ δ ≤ 1` (density of `∅`). No density of split or principal primes. |

**Verdict.** Nothing in the record proves `HasDigitPrimes` for every `K`.
- **At `ℚ`:** a short Mathlib construction, not written.
- **At the golden field:** the record has the `j = 1` residue maps and class number one. Missing: the lift to `j ≥ 2`, the
  unit balancing, and the representatives.
- **For general `K`:** it would reduce to principal degree-one primes over arbitrarily large `q`. That is `chebotarev`
  applied inside the Hilbert class field, plus the reciprocity "split completely in the Hilbert class field ⟺ principal".
  That reciprocity is not in Mathlib at our pin and is not stated in the record. The balancing and the representatives
  then follow from Mathlib's unit theorem, but are not written.
- In the comparison the field is the one `PrimeTarget` returns, so an RH-only use needs only `DigitPrime ℚ`.

## 3. `ArithmeticBound`

**Statement** (`Activation/Statement.lean`):
```
∀ K Galois with Chebotarev K, ∀ Q : DigitPrime K, ∃ H : ColdPrice K, ∃ J : ColdPrice (ZMod Q.q),
  ∀ sa g C, ∃ B, eventually in Scale.large Q.q sa:
    s.Excess g → every Admissible Q s C V lows y has gain H J V lows y ≤ B.
```

The objects (`Comparison/Gain.lean`, `Price/Defs.lean`):
- **`gain`** is `(J.center (V.withFinal lows y) − H.center V − charge lows)/n`.
- **A `ColdPrice`** is a `Price` on the plane for the trivial absolute value (`trivAV`). Its properties:
  - `val_eq_bot`: the price is `⊥` exactly at the zero tensor;
  - `val_tmul`: additive on tensor products;
  - `direct`: a block direct sum is priced by `soft (Flat.width s)`, which is LogSumExp at that width (the max at width 0);
  - `mono_kernel`: monotone under kernels of norm `≤ 1`;
  - `hom`: homogeneous under dilation of the plane.
- **`Admissible`** has three clauses:
  - `low`: `LowOK`, the budgets of the low signals;
  - `height`: every output has width `≤ m·log q/[K:ℚ] + C√(log m)` at every embedding;
  - `tag`: every output lane passes every good tag test at the top tag.

**Candidates.**

| candidate | where | status | what it gives |
|---|---|---|---|
| `RH.StepanovM5.sum_mult_log_le_log_abs` | `Vendor/Whole/Nov20/StepanovM5.lean:44` | proved | Over `ℤ`: a nonzero `N` divisible by `p^{ℓ_p}` has `Σ ℓ_p log p ≤ log|N|`. This is the product formula as a size bound. |
| `RH.AlpoSkeleton.Gm_le_of_levelAuxM` | `intake/raw/plans_2026-11-20/alpo_skeleton/Skeleton.lean:736` | standard axioms (`Skeleton.out`) | An auxiliary with the count `m · levelCount ≤ Σ mult log p` and size `m · levelMain + E` gives `Gm x ≤ E/(m(6o + 2))`, because `levelCount − levelMain = (6o + 2) Gm` (`RH.FamilyDoor.Gm_eq`, `famGm_eq`). This is the arithmetic side of `RH.LevelZ`. |
| `RH.GzAuxiliary.Gz_le_of_auxM`, `RH.AlpoSkeleton.Slope.InertAuxM.sub_le`, `RH.LevelZ.IntSystem.levelAuxM`, `RH.StepanovM5.weilForm_nonneg_of_auxiliary` | `intake/raw/plans_2026-11-20/gz_auxiliary/GzAuxiliary.lean:203`; `alpo_skeleton/Slope.lean`; `intake/raw/plans_2026-11-21/level_z/LevelZ.lean`; `StepanovM5.lean:73` | standard axioms (`.out` files) | the same count-against-size step for `Gz`, for the inert count, for Siegel systems, and for the Weil form |
| `RH.AlpoSkeleton.Slope.SlopeChain`, `SlopeChain.ask_le`, `slopeIneq_rank_one` | `alpo_skeleton/Slope.lean` | standard axioms (`Slope.out`) | Bost's slope chain with its links as fields (the slope inequality is one of them). Only rank one over `ℤ` is proved, through the product formula. |
| `RH.AlpoSkeleton.Lift.abs_det_le_rowNorm`, `pow_sum_dvd_det`, `det_ne_zero_of_nearOrth`, `LiftAux.inertAux` | `alpo_skeleton/Lift.lean` | standard axioms (`Lift.out`) | Rank `r` over `ℤ`. Rows divisible by `p^{d_i}` give `p^{Σ d_i} ∣ det A`; Hadamard bounds `|det A|` by the product of the row lengths; a diagonally dominant Gram matrix gives `det A ≠ 0`. |
| Mathlib `NumberField.prod_abs_eq_one`, `NumberField.FinitePlace.prod_eq_inv_abs_norm_int` | `Mathlib/NumberTheory/NumberField/ProductFormula.lean:97, 45` | proved | the product formula over every number field |
| Mathlib `Height.one_le_mulHeight`, `Height.logHeight_nonneg`, `NumberField.mulHeight_eq` | `Mathlib/NumberTheory/Height/Basic.lean:348, 366`; `Height/NumberField.lean:127` | proved | Weil heights of vectors over `K`, nonnegative, written as a product over all places |

**Verdict.** Nothing in the record. It has no `ColdPrice`, `View`, `Low`, `LowOK`, `TagTest`, `SpectralAlgebra` or `charge`;
a grep outside the copies of their files finds none.
- The record's arithmetic side bounds one integer, or one determinant, by the product formula. Theirs bounds a difference
  of two cold tensor prices, less a charge.
- `ArithmeticBound` also asserts that cold prices `H`, `J` exist. The record has no instance, and their construction
  (`Price/Tangent.lean:291`) was not read (`NOTES.md`, point 2).

## 4. `GainLowerBound`

**Statement** (`Comparison/Gain.lean`):
`∀ K, ∀ Q : DigitPrime K` with `q ≥ 10⁶`, and for every `sa`, `H` and `J`, `UnboundedGain Q sa H J`. Here
`UnboundedGain` says: there is a `C` such that for every `R`, eventually in `Scale.large`, there is an admissible
configuration with `gain ≥ R`.

**Candidates.**

| candidate | where | status | what it gives |
|---|---|---|---|
| `RH.LevelZ.system_on_windows` | `LevelZ.lean:200` | **open** (`sorry`) | The integer counterpart: systems with (a) collapse, (b) `Z ≠ 0` and (c) `log|Z| ≤ m·levelMain + m x^{1/2+ε}`, on windows. |
| `RH.ProfileZ.profile_on_windows` | `intake/raw/plans_2026-11-21/level_z/ProfileZ.lean:281` | **open** | The same for distance profiles `Π d^{R(d)}`. By `RH.ProfileZ.sz_eq_sum_moebius` it is a one-sided bound on a smoothed Möbius sum. |
| `RH.AlpoSkeleton.Slope.inert_aux_on_windows`, `RH.AlpoSkeleton.Lift.lift_on_windows`, `RH.AlpoSkeleton.stepanov_on_windows` | `Slope.lean:196`, `Lift.lean:159`, `Skeleton.lean:370` | **open** | the same construction slot, as an inert auxiliary, as lifted rows, and as the Stepanov count |
| `RH.LevelZ.IntSystem.exists_siegel`; Mathlib `Int.Matrix.exists_ne_zero_int_vec_norm_le` | `LevelZ.lean`; `Mathlib/NumberTheory/SiegelsLemma.lean:181` | proved | Existence of a small nonzero integer solution. Siegel over `ℤ` only: Mathlib has no Siegel lemma over `𝓞 K`, and their outputs lie in `𝓞 K`. |
| `RH.StepanovChase.adams_collapse_mod_p`; `RH.Thesis.RHCurves.stepanov_system_has_solution`, `stepanov_constructed_nonzero` | `Theorems/Thm_RH_StepanovChase_adams_collapse_mod_p.lean`; `Vendor/Nov01/StepanovSystem.lean:769, 1007` | proved | Collapse mod every `p` over `ℤ`, and Stepanov's construction over `𝔽_q`: the pieces (a) and (b) the LevelZ notes name |
| `RH.GzAuxiliary.Gz_le_factorial` | `GzAuxiliary.lean:162` | proved | The factorial auxiliary: `Gz x ≤ γx + log x + 1`. Linear. |

**Verdict.** Nothing in the record. The integer form of the construction is itself open. In the record's quick tests
(next section), integer-point families stop at linear excess. Smooth distance profiles reach about `0.03 √(s x)`, but only
by carrying the Möbius profile.

`NOTES.md` point 2 is still untested. `GainLowerBound` quantifies over every pair of cold prices, so one pair that keeps
the gain bounded would make it false.

## The same comparison in our record

**Their door** (`Comparison/CriticalLine.lean`, compiled here, standard axioms):
1. `PrimeTarget` gives, at one Galois `K`, `Excess` frequently in scale.
2. `HasDigitPrimes` gives one digit prime `Q`.
3. `ArithmeticBound` gives: eventually, `Excess` implies `gain ≤ B` for every admissible configuration.
4. `GainLowerBound` gives: eventually, there is an admissible configuration with `gain ≥ R > B`.
5. So eventually `Excess` fails, against step 1.

**Ours** is `RH.LevelZ.everyCharacter_of_systems` (`LevelZ.lean`, standard axioms). It runs:
systems on windows → `IntSystem.levelAuxM` (Siegel) → `windowBound_of_levelAux` (with `Gm_le_of_levelAuxM`, the product
formula) → `WindowBound` → `zeroFreeAll_of_windows formB_strip_cyc` (Landau) → `imprimitive` → `EveryCharacter`.

| theirs | ours | status of ours |
|---|---|---|
| `PrimeTarget` (zero ⇒ excess) | `formB_strip_cyc` read backwards: a zero of a character of the level at `θ < Re s < 1` leaves no windows `[Y, Y^{3/2}]` of `{x : Gm x ≤ x^θ}`, so late windows contain excess points | proved |
| `HasDigitPrimes` (one prime `q` and its powers) | none needed. Every prime `≤ x` enters at once through `count : m · levelCount ≤ Σ_{p∈S} mult p · log p`. | — |
| `ArithmeticBound` (under excess, gain bounded above) | `Gm_le_of_levelAuxM`. For `x ≥ 0`, every auxiliary has `log|Z| − m·levelMain ≥ m(6o + 2) Gm x`, so at an excess point (`Gm x > x^θ`) no auxiliary has size within `m·levelMain + m(6o + 2) x^θ`. Reading `m(6o + 2)x^θ − (log|Z| − m·levelMain)` as the gain, it is `< 0` there (a reading, not a Lean definition). | proved |
| `GainLowerBound` (gain unbounded) | `system_on_windows`. `E = m x^{1/2+ε}` makes that gain at least `m((6o + 2)x^θ − x^{1/2+ε})`, unbounded for `θ > ½ + ε`. | open |
| `Admissible.tag` / `.height` / `.low` | (a) `Collapse` / (c) `Size` / the `count` field. This pairing is a reading of the clauses' roles, not a Lean statement. (b) `Nonzero` has no clause in `Admissible` (`NOTES.md` point 3). | — |
| frequently (excess) against eventually (bound, construction), at one `q`, scales `b = q^k` | windows `[Y, Y^{3/2}]` beyond every point for the construction; the windowed Landau step for the analytic side; all primes `≤ x` | — |

**The scale is the same.** In both, the prime scale is about `m²`, read from the two Lean files:
- **Theirs:** `X = m² b¹⁰⁰` with `m = b^J`, `J ≥ 100000`, so `m = X^{J/(2J+100)} ≥ X^{1/2 − 1/4000}`. `m` plays the role
  of a number of digits: the output width `m·log q/[K:ℚ]` is the width of `β m`.
- **Ours:** the skeleton's `MultWindow ε x m`, `x^{1/2−ε} ≤ m ≤ x^{1/2+ε/2}` (`Skeleton.lean:542`, used by `Slope` and
  `Lift`). `m` is a multiplicity. `RH.LevelZ.SystemAt` leaves `m` free, and its `NOTES.md` asks for `m ≈ √x`.

**Where their price is the step our integer quick tests lacked.** The quick tests are in `level_z/NOTES.md`; scratch, not
receipts.
- **Vandermonde** `V_N = Π (j − i)`, `m = N/2`. It meets (a) and (b) by construction, and (c) only with
  `E/m = (γ − ½)N + log 2π`: `1546.151` at `N = 20000`, against the factorial's `γN = 11550.2`.
- **Weighted Vandermonde.** `E/m = c(μ)x + log 2π + o(1)`. The best shape has `c* = 0.008289 > 0` (`sin` weights:
  `0.00859`).
- **Gaussian points.** Best radial `c_K* = 0.04676`; flat disc `0.1781`.
- **Distance profiles `Π d^{R(d)}`.**
  - Unrestricted, the optimum is the Möbius profile with `E = m·Gz(x)` exactly, which is circular.
  - On a smooth basis with knot spacing `s`, `E ≈ 0.03 √(s x)`: `E/√x = 0.198, 0.185, 0.173, 0.182` at `s = 40`,
    `x = 1175 … 9600`. The optimal profile is the Möbius profile seen through the knots (correlation `0.99992`).
- **Their reading.** The loss is the variance of the residue-class sums, `Σ_q Λ(q) · ½ Σ_c (K_c − K/q)²`, and no shape on
  an interval removes it at moduli `q` comparable to `x`.

Against that, their statement layer changes four things (read from their Lean):
1. **The object.** One integer becomes `n` lanes of outputs `y : Fin n → E → 𝓞 K` over a label set `E`, with a `View` on
   the plane and low signals (residues mod `q` copied to sites).
2. **The size.** `log|Z|` is additive. `RH.ProfileZ.size_eq` writes it as `Σ_{q≤D} Λ(q) · D_q`, one term per modulus. It
   becomes a cold price:
   - additive on `⊗` only;
   - a block direct sum is priced by LogSumExp at width `Flat.width`, near its largest block, not at the sum of the blocks;
   - scalars cost nothing (trivial absolute value).

   Archimedean size enters only through `Admissible.height`.
3. **Divisibility.** Divisibility at every `p ≤ x` becomes one digit prime `q` with `p^j = (β j)` and residues in
   `ZMod (q^j)`. The comparison is the `ZMod q` price `J` against the `K` price `H`.
4. **The count.** `Σ mult · log p ≥ m · count` becomes band excess in a Frobenius class (`Scale.Excess`), the input of
   `ArithmeticBound`.

The direct-sum law (2) is the one place where their price is not additive in the way `log|Z|` is. Whether it is what
removes the residue-class variance is not established: their `ArithmeticBound` and `GainLowerBound` proofs were not read.
No test of a LogSumExp-priced profile was run.

## Doors this suggests (none written)

- **An RH-only comparison at `K = ℚ`.** It is their 10-line argument with `K = ℚ` and `h = 1`. Its inputs:
  - `PrimeTargetℚ`: `¬ RiemannHypothesis → Chebotarev ℚ ∧ ∀ q prime, ∃ P, ∃ᶠ s in Scale.large q P, s.Excess 1`;
  - one `DigitPrime ℚ` with `q ≥ 10⁶`;
  - the `K = ℚ` instances of `ArithmeticBound` and `GainLowerBound`.

  Their `ArithmeticBound` and `GainLowerBound` imply these instances. Their `PrimeTarget` does not imply `PrimeTargetℚ`,
  because it returns some `K`. This door would drop `HasDigitPrimes` for other fields. Its open inputs would be (P1),
  (P2), and the two `ℚ` instances.
- **`DigitPrime ℚ`**, from `Rat.ringOfIntegersEquiv` and `RH.OpenAIERH.primeEquiv` (section 2).

## Not read

- **Their side:**
  - their proofs below the statement layer, by instruction;
  - the `Transcendence` tree beyond `Tensor/Price` lines 1–80 and the `Place` declarations;
  - their paper;
  - `Price/Tangent.lean`.
- **`dag/ROUTES.md`:** searched by name (one-sided, Landau, auxiliary, Stepanov, `Gz`, prime sums), not read door by door.
  So the hypothesis-by-hypothesis comparison with every door in its §2 was **not** done.
- **`dag/graph.jsonl`, `dag/intake_graph.jsonl`:** searched by regex on names and conclusions. The intake graph does not
  index `RH.LevelZ`, `RH.ProfileZ`, `RH.AlpoSkeleton`, `RH.WindowedLandau` or `RH.OpenAIERH`; these were read from their
  files.
- **The other indexes:**
  - `dag/STATE.md` and `LIVE_PROOF.md` beyond grep (STATE lines 40–80, 136–160 and 296–302 read; LIVE_PROOF §1–2);
  - `compute/INDEX.md` and `dag/INVENTORY.md`, grep only;
  - `dag/viewer/`, `dag/triage/`, `dag/backlog.tsv`, `dag/routes.jsonl` (used only for conclusions).
- **grh-compact and the thesis copy:**
  - grh_port's 80 files, beyond the declaration lines of `FrobeniusFilter.lean`, `ArtinReciprocity.lean` and
    `NormTheorems.lean`;
  - the thesis `PrimeNumberTheoremAnd` copy, beyond its inventory lines and the `sorry` grep.
- **Elsewhere:**
  - `intake/raw/openai_bridge/` (the quasi-RH bridge);
  - `alpo_skeleton/Core.lean` beyond its declaration lines;
  - Mathlib beyond the files named.
