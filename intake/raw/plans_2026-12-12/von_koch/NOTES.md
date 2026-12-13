# Von Koch's door, in the `ψ` and `lcm` forms (2026-12-12)

Tom: "build the von koch and see where it goes", after the Poincaré-sphere paper's reading (`../poincare_em/NOTES.md`), whose
p.22 box is von Koch's criterion through `log lcm(1, …, N) = ψ(N)`.

## Files

- `VonKoch.lean` (namespace `RH.VonKoch`), compiled by `build.sh` into `.lake/von_koch_scratch/` (module `VonKoch`, 11 s).
  The lake build of this checkout is absent, so `build.sh` first compiles the 36 record modules in the import closure of
  `Theorems/Thm_RH_OneSided_riemannHypothesis_of_oneSided_sharp.lean` (listed by `closure.py`) into the same folder,
  about 6 min cold. The `Theorems/` files are compiled from copies with `import Architect` and the `blueprint` attribute
  removed, since Architect is not built here.
- `VonKoch.out`: no errors, no warnings, no `sorry`.
- `Axioms.lean` → `Axioms.out`: all 7 printed theorems are on `[propext, Classical.choice, Quot.sound]`.
- `scratch/psi_ratio.py` → `psi_ratio.out`: quick test (not a receipt), `sage -python`, 2 s.

## What is proved

| Lean | statement |
|---|---|
| `LcmBound` | `∃ C X₀, ∀ N ≥ X₀, |log lcm(1, …, N) − N| ≤ C √N (log N)²` (Mathlib's `Nat.lcmUpto`) |
| `PsiBound` | `∃ C X₀, ∀ x ≥ X₀, |ψ(x) − x| ≤ C √x (log x)²` (Mathlib's `Chebyshev.psi`) |
| `lcmBound_iff_psiBound` | the two forms are the same (`ψ(N) = log lcm(1..N)`, `ψ(x) = ψ(⌊x⌋)`, `|x − ⌊x⌋| < 1`) |
| `err0_eq` | the record's sharp error `RH.OneSided.err0 x = Σ_{n ≤ x}(Λ(n) − 1)` is `ψ(x) − ⌊x⌋` |
| `err0_le_of_psiBound` | `PsiBound` gives `err0 x ≤ C' x^(½ + ε)` for all large `x`, for every `ε > 0` |
| **`riemannHypothesis_of_psiBound`** | `PsiBound → RiemannHypothesis` |
| **`riemannHypothesis_of_lcmBound`** | `LcmBound → RiemannHypothesis` (the paper's form) |
| **`riemannHypothesis_of_psi_sub_le`** | if for every `ε > 0`, `ψ(x) − x ≤ C x^(½ + ε)` for all large `x`, then RH |
| **`riemannHypothesis_of_sub_psi_le`** | if for every `ε > 0`, `x − ψ(x) ≤ C x^(½ + ε)` for all large `x`, then RH |

## Where it goes

**Downstream: onto the one-sided readers route.** All four doors apply one sealed door,
`RH.OneSided.riemannHypothesis_of_oneSided_sharp` (`Vendor/Nov15/RieszReader.lean`, Landau's one-sided theorem for the
prime sum). It needs one sign `σ` and, for every `ε > 0`, `σ · err0 x ≤ C x^(½ + ε)` for all large `x`.
- `σ = 1` gives the `ψ`, `lcm` and upper doors.
- `σ = −1` gives the lower door.

So the analytic half of von Koch was already in the record when the paper was read. My reading's "a von Koch door is the one
piece not in the record" was wrong about the substance, and is corrected in `../poincare_em/NOTES.md` §2. What is new here
is the statement in Mathlib's `ψ` and `lcm` and the wiring.

**Its input is no new attack point.** Von Koch's two-sided `√x log² x` bound is strictly stronger than the sharp door's input.
The one-sided doors here are that input restated in Mathlib's `ψ`, and either side alone suffices:
- `ψ(x) − x ≤ C x^(½+ε)`, or
- `x − ψ(x) ≤ C x^(½+ε)`.

The record's attack point on this route stays the sharp one-sided bound (`dag/STATE.md` §4, "One-sided readers"). Nothing
in the record proves any bound on `ψ(x) − x` past the trivial `|errP t| ≤ t² + 1` (`RH.OneSided.abs_errP_le`). Searched:
every theorem in `Theorems/` and `intake/raw/plans_2026-11-*` mentioning `psi`, `errP`, `err0` or Chebyshev.

**Upstream: the converse is one lemma away, but needs the outside tree.**
- `RH.ExplicitPull.psi_grh_bound` (`plans_2026-11-22/hecke_touch/ExplicitPull.lean`, on standard axioms per
  `ExplicitPull.out`) proves the bound for every primitive `χ` mod `q` with GRH for `χ` and every `u ≥ 2`:
  `|ψ₀(χ, u)| ≤ C (√u (q² log²(3q) + log²(qu)) + log²(qu²) + log(qu) + q² log²(3q))`. It comes from the outside tree's
  explicit formula (`GlobalTheory.ExplicitFormulaClosed.explicit_formula_closed`, `ExplicitFormulaRight.recip_bound`).
- `ψ₀(χ, u)` is `Σ_{n ≤ u} Λ(n)χ(n)`, less `u` for the principal character. `hecke_touch/NOTES.md:825` says `ζ` is in that
  chain as the principal character mod 1.
- At `q = 1` this would be `|ψ(u) − u| ≤ C' √u log² u` under RH, i.e. `RiemannHypothesis → PsiBound`, and with this folder,
  `RiemannHypothesis ↔ PsiBound ↔ LcmBound`.
- What is missing:
  - `psi0 (1 : DirichletCharacter ℂ 1) u = ψ(u) − u`, from the outside definition;
  - `GRHChi` at the character mod 1 from `RiemannHypothesis` (Mathlib's `LFunction_modOne_eq`; a zero with `0 < Re < 1` is
    nontrivial);
  - primitivity of the character mod 1;
  - the arithmetic `q = 1`.
- **Not done.** The outside tree is not in this checkout: `.lake/alpo` (the archive), `plans_2026-11-21/alpo_topshape/src/`
  (the gitignored copy, checkable against `MANIFEST.sha256`) and `.lake/alpo_topshape_scratch/` (its oleans) are all absent,
  so `ExplicitPull` cannot be compiled now.
- `hecke_touch/NOTES.md:1388` says no Lean proof of von Koch's pointwise bound from RH is in the record. If the `q = 1`
  reading holds, `psi_grh_bound` is that proof up to the four steps above. Not checked against the outside definition here.

## Quick test (`scratch/psi_ratio.out`)

Exact `ψ` from a sieve to `10⁷`, the sup over each `[N, N+1)` taken at its two ends:
- `max |ψ(x) − x| / (√x log² x)` is 1.056, at `x = 3`. On `[10⁶, 10⁷]` it is 0.0033, under Schoenfeld's RH constant
  `1/8π = 0.040`.
- `max (ψ(x) − x)/√x = 0.710` (at `x = 24137`).
- `max (x − ψ(x))/√x = 1.125` (at `x = 4`).

Consistent with the bound; it says nothing about the asymptotic.

## The function-field reading (Tom: "we're not trying to solve Riemann its already proved we are hunting for shtukas and deep underlying number theory")

Read as structure rather than as a door, von Koch's `lcm` criterion is the shadow over `ℚ` of an exact function-field
identity. Its error term is the record's exponent ladder (`a^x + b^x`, `ab = ℓ`, the rung on the exponent), summed over the
rungs.

- **Over a curve `C/F_q`.** Let `L_n` be the lcm of all effective divisors of degree `≤ n`, i.e. `Σ_v ⌊n/deg v⌋ v`. Then
  `deg L_n = Σ_{m ≤ n} #C(F_{q^m})`. With Frobenius eigenvalues in pairs `a, b = q/a` (`Fr·Ver = q`, the record's
  `ESWeilDatum`), the error is exact:
  `deg L_n − Σ_{m ≤ n}(q^m + 1) = −Σ_{m ≤ n} Σ_pairs (a^m + b^m)`, i.e. minus the ladder summed over the rungs `m ≤ n`.
  Weil, `|a| = √q` (the light cone), makes it `O(√(q^n))` with no `log²`: von Koch with `x = q^n`. The record has
  Stepanov's bound for hyperelliptic curves, `|q − #{y² = f(x)}| < 5 deg f · √q` over every `F_q` with `q > 6 deg f`
  (`riemann_hypothesis_hec_vendored`, `Vendor/Nov01/RiemannHypothesisHEC.lean:577`). Applied over `F_{q^m}` for all large
  `m`, it gives `|a| = √q`; that step is not in Lean.
- **Over `ℚ`.** The same shape with the zeros as eigenvalues: `ψ(x) − x = −Σ_ρ x^ρ/ρ`. The pair `x^ρ + x^{1−ρ}` with product
  `x` is the paper's "spin cell" `tr Ψ_k(x)` (p.16), with the rung `x` continuous. Spec `ℤ` has no curve and no Frobenius,
  which is why the shtuka question is what supplies `a, b` there.

Quick test (`scratch/ff_von_koch.sage` → `.out`, `scratch/ff_angles.sage` → `.out`; Sage, 6 s; not receipts):
- **`F_q[t]` (genus 0).** `deg lcm(all monic polynomials of degree ≤ n) = q + q² + ⋯ + q^n` exactly, for
  `q = 2, 3, 4, 5, 7` and `n ≤ 30` (from the irreducible counts), and by brute-force lcm for `q = 2, n ≤ 7` and `q = 3, n ≤ 4`.
  Genus 0 has no eigenvalues, so the error is zero.
- **The curve `y² = x⁵ + 2x + 1` over `F_3` (genus 2).** All four `|α|/√3 = 1`, in 2 pairs with `ab = 3`.
  - For `n = 2, 4, …, 14` the error equals minus the ladder sum exactly: 8, 0, 53, −225, 188, 0, 3788.
  - `|error|/√(3^n)` stays at or below 2.78. The Weil bound `2g Σ q^{m/2}` allows 9.46.
  - The zeros at `n = 4, 12` are cancellations in the sum. The angles (0.7727π, 0.5352π) are not rational, and the curve is
    not supersingular.
- **The golden field showed up unasked.** The curve's `T = Fr + Ver` satisfies `t² + 3t + 1 = 0` (discriminant 5). Its
  eigenvalues are `−φ²` and `−φ⁻²`, so `ℤ[T] = ℤ[φ]`: this Jacobian has real multiplication by the golden ring. The curve
  was picked as the first squarefree quintic tried, not for this. Not followed further; the record's golden route is
  `ℚ(√5)` (`RH.Golden`, the icosian levels).

The Lean statement is built in the next section.

## Von Koch over a function field in Lean (`FFVonKoch.lean`; Tom: "Yes, build it", "and the implication")

`FFVonKoch.lean` (namespace `RH.FFVonKoch`) is compiled by `build_ff.sh` into `.lake/von_koch_scratch/`, 8 s once the
record's Stepanov closure is there (10 modules, about 1.5 min cold). `FFVonKoch.out`: no errors, no warnings.
`FFAxioms.out`: all 14 theorems are on `[propext, Classical.choice, Quot.sound]`, and `lcm_multiplicity` on `[propext]`.

| Lean | statement |
|---|---|
| `fixCount σ m`, `lcmDeg σ n` | for a finite set with a map `σ` (Frobenius), the points fixed by `σ^m`, and `Σ_x ⌊n / minimalPeriod σ x⌋` |
| `lcm_multiplicity` | at a place of degree `d ≥ 1`, the largest multiplicity in an effective divisor of degree `≤ n` is `⌊n/d⌋` |
| **`lcmDeg_eq_sum_fixCount`** | `deg lcm_n = Σ_{m ≤ n} #Fix(σ^m)`, unconditional: the `lcm` is the sum of the point counts |
| `rung a b m`, `Lefschetz q N a b` | `a^m + b^m` (the same expression as `RH.ExponentLadder.pw`); pairs with `ab = q` and `N_m = q^m + 1 − Σ_i rung` |
| **`lcmDeg_sub_eq_ladder`** | `deg lcm_n − Σ_{m ≤ n}(q^m + 1) = −Σ_{m ≤ n} Σ_i (a_i^m + b_i^m)`: the error is the ladder over the rungs |
| `norm_le_of_powerSum_le` | if `‖Σ_i α_i^m‖ ≤ C R^m` for all `m ≥ 1`, every `‖α_i‖ ≤ R` (at the largest root `α`, `(1 − t) Σ_i 1/(1 − α_i t/α)` tends to the number of roots equal to `α` and also to 0) |
| `lightCone_of_pair` | `ab = q` with `|a|, |b| ≤ √q` gives `|a| = |b| = √q` |
| **`lightCone_of_lcmBound`** | **the implication**: `‖E_n‖ ≤ C q^{n/2}` for all `n ≥ 1` puts every pair on the light cone |
| `lcmBound_of_lightCone`, **`lcmBound_iff_lightCone`** | the converse, and von Koch's criterion for the curve as an iff (`q > 1`) |
| `not_square_of_odd`, `affCount_bound` | odd degree is never a square; the record's `RH.Thesis.RHCurves.riemann_hypothesis_hec` for `y² = f(x)` of odd degree |
| **`lcmBound_of_stepanov`** | for `y² = f_m(x)` over fields with `q^m` elements, odd degree `d ≥ 3`, the projective counts `#{y² = f_m(x)} + 1` have `‖E_n‖ ≤ C q^{n/2}` |
| **`lightCone_of_stepanov`** | with Lefschetz data for those counts, every Frobenius pair is on the light cone: Weil's RH for the curve, from Stepanov's count through the `lcm` |
| `lcmDeg_bound_of_stepanov` | for a Frobenius system whose fixed-point counts are those counts (`hfix`), `deg lcm_n = Σ_{m ≤ n}(q^m + 1) + O(q^{n/2})` |

What is a hypothesis and not built:
- `Lefschetz`: the existence of the Frobenius pairs, i.e. the rationality of the curve's zeta function. The record has it
  at the scheme level (`RH.P2M.WeilConjectures.weil_conjectures_curves`, which also gives `‖a‖ = q^{1/2}` directly). It is
  not tied here to the concrete counts `#{y² = f(x)}`.
- `hfix`: that the `q`-Frobenius on the points of `y² = f(x)` over `F_{q^M}` fixes exactly the points over `F_{q^m}`
  (`m ∣ M`), counted by the fields `F_m`.
- The bridge `rung = RH.ExponentLadder.pw`: the same expression, not checked by Lean, because the ladder's file needs the
  83-module `HeckeTwoTrace` closure.

The numbers match the quick test: for `y² = x⁵ + 2x + 1` over `F_3`, `scratch/ff_von_koch.out` has the error equal to minus
the ladder sum at every `n` tested (`lcmDeg_sub_eq_ladder`) and `|E_n|/3^{n/2} ≤ 2.78` (`lcmBound_of_stepanov`).

## Lefschetz and `hfix` closed, and von Koch for every curve (Tom: "close the Lefschetz and hfix hypotheses"; "why not use the newer openAI rh proof or consolidated over all levels and go from there and expand and generalize")

**Searched first.** The record's function-field layer (`Vendor/P2M`, `AlgebraicCurve.*`, 133 theorems) proves, for every
curve `F/k` over a finite field (`IsCurveOver`, essentially of finite type, `ConstantsAreBase`):
- the divisor recursion `n A_n = Σ_{r ≤ n} N_r A_{n−r}` (`card_effectiveDivisors_mul_eq_sum`);
- the `L`-polynomial with its functional equation (`exists_LPolynomial_of_finite`);
- that `N_r` counts the Frobenius-fixed places of the geometric curve (`finite_fixedPoints_…_eq_sum_divisors`);
- both halves of Bombieri's bound (`sum_divisors_mul_card_places_lt_of_even`, `exists_sub_le_sum_divisors_mul_card_places`).

Also `instIsCurveOverRatFunc`; and at every modular level, the FLT tree's Weil polynomial
(`ModularCurve.exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt`). OpenAI's release in
the record (`../openai_erh/`) is ERH for Dedekind zeta of every number field, held as nodes; it does not reach curves over
finite fields.

**A correction.** `lcmDeg_bound_of_stepanov` first asked for `hfix` at every `m ≥ 1`. No finite Frobenius system satisfies
that: the points over `F_{q^M}` see `F_{q^m}` only for `m ∣ M`. It now asks for `m ≤ n` only, with one constant for all `n`
and all systems.

**Files.** Compiled into `.lake/von_koch_scratch/`:
- the record's curve modules (189), then the Bombieri closure (265 in all), by `build_par.py` (6 jobs; about 7 min each
  pass, none failed);
- `FFVonKoch`, by `build_ff.sh`;
- `FFLefschetz`, `FFFrobenius`, `FFCurves`, `FFWire` and `FFAllCurves`, by `build_wire.sh`.

The proofs of `FFLefschetz` (the log-derivative) and `FFFrobenius` (the fixed points) were filled by two Opus agents,
one file each, against statements and skeletons written and compiled here first. No statement was changed.

| file | Lean | statement |
|---|---|---|
| `FFLefschetz` | `lefschetz_of_LPolynomial` | the divisor recursion and the `L`-polynomial give `2g` eigenvalues (reciprocal roots of `L`), with product `q^g` and `N_r = q^r + 1 − Σ α^r` |
| `FFFrobenius` | `natCard_fixed_frob_iterate` | on the points of `y² = f(x)` over `K`, `#K = p^M`, the Frobenius `frob^m` fixes exactly the points over `F_{p^m}` (`m ∣ M`): `#{y² = f(x) over GaloisField p m} + 1` |
| `FFVonKoch` | `LefschetzMS`, `lightConeMS_of_lcmBound`, `lcmBound_iff_lightConeMS`, `lightConeMS_of_norm_le`, `norm_le_of_powerSum_le_progression` | the criterion with Lefschetz as a multiset (no pairing needed), and power sums bounded along a progression |
| `FFCurves` | `lefschetz` | **Lefschetz closed for every curve**: from the record's `L`-polynomial and recursion |
| | `pointCount_eq_fixedPoints` | **`hfix` closed for every curve**: `N_r` is the number of Frobenius-fixed places of the geometric curve (the record's theorem) |
| | `lcmDegPlaces_eq_sum_pointCount`, `lcmBound_iff_lightCone` | the `lcm` identity in places, and von Koch's criterion, for every curve |
| `FFWire` | `fixCount_frob` | **`hfix` closed for `y² = f(x)`** |
| | `hyperelliptic_lcmDeg_bound` | the `lcm` bound for `y² = f(x)` of odd degree `≥ 3` over `F_p`, with no hypothesis (Stepanov) |
| | `lefschetz_hyperelliptic`, `lightCone_hyperelliptic` | Lefschetz and the light cone for the concrete counts, from one bridge `HyperellipticModel` |
| `FFAllCurves` | `lightCone` | **Weil for every curve**: every Lefschetz eigenvalue has `|α| = √q`, from the record's Bombieri bounds |
| | `lcmDegPlaces_bound` | **von Koch for every curve over every finite field**: `deg lcm_n = Σ_{m ≤ n}(q^m + 1) + O(q^{n/2})` |

What is still open:
- `HyperellipticModel`: the function field `F_p(x)[y]/(y² − f)` as a curve in the record's sense, with its places matched
  to the points of `y² = f(x)`. Only the concrete counts `#{y² = f(x)}` need it. For every curve given as a function field,
  nothing is open.
- The modular curves at every level as instances: the modular function field over `F_p` would need the record's
  `IsCurveOver` instance; the FLT tree states it over an algebraically closed field.
- The number-field side (OpenAI's ERH): the `lcm` identity for ideals of norm `≤ x` (`log N(lcm) = ψ_K(x)`) is
  combinatorial and buildable. ERH ⟺ `ψ_K(x) = x + O(√x log² x)` needs a Landau door and an explicit formula for `ζ_K`;
  the record has neither for general `K`.

## The number-field side (Tom: "Number-field side")

**Searched first.**
- Mathlib at the pin has `NumberField.dedekindZeta` only as the L-series of the ideal counts, plus the class-number residue
  at `1`. It has no continuation and no Euler product.
- OpenAI's `CriticalLine` (in the record as `RH.OpenAIERH.CriticalLine`, `../openai_erh/ERHDefs.lean`) supplies, for every
  number field, an entire `g` with `g(1) ≠ 0` and `g = (s − 1) ζ_K` on `Re s > 1`, and ERH for its strip zeros.
- The record's Mellin toolkit (`RH.Collab.Mellin`: `mellinCont`, `differentiableOn_mellinCont`, `LSeries_eq_mellinCont`,
  `eventually_eq_zero_of_deriv_eq_mul`, `zetaSing`) is general, not specific to `ζ`.

**Files** (compiled into `.lake/von_koch_scratch/` by `build_nf.sh`):

| file | Lean | statement |
|---|---|---|
| `NFIdealsDefs` | `idealCount`, `vonMangoldtK`, `psiK`, `lcmIdeal` | `a(n) = #{I : N(I) = n}`; `Λ_K(n) = Σ log N(P)` over primes with `N(P)^k = n`; `ψ_K(x)`; the lcm (infimum) of the nonzero ideals of norm `≤ x` |
| `NFLcm` | **`log_absNorm_lcmIdeal`** | `log N(lcm_x) = ψ_K(x)` for `x ≥ 1`: the number-field form of `log lcm(1..N) = ψ(N)`; the lcm is `Π_P P^{⌊log x / log N(P)⌋}` |
| `NFConv` | **`idealCount_mul_log`** | `a(n) log n = Σ_{d ∣ n} Λ_K(d) a(n/d)`: unique factorization of ideals as a convolution |
| `NFZeta` | `LSeriesSummable_idealCount`, `LSeriesSummable_of_convolution`, **`deriv_eq_of_convolution`** | `ζ_K` and `L(Λ_K)` converge absolutely on `Re s > 1`; every `g = (s − 1)ζ_K` there has `g' = g (1/(s − 1) − L(Λ_K))`, i.e. `−ζ_K'/ζ_K = L(Λ_K)` |
| `NFDoor` | **`ne_zero_of_psum_bound`** | the analytic door for any Dirichlet series: if `g` is entire, `g(1) ≠ 0`, `g' = g (1/(s−1) − L(Λ))` on `Re > 1`, and `Σ_{n ≤ x}(Λ(n) − 1) = O(x^{½+ε})`, then `g ≠ 0` on `Re > ½ + ε` (from the record's Mellin toolkit) |
| `NFVonKoch` | `PsiBoundK`, `LcmBoundK`, `lcmBoundK_iff_psiBoundK`, `psum_isBigO` | von Koch's bound for `K` in the `ψ` and lcm forms, which are the same |
| | **`ne_zero_of_lcmBoundK`** | **von Koch's door for every number field**: `|log N(lcm_x) − x| ≤ C √x log² x` keeps every entire continuation of `(s − 1)ζ_K` with `g(1) ≠ 0` zero-free on `Re s > ½` |
| | `zeroFree_of_lcmBoundK` | with OpenAI's `CriticalLine` for the continuation alone, the lcm bound gives the zero-free half-plane |

The proofs of `NFLcm`, `NFConv` and `NFZeta` were filled by three Opus agents, one file each, against statements and
skeletons written and compiled here first. `NFDoor` and `NFVonKoch` were written here.

**Quick test** (`scratch/nf_von_koch.sage` → `.out`, Sage, 57 s; not a receipt), for `ℚ(i)`, `ℚ(√5)`, `ℚ(√−3)` and `ℚ(∛2)`:
- the convolution identity holds for `n ≤ 300` to `3·10⁻¹⁷`;
- `log N(lcm) = ψ_K` holds at `x = 2, 5, 12, 30, 60`, with the lcm taken by brute force over all ideals, to `6·10⁻¹⁷`;
- for the three quadratic fields, `ψ_K(x) = ψ(x) + ψ(x, χ_D)` exactly (error 0), because `ζ_K = ζ · L(χ_D)`;
- `max |ψ_K(x) − x| / (√x log² x)` is below 0.02 for `10⁵ ≤ x ≤ 10⁶` in all four (0.68–0.91 over all `x ≥ 3`, at small `x`).

**Structure.**
- **The lcm.** The lcm of the ideals of norm `≤ x` is the number-field counterpart of the lcm of the effective divisors of
  degree `≤ n` on a curve. Primes `P` with `N(P) = p^f` play the role of places of degree `f`. Its log-norm is `ψ_K(x)`
  exactly as the divisor's degree is `Σ_{m ≤ n} N_m`.
- **Quadratic fields.** `Λ_K(n) = Λ(n)(1 + χ_D(n))`: split primes count twice, inert primes enter at `p²`, and the Frobenius
  splitting is the character.

**Not built.**
- **The converse, ERH ⇒ the lcm bound.** This is the arithmetic content of OpenAI's theorem: the lcm of the ideals of norm
  `≤ x` has log-norm `x + O(√x log² x)` for every number field. It needs the explicit formula for `ζ_K` (zero counting,
  truncated Perron); neither the record nor Mathlib has it. For quadratic `K` it would follow from `ψ_K = ψ + ψ_χ` and the
  record's `RH.ExplicitPull.psi_grh_bound` at the conductors `1` and `|D|`, once the outside tree is back in the checkout.
- **The other half of ERH from the bound.** `Re s < ½` needs the functional equation of `ζ_K`, which is not in Mathlib.
