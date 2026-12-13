# NODES — OpenAI's extended Riemann hypothesis on our pin

Tom, 2026-12-12:
- "the openAI new reiman hypothesis should have some good stuff its stronger extends to Dedekind zeta functions over arbitrary
  number fields & consequently, finite order Hecke L functions."
- Then: "fetch their five definition files and rebuild it".

**Source.** openai/math @ `0a7d702ba75db81ba09de7600adeefcd637588c1`. It pins Lean v4.34.1 and Mathlib `d13f23b7`. We do not
import or build it.
- `Main.lean` is in `../glued_genus/sources/openai-erh/`.
- `EulerFactors.lean`, `Rational.lean`, `CriticalStrip.lean` and `Comparison/CriticalLine.lean` are in `sources/`
  (`sources/SOURCES.md`).

**Their definitions** are in `ERHDefs.lean`, as their text: `CriticalLine`, `FinitePrime`, `IsLFunction`,
`RegularOffCriticalLine`, `Ideles`, `HeckeCharacter`, `ideleSingle`, `IsUnramifiedAt`, `HasHeckeEulerFactors`,
`HeckeCriticalStrip`, `inertiaInvariants`, `HasArtinEulerFactors` and `ArtinCriticalStrip`.
- They compile on Mathlib `0df444a` unchanged.
- The only edits are the `-- PORT:` lines: the namespace is `RH.OpenAIERH`, the `module` header is dropped, and their
  `@[expose] public section` is dropped.
- `diff` against their files shows nothing else.

## Open nodes (`ERHNodes.lean`, `by sorry`)

| node | statement | theirs (file:line) |
|---|---|---|
| `dedekindZeta_criticalLine` | `CriticalLine` | `dedekindZeta_criticalLine`, `Main.lean:16`; proved there by `critical_line_of_comparison` (`Comparison/CriticalLine.lean:22`) from four inputs |
| `heckeCriticalStrip_of_criticalLine` | `CriticalLine → HeckeCriticalStrip` | `heckeCriticalStrip_of_criticalLine`, `LFunction/CriticalStrip.lean:37`; proved there through their class field theory and `HeckeNonvanishing` (not fetched) |
| `artinCriticalStrip_of_criticalLine` | `CriticalLine → ArtinCriticalStrip` | `artinCriticalStrip_of_criticalLine`, `LFunction/CriticalStrip.lean:40` |
| `heckeOfDirichlet` | `HeckeOfDirichlet` (ours): every Dirichlet character `χ` mod `N` has a `HeckeCharacter ℚ` whose `HasHeckeEulerFactors` denominators are `1 − χ(p) p^{-s}` at every prime `(p)` of `𝓞 ℚ` with `p ∤ N` | none. This is the Dirichlet–Hecke correspondence over `ℚ`, classical. It is not in Mathlib at `0df444a`, and the record does not have it |

Their `exists_heckeLFunction` (`Main.lean:30`) and `exists_artinLFunction` (`Main.lean:38`) are stated as in `Main.lean`. They
are closed from the nodes exactly as `Main.lean` closes them, so the kernel checks that their statements are
`HeckeCriticalStrip` and `ArtinCriticalStrip`.

## Doors (proved, `[propext, Classical.choice, Quot.sound]`; `Axioms.out`)

| door | from | to | file |
|---|---|---|---|
| (a) `CriticalLine.riemannHypothesis` (their name, `Rational.lean:85`; our proof) | `CriticalLine` at `K = ℚ` | `RiemannHypothesis`, the statement of `RH.riemann_hypothesis` | `ERHDoors.lean` |
| `dirichletCriticalLine_of_heckeCriticalStrip` | `HeckeCriticalStrip` at `K = ℚ`, `HeckeOfDirichlet` | `DirichletCriticalLine` | `ERHDoors.lean` |
| (b) `generalizedRH_of_dirichletCriticalLine` | `DirichletCriticalLine` | the statement of `RH.generalized_riemann_hypothesis` (word for word `RH.AlpoClose.EveryCharacter`) | `ERHDoors.lean` |
| (b) on the root constant, `generalized_riemann_hypothesis_of_dirichletCriticalLine` | `DirichletCriticalLine` | `type_of% @RH.generalized_riemann_hypothesis` | `RootCheck.lean` |
| `riemannHypothesis_of_dirichletCriticalLine` | `DirichletCriticalLine` at the character mod `1` | `RiemannHypothesis` | `ERHDoors.lean` |
| `dedekindZeta_zeros_re_of_criticalLine` | `CriticalLine` at `K` | Masullo's Dedekind target at every `K : Type` | `ERHDoors.lean` |
| (c) `golden_dedekindZeta_zeros_re_of_criticalLine` | `CriticalLine` | the conclusion of `RH.MasulloGolden.golden_dedekindZeta_zeros_re` at `K = RH.GoldenResidue.K` | `GoldenDoor.lean` |

**The doors applied to the nodes.** Each of these has axiom line `[propext, sorryAx, Classical.choice, Quot.sound]`, with
`sorryAx` only through the nodes.
- `riemannHypothesis` (their name, `Main.lean:24`): uses `dedekindZeta_criticalLine`.
- `dirichletCriticalLine_of_nodes` and `generalizedRH_of_nodes`: use `dedekindZeta_criticalLine`,
  `heckeCriticalStrip_of_criticalLine` and `heckeOfDirichlet`.
- `golden_dedekindZeta_zeros_re_of_node`: uses `dedekindZeta_criticalLine`.

## Under their Theorem 1.1 (`ERHUnder.lean`, namespace `RH.OpenAIERH.Under`)

Tom, 2026-12-12: "we don't care we care about the stuk'as underneath it".

Their statement layer (40 modules, `sources/SOURCES.md`) is compiled on our pin by `port_layer.py` under their own module
names, so the nodes below are their constants. Their door `critical_line_of_comparison`
(`Comparison/CriticalLine.lean:22`) is compiled from their text and is on the standard axioms.

| node (`by sorry`) | statement (theirs) | their proof (not read; size of its import closure in their ERH folder) |
|---|---|---|
| `primeTarget` | `Primes.PrimeTarget`: `¬ CriticalLine →` some Galois `K` with `Chebotarev K` has, for every prime `q`, a Galois element `h` and parameters `P` with `s.Excess h` at arbitrarily large scales | `Primes/Theorem.lean:123`; 45 modules, 5,244 lines, 17 Transcendence modules imported directly |
| `hasDigitPrimes` | `HasDigitPrimes`: every number field has a `DigitPrime` over arbitrarily large rational primes `q` | `Primes/Digit/Exists.lean:128`; 8 modules, 728 lines |
| `arithmeticBound` | `ArithmeticBound`: there are cold prices `H`, `J` such that, under prime excess at large scales, every admissible configuration has `gain ≤ B` | `Activation/Theorem.lean:109`; 289 modules, 35,879 lines, 43 Transcendence modules |
| `gainLowerBound` | `GainLowerBound`: for every digit prime with `q ≥ 10⁶` and every pair of cold prices, admissible configurations exist with arbitrarily large gain at all large scales | `Comparison/UnboundedGain.lean:32`; 427 modules, 54,247 lines, 21 Transcendence modules |

**Doors.**
- Proved, `[propext, Classical.choice, Quot.sound]`:
  - `criticalLine_iff : RH.OpenAIERH.CriticalLine ↔ CriticalLine`, by `Iff.rfl`.
  - `criticalLine_of_inputs`: the four inputs give our `CriticalLine`, by `critical_line_of_comparison`.
  - `riemannHypothesis_of_inputs`: the four inputs give `RiemannHypothesis`, through door (a).
- Applied to the nodes: `criticalLine_of_nodes` and `riemannHypothesis_of_nodes`. Their `sorryAx` comes only through the four
  nodes.
- So `dedekindZeta_criticalLine` reduces to these four nodes.

## The join (`CountJoin.lean`, namespace `RH.OpenAIERH.Join`; Tom: "Write the join")

The join is stated on `ℚ(ζ_N)` (`Kc N = CyclotomicField N ℚ`), using Mathlib's `galEquivZMod` (`galPow`, `σ_a ζ = ζ^a`)
and OpenAI's ported `mass`, `primeWeight` and `IsFrob`.

No `sorry`: all 13 theorems are on `[propext, Classical.choice, Quot.sound]` (`Axioms.out`, `CountJoin.out` empty).

| theorem | statement | proof |
|---|---|---|
| `isFrob_iff` | at `p ∤ N`, `IsFrob v g ↔ g = σ_p` for every place `v` over `p` | Mathlib: `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`, `galEquivZMod_smul_of_pow_eq`, `pow_inj_mod`, `ramificationIdx_eq_of_not_dvd`, `IsArithFrobAt.exists_of_isInvariant` |
| `sum_weight_pPlaces` | `Σ_{v ∣ p} deg v / [K:ℚ] = 1` | a bijection `pPlaces K p ≃ (p).primesOver (𝓞 K)`, then `Ideal.sum_ramification_inertia_eq_finrank` and `RingOfIntegers.rank` |

Helper lemmas: `card_quot_under`, `isArithFrobAt_iff` (Mathlib's `IsArithFrobAt` is the second half of their `IsFrob`),
`galEquivZMod_eq_of_frob`, `mem_pPlaces_iff_liesOver`, `sum_deg_pPlaces`.

**Proved from those.**
- `mass_galPow`: `mass g p = 1` at `g = σ_p`, else `0`.
- `mass_eq_charSum`: `mass σ_a p = φ(N)⁻¹ Σ_χ χ(a)⁻¹ χ(p)`.
- `frobCount_eq_charSums`: for any weights, OpenAI's Frobenius-class count is `φ(N)⁻¹ Σ_χ χ(a)⁻¹ · Σ_p χ(p) w(p)`.
- `primeWeight_eq_charSums`: the same with `w = dLog`, OpenAI's own weight.
- `frobRiesz_eq_sumLamChi`: with the Riesz weight, those character sums are the prime part of Alpöge's `sumLamChi`.

**Proved outright.** `sumLamChi_eq_prime_add`: `sumLamChi` is its prime part plus the higher prime powers. It is on the
standard axioms.

### At one level (`LevelJoin.lean`; Tom: "Yes, do it")

No `sorry`; all 8 theorems are on `[propext, Classical.choice, Quot.sound]`.

**The definition.** For `χ` mod `N`, `levelMass χ a p` is OpenAI's count of the Frobenius class of `a` in the fixed field of
`ker χ`. It is computed on `ℚ(ζ_N)` as the masses of the `σ_b` with `χ b = χ a`.

**The theorems.**
- `levelMass_eq`: at `p ∤ N`, the count is `[χ p = χ a]`.
- `indicator_eq_powSum`, `levelMass_eq_powSum`: by orthogonality on `⟨χ⟩`, it is `(ord χ)⁻¹ Σ_{j<ord χ} χʲ(a)⁻¹ χʲ(p)`.
- `levelCount_eq`: against any weights, OpenAI's level count is the average of the level's character sums.
- `sum_rieszPrimes_eq_primeRiesz`: over the primes `≤ y` prime to `N`, a character's Riesz sum is the prime part of
  Alpöge's `sumLamChi`.
- `levelRiesz_eq`, `levelRiesz_eq_zpowers`: at the split class `a = 1` with the Riesz weight, OpenAI's level count is
  `(ord χ)⁻¹ Σ_{φ ∈ ⟨χ⟩} primeRiesz φ y`. The sum runs over the characters of `Level.ofSub (Subgroup.zpowers χ)`, which is
  Alpöge's `Level.cyc ψ` when `χ = ψ.χ`.
- `sum_range_pow_eq_sum_zpowers`: the powers `χʲ`, `j < ord χ`, run once over `⟨χ⟩`.

**Not covered.**
- Alpöge's level passes to the primitive characters inducing the powers (`PChar.of`). At primes `p ∤ N` their values are
  those of the `χʲ`. At the finitely many `p ∣ N` the primitive values can be nonzero, so his sums differ from these by those
  primes. That difference is not written here.
- His `Gm` adds the weights `(3·ord + 1)⁻¹`, takes real parts, uses `Gz` for the trivial character and includes the prime
  powers (`sumLamChi_eq_prime_add`).
- The Lean files are not joined by `import`, because his skeleton's imports need LeanArchitect, which is not built here.
  `sumLamChi` is restated here, and the level is matched to `Level.ofSub` by its definition.

### Alpöge's exact count (`AlpoLevel.lean`, `GmJoin.lean`; Tom: "Yes, close it")

**`AlpoLevel.lean`.** Alpöge's `PChar`, `Level`, `Level.Gm`, `Level.ofSub`, `Level.cyc`, `gChiL` and `sumLamChi`, with `Gz`,
`Sz`. It is the record's text:
- `alpo_skeleton/Skeleton.lean:26–194`, which `diff` shows identical;
- `gz_door/GzDoor.lean:108–113`.
They sit in their own namespaces, with Mathlib imports only.

**`GmJoin.lean`.** No `sorry`; all 6 theorems are on `[propext, Classical.choice, Quot.sound]`.
- **`gm_cyc_eq`.** At `Level.cyc ψ`, with `o = ord ψ.χ`:
  `Gm y = Gz y + (3o + 1)⁻¹ · Re(o · levelCount − primeRiesz 1 y + Σ_{χ' ∈ ⟨ψ.χ⟩, χ' ≠ 1} (powerPart χ' + boundary χ' +
  y·L′/L(1, χ'*)))`. Here `levelCount` is OpenAI's split-class Frobenius count at the level.
- **The steps.**
  - `pchar_of_apply_coprime`: primitive values at `n ∤ N` are the `χ'(n)`.
  - `pchar_of_injective`.
  - `sum_Nt_cyc`: the level's characters are `⟨ψ.χ⟩ ∖ {1}`, each once.
  - `cyc_o`: the level's order is `ord ψ.χ`.
  - `sumLamChi_of`: Alpöge's sum is ours plus `boundary`.

### The prime excess in characters (`ExcessJoin.lean`; Tom: "write the door from BandExcess to the character sums")

No `sorry`; all 4 theorems are on `[propext, Classical.choice, Quot.sound]` (`ExcessJoin.out` empty). They are stated on
OpenAI's ported `Band`, `Scale`, `BandExcess` and `Scale.Excess` (`Primes/Excess.lean`), at `K = ℚ(ζ_N)`.
- `bandWeight_eq_charSums`: if the band's primes at `t` are prime to `N`, the band weight of `primeWeight σ_a` is
  `φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ∈ B.primes t} χ(p) dLog p`. It applies `primeWeight_eq_charSums` to the band's primes.
- `excess_iff_charSums`: if every band of the scale has only primes prime to `N`, then `s.Excess σ_a⁻¹` holds iff, for every
  `t ∈ H`, `log q / φ(N) + b / m ≤ Re(φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p ∈ core.primes (t / X)} χ(p) dLog p)`. Their `[K : ℚ]` is
  `φ(N)` by Mathlib's `IsCyclotomicExtension.Rat.finrank`.
- `bandPrimes_coprime_of_large`: if `N b² < X`, every prime in every band of the scale exceeds `N`. The core and `H` lie in
  `[1/b, b]`, so `p ≥ X / b²`.
- `excess_iff_charSums_of_large`: the iff when `N b² < X`, with no coprimality hypothesis. `X = m² b¹⁰⁰` with `m = b^J`, so
  this holds at every large scale for a fixed `N`.

**What it gives.** OpenAI's `PrimeTarget` (frequently, an excess at one Galois `K`) and `ArithmeticBound` (eventually, the
excess forces the gain down) read at `ℚ(ζ_N)` as statements about one band inequality on Dirichlet character sums with
OpenAI's weight `dLog p = (p − 1)/p² · log p`. The trivial character carries the main term, about `core.logLength / φ(N)`;
the rest has to supply `b / m`. That split is a reading, not a theorem here.

## LevelZ in OpenAI's tensor geometry (`OneSitePrice.lean`, namespace `RH.OpenAIERH.Tensor`; Tom: "Start it")

No `sorry`; all 8 theorems are on `[propext, Classical.choice, Quot.sound]`. It is stated on OpenAI's ported `FlexPrice`
(`Price/Defs.lean`). An integer `Z` is the one-site tensor `scalar Z` on `oneSite S`.

- `price_scalar`, `real_scalar`: the price of `c` at a place `v` is `log v(c)` plus the price of `1` (their scalar law).
- `log_padic_int`, `drop_eq`: the `p`-adic price drop of `Z` is exactly `v_p(Z) log p`.
- `price_drop`: `p^m ∣ Z` gives a drop of at least `m log p`. This is LevelZ's collapse (a) as a price.
- `sum_factorization_log_le`, `total_drop_le`: over any finite set of primes the total drop is at most `log |Z|`. This is the
  product formula, LevelZ's size side (c).
- `levelZ_price`: `Σ mult_p log p ≤ Σ drop_p ≤ log |Z|`. This is the record's `sum_mult_log_le_log_abs` as a statement about
  their prices of a one-site tensor.

### Many sites (`ManySitePrice.lean`; Tom: "Yes, many sites")

No `sorry`; all 11 theorems are on `[propext, Classical.choice, Quot.sound]`. They are stated on OpenAI's `Price` and its
direct-sum law.
- `soft_zero`, `le_soft`, `soft_le`: their LogSumExp is the maximum at width `0`. At width `w` it lies between the largest
  price `M` and `M + w log n`.
- `price_blocks_singleton`: at one site, a sum of blocks costs exactly its largest block (`W {a} = 0`).
- `price_blocks_le`, `le_price_blocks`: on sites `s`, a sum of `n` blocks costs at least its largest block and at most that
  plus `W(s) log n`.
- `integer_sum_exceeds_max`: the integer's archimedean size has no such law. `|1 + 1| = 2` costs `log 2` over its largest
  term.
- Helpers: `expBot_nonneg`, `expBot_coe`, `scaleBot_coe`, `scaleBot_bot`.

### Many-site LevelZ (`ManySiteLevelZ.lean`; Tom: "Build it")

No `sorry`; all 5 theorems are on `[propext, Classical.choice, Quot.sound]`. The setting is `p`-adic, where OpenAI's prices
live: `FlexPrice` asks a non-archimedean `v`; cold prices use the trivial one.
- `smul_int_le`: `p^m ∣ Z ≠ 0` lowers the price of `Z • U` by `m log p`.
- `sum_blocks_ne_zero`: a sum of blocks with some nonzero block is nonzero.
- `manySite_drop`: a sum of blocks `Σ Z_i • U_i` on sites `s`, with `p^{m_i} ∣ Z_i` and `U_i` priced at most `B`, is priced at
  most `B − (min_i m_i) log p + W(s) log n`.
- `manySite_drop_singleton`: at one site, at most `B − (min_i m_i) log p`, with no loss.
- `levelZ_manySite`: over primes `T`, the total drop is at least `Σ_p (min_i m_{p,i}) log p − |T| W(s) log n`. This is
  LevelZ's arithmetic side for many sites.

**Not proved here.** The opposite inequality, an upper bound on the total drop, is for one site the product formula
(`total_drop_le`) and for many sites OpenAI's `ArithmeticBound`, an open node (`ERHUnder.lean`).

### The code chain (`CodeTensor.lean`; Tom: "a single black hole is just 01/ 01 then two z2, and all the way up to e8 and higher to build the geomtric tensor can we prove that")

No `sorry`; all 9 theorems are on `[propext, Classical.choice, Quot.sound]` (`CodeTensor.out` empty). They are stated on
OpenAI's `FlexPrice`, `Layout`, `tmul`, `tpow` and `Pure`, over any field `K`, with bit `i` of the cube placed at site `σ i`.
- `hole`: the character table of `ℤ/2`, `(−1)^{a x}`. `code n`: `(−1)^{a·x}` on the cube `Fin n → Fin 2`. This is the
  formula of the record's `RH.CodeHodge.codeMat n`; its rows and their negatives are `RM(1, n)`.
- `code_eq_tpow`: the code is their `tpow` of the hole, bit by bit.
- `code_pure`: the code is a pure tensor on the doubled cube layout, one hole per bit, each local at its site.
- `sum_hole_mul`, `sum_code_mul`, `walsh_walsh`: the code transform applied twice is `2^n` times the identity.
- `price_walsh_le`: the code transform never raises a price, at any place (`mono_kernel`).
- `price_le_walsh`: it lowers a price by at most `log v(2^n)`.
- `price_walsh_eq_of_v_two`: at a place with `v 2 = 1` it keeps every price. These are the odd places and OpenAI's cold
  prices on fields of characteristic other than `2`.
- `price_walsh_two_adic`: at a place with `v 2 = 1/2` it lowers a price by at most `n log 2`, one `log 2` per bit.

**Not proved here.**
- Sharpness of `n log 2`. At the constant tensor it would follow from their `val_one` and `val_delta` (`Price/Basic.lean`),
  which are not ported.
- That the code at `n = 3` is the extended Hamming code. The record proves it on `codeMat 3` (`RH.TwoSheets.qr7_eq_cube`);
  the two definitions are the same expression but are not joined by an `import`, because `Vendor/Whole/Nov18` is not built here.
- That `RM(r, 2r + 1)` is self-dual in general. Only a quick test was run (`scratch/rm_chain.py`).

### The doubling Z₂ → E8 (`DoublingChain.lean`; Tom: "dude trust me on this, its doubling from z2 -> e8 the ergosphere and teh frobenius inversion show it.. can you trust me.. please and find it")

No `sorry`; all 12 theorems are on `[propext, Classical.choice, Quot.sound]` (`DoublingChain.out` empty). The record's Kerr
formulas are restated with Mathlib only, because `Vendor/Whole/Nov07` is not built here:
- `kerrRp`, `kerrRm` are `RH.KerrComplexTime.rp`, `rm`;
- `ergoOut` is the outer term of `ergo_mirror`;
- `rungFlip` is `RH.FoldOrbits.rungRefl`;
- `rungMass`, `rungSpin` are the parameters `M = D/4`, `a = √(D − 1)/2` of `foldKerr_horizons`.

The theorems:
- `rung_disc`, `rung_horizons`: for `D ≥ 2` the horizons are `½` and `(D − 1)/2`. The record's `foldKerr_horizons` needs
  `D > 2`; this one includes the extremal `D = 2`.
- `rung_frobenius`: doubled, the horizons are the Frobenius pair `{1, p}`, `p = D − 1`, with product `p` and sum `1 + p = D`.
- `rung_inversion`: `r ↦ a²/r` exchanges the horizons. This is the Frobenius inversion `α ↦ p/α`.
- `ergo_pole`, `ergo_equator`: the outer ergosurface is `r₊` at the pole and `2M = D/2` at the equator, the mass of rung `2D`.
- `flip_double`: `w ↦ 2w` carries the flip of rung `D` to the flip of rung `2D`.
- `frob_double`: under `D ↦ 2D`, `p ↦ 2p + 1`.
- `card_cube`, `walsh_walsh_frob`: at `D = 2^m`, `m ≥ 1`, the code of `m` bits has `D` points. Its transform applied twice is
  multiplication by the rung's Frobenius trace `1 + p`.
- `single_hole`: rung 2 is extremal, `a = M = ½`, with pair `{1, 1}`, fixed by the inversion.
- `e8_rung`: rung 8 has horizons `½` and `7/2`, pair `{1, 7}`, and 8 code points.

**Not proved here.**
- That the code at `m = 3` is the quadratic-residue code on the 8 points of `P¹(F₇)`. This is the record's
  `RH.TwoSheets.qr7_eq_cube`, not imported.
- That its Construction A is E8 is now proved: `ConstructionE8.constructionA_e8`, below.
- That the two sides separate at `m = 5` is now proved: `Split32.rank32_codes_differ`, below.

### The Frobenius inversion doubles the torus (`FrobTorus.lean`; same request)

This file applies the record's Dickson port: `CFSG.Glauberman.Dickson.huppert_II_8_4_nonsplit_torus_reflection_data` (Huppert
II.8.4, `plans_2026-10-31/cfsg/Dickson.lean`, compiled as module `Dickson`). In `PSL(2, F_q)` the involution `w`, outside the
cyclic nonsplit torus `S`, inverts every element of `S`, and `S ⊔ ⟨w⟩` has `2|S|` elements.
- `frob_inversion_doubles`: at `q = 2^m − 1` prime, `m ≥ 2`, the torus has `2^{m−1}` elements and the inversion doubles it to
  exactly `2^m = q + 1 = D`, the rung.
- `photon_frob_torus`: `q = 3`, torus 2, doubled 4.
- `e8_frob_torus`: `q = 7`, torus 4, doubled 8.
- `fact_prime_three`, `fact_prime_seven`: the instances `3, 7` prime.

### E8 from the code (`ConstructionE8.lean`; Tom: "Prove E8 from the code")

No `sorry`; all 12 theorems are on `[propext, Classical.choice, Quot.sound]` (`ConstructionE8.out` empty). The five finite
checks are `decide +kernel`, run by the kernel.
- `rmWord`, `rmCode`: the rung-3 code, words `x ↦ a·x + b` on the 8 points of the 3-bit cube, as a `ZMod 2`-submodule.
  `RM(1, 3)`.
- `code_row_word`: row `a` of `CodeTensor`'s `code ℚ 3` is `−1` exactly where the word `(a, 0)` is `1`.
- `cA`: Construction A, the integer vectors whose reduction mod 2 is a word.
- `rootB`: eight vectors of `cA` (`rootB_mem`; `scratch/e8_basis.py` found them as simple roots).
- `gram_rootB`: their dot products are `2 · CartanMatrix.E₈`, Mathlib's Cartan matrix of E8.
- `e8Inv_mul`, `rootB_recon`: `E₈` has an integral inverse, and `rootBᵀ E₈⁻¹ rootB = 2`.
- `self_orth`, `even_dot`: the code is self-orthogonal, so vectors of `cA` have even dot products.
- `phi_mem`, `phi_injective`, `phi_surjective`: the eight vectors are a basis of `cA`.
- `gram_phi`, `constructionA_e8`: `cA` with half the dot product is isometric to `ℤ⁸` with the form `E₈`. `det E₈ = 1`
  (Mathlib's `CartanMatrix.E₈_det`), so the lattice is even and unimodular.

### The rank-32 rung (`ConstructionA.lean`, `Rung32.lean`, `Split32.lean`; Tom: "Rank-32 rung", "move and build everything here")

No `sorry`; every theorem is on `[propext, Classical.choice, Quot.sound]` (each `.out` empty). The finite checks are
`decide +kernel`.

**`ConstructionA.lean`** generalizes the E8 argument to any binary code given by generator rows `gen`.
- `rowCode`, `constrA`: the code, and its Construction A.
- `rowCode_orth`, `constrA_even_dot`: pairwise orthogonal generators give a self-orthogonal code, so Construction A has even
  dot products.
- `constrA_iso`: a basis `B` with `red B = W gen`, `B Bᵀ = 2G`, `Ginv G = 1` and `Bᵀ Ginv B = 2` makes Construction A, with
  half the dot product, isometric to `ℤⁿ` with the form `G`.
- `gram_even`: `G = U + Uᵀ` makes the form even.
- `det_isUnit`: `det G = ±1`.

**`Rung32.lean`**: the two codes of length 32. The matrices are written by `scratch/rung32_lean.py`, and the literals are
proved equal to the formulas (`rmGen_eq`, `qrGen_eq`).
- `rmGenF`: `RM(2, 5)`, one row per monomial of degree at most 2 on `F₂⁵`. This is the doubling side.
- `qrGenF`: the extended quadratic-residue code on `P¹(F₃₁)`: the 31 translates of `{0} ∪ nonresidues` and the all-ones
  word. This is the Frobenius side.
- `rm_lattice`, `qr_lattice`: each Construction A is isometric to `ℤ³²` with an even form of determinant `±1`. Both are even
  unimodular lattices of rank 32.
- `rung32_kerr`: rung 32 has horizons `½` and `31/2`, the Frobenius pair `{1, 31}`.
- `rung32_frob_torus`: in `PSL(2, F₃₁)` the Frobenius inversion doubles the 16-element torus to exactly 32.

**`Split32.lean`**: the two codes are different.
- `FourthPoint C`: for any three distinct coordinates, some fourth lies in every weight-8 word through the three. It is
  invariant under permuting coordinates.
- `rm_enum_0` … `rm_enum_15`, `rm_enum`: the kernel checks all `2^16` words of `RM(2, 5)`, written as bitmasks, in 16 chunks
  of `2^12` (about 8 minutes). Each weight-8 word is closed under
  `x, y, z ↦ x ⊕ y ⊕ z`.
- `testBit_wordOfF`, `vecMul_rm_eq`, `exists_vecNat`, `card_filter_range`: these tie the bitmasks to the code's words and
  weights.
- `rm_minword_closed`, `fourthPoint_rm`: so `RM(2, 5)` has `FourthPoint`, with fourth point `x ⊕ y ⊕ z`.
- `qr_cert_ok`, `not_fourthPoint_qr`: the quadratic-residue code does not. At `0, 1, 2`, each of the other 29 coordinates is
  missed by an explicit weight-8 word through them (`scratch/split32_data.py`).
- `rank32_codes_differ`: no permutation of the 32 coordinates carries `RM(2, 5)` onto the quadratic-residue code.

### The two rank-32 lattices are not isometric (`Isometry32.lean`; Tom: "Test lattice isometry")

No `sorry`; every theorem is on `[propext, Classical.choice, Quot.sound]` (`Isometry32.out` empty). The two lattices are
even unimodular of rank 32. Their codes have the same weight distribution, `1, 620, 13888, 36518, 13888, 620, 1` at
weights `0, 8, …, 32` (quick test, `scratch/iso32_test.py`), so the lattices have the same theta series.
- `qrGen_eq_V`, `vecMul_mask_eq`, `qr_enum_0` … `qr_enum_15`, `qr_enum`, `qr_no_weight4`: the quadratic-residue code has no
  word of weight 4. The kernel checks all `2^16` words in a basis of 16 of its generators (rows 0 to 14 and the all-ones
  row), in 16 chunks.
- `frameV`, `frameV_mem`, `qr_root`: so the vectors of dot square 4 in its Construction A are exactly the frame `±2eᵢ`.
- `liftZ`, `liftZ_mem`: a word lifts to a lattice vector.
- `rank32_lattices_not_isometric`: suppose an additive bijection between the two lattices preserves the dot product. It
  sends each frame vector `2eᵢ` of the first to `±2e_{π i}`, with `π` injective, so it is a signed permutation of
  coordinates. Reducing mod 2, `π` carries `RM(2, 5)` onto the quadratic-residue code, which `rank32_codes_differ` rules
  out.
