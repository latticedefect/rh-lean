# ArithmeticBound, subtree A: the product formula for prices

Source: openai/math @ 0a7d702b, read at (a session scratchpad; refetch from openai/math @ 0a7d702b) `/private/tmp/claude-501/s/713670678081/scratchpad/oai_fetch/math/lean/OAI/NumberTheory/`.
Paths below are relative to that folder: `ERH/` = `ExtendedRiemannHypothesis/`, `Tr/` = `Transcendence/`. Read-only.

## 1. Definitions and statements

**Prices** (`ERH/Price/Defs.lean`). `FlexPrice S v` (37-51): `val L T : WithBot ℝ` on tensors `T : X → K` laid out by
`L : Layout S X`, with `val = ⊥ ↔ T = 0`, `val_tmul` (additive on `⊗`), `val_smul : val (c•T) = logBot (v c) + val T`,
`mono_kernel` (non-increasing under kernels with entries `v ≤ 1`), `ultra`. `Price W v` (54-60) adds the direct-sum law
`val L (Σ T_i) = soft (W s) (val L (T_i))` for blocks (`IsBlock`), `soft w c = w·log Σ exp(c_i/w)` (24-26).
`PlanePrice v = Price Flat.width v` (68). `ColdPrice K` (74-76) = a `Price Flat.width (trivAV K)` with
`hom : val (L.map (a•·)) T = a · val L T` (`a > 0`). Cold means trivial absolute value: `val (c•T) = val T` for `c ≠ 0`.

**Archimedean term** (`ERH/Price/ProductFormula.lean`). `archEu v T = √(Σ_x v(T x)²)` (50-51);
`Price.arch T = Σ_{w|∞} weight_w · log archEu w T` (55-56), `weight_v = deg_v / [K:ℚ]` (`Tr/Arith/Place/Defs.lean:186`),
`FinPlace.abv` normalised to extend `|·|_p` (`Defs.lean:108-121`).

**Thermal sample** `ColdPrice.Sample H i t v` (66-71), for `i : K →+* A`, `v : FinPlace K`:
`av : AbsoluteValue A ℝ`, `price : PlanePrice av`, `av_map : av (i x) = v.abv x ^ t`,
`upper : (∀ x, av (T x) ≤ 1) → price.val L T ≤ H.val L T`.

**`ProductFormulaAt H i`** (74-80), verbatim:
```
∀ {X} [Finite X] (L : Layout Plane X) {T : X → K}, T ≠ 0 → (∀ x, IsIntegral ℤ (T x)) →
  ∀ (s : Finset (FinPlace K)) {t : ℝ}, 0 < t →
  ∃ P : ∀ v : s, Sample H i t v,
    0 ≤ (∑ v : s, v.val.place.weight * ((P v).price.real L (i ∘ T) - H.real L (i ∘ T))) + t * Price.arch T
```
So it is not a sum over all places of one price: it is, for each integral tensor, a choice of one `t`-thermal price per
finite place in `s` (chosen after `T`, `s`, `t`), with weighted total drop `Σ_v w_v (H(T) − P_v(T)) ≤ t·arch(T)`.
`ProductFormula H` (83-84) = `ProductFormulaAt H i` for every number field `F` and every `i : F →+* A`.
`Price.LocalProductFormula` (88-90): for every number field `F ⊂ ℂ` with `Complex.I ∈ F`, `∃ H : ColdPrice F,
H.ProductFormulaAt (RingHom.id F)`.

**Top-level.** `Price.localProductFormula : LocalProductFormula :=
Envelope.localProductFormula_of_height Price.Height.exists_price` (`ERH/Price/Global.lean:13-14`).
`ColdPrice.exists_pf (A) [Field A] [CharZero A] [Algebra.IsAlgebraic ℚ A] : ∃ H : ColdPrice A, H.ProductFormula :=
Price.localProductFormula.global` (`Global.lean:20-23`).

**`global`, `restrict`.** `ColdPrice.global H i : Pricing (𝓞 K) A := H.pricing.comp (i.comp (algebraMap (𝓞 K) K))`
(`ERH/Activation/Sample.lean:23-24`): `H` with trivial `av`, evaluated on integers through `i`.
`Sample.pricing` (38-39) does the same for a sample through `v.toWhole`. `ColdPrice.restrict P i : ColdPrice K`
with `val L T := P.val L (i ∘ T)` (`ERH/Price/Restrict.lean:45-51`, via `Price.restrict` 20-42);
`ColdPrice.restrict_center` (`ERH/Label/Restriction.lean:35-38`) says the center is unchanged.

**Residue.** `ProductFormulaAt.exists_reduction` (`ERH/Price/Residue.lean:28-31`): for surjective `ρ : 𝓞 K →+* F`,
`∃ J : ColdPrice F, ∀ L (T : X → 𝓞 K), J.val L (ρ ∘ T) ≤ H.val L (fun x => i (T x))`. Proof (32-43): `v := ker ρ`; take a
sample at `t = 1` (`sample_nonempty`, `ERH/Price/Sampling.lean:18-24`, from the PF applied to the one-entry tensor `1`);
then `Price.exists_residue` (`ERH/Price/Tangent.lean:308-314`): the positional tangent at total collapse,
`tangent = inf_{a>0} a⁻¹ · p.val (L.map (a•·)) (i∘T)` (50-51, 80-81), descends to residue tensors and is a `ColdPrice F`;
then `Sample.upper`. Only existence of samples is used, not the inequality.

`arithmeticBound` (`ERH/Activation/Theorem.lean:109-123`) takes `H` from `exists_pf` at `AlgebraicClosure ℚ`,
`i = IsAlgClosed.lift`, returns `H.restrict i` and `J` from `residue (hPF i) Q.res`.

## 2. Proof of `exists_pf`, as mathematics

**A. Arithmetic input (not proved here).** `TensorHeight.HeightObstruction` (`Tr/Schanuel/TensorHeight/Obstruction.lean:13-15`):
for each number field `K ⊂ ℂ` with `i ∈ K`, a `Flat.Profile v` that is `Tight`, `Conic`, and satisfies
`ThermalPrice.Height K v` (`Tr/Schanuel/ThermalPrice/Height.lean:28-38`): no nonzero integral `T` admits, for all large
`n`, for every embedding `σ` a decomposition `T^⊗n = E + cheap` with `‖σ∘E‖₂ ≤ e^{n a_σ}` and a dyadic one with
`E ∈ 2^{k}·(odd)⁻¹·ℤ̄`, `2^{-k} ≤ e^{nb}`, when `Σ_σ (a_σ + b) < 0` ("cheap" = profile ≤ `exp(n(ice − δ))`). It is proved by
`ERH/Price/TensorHeight.lean:47-52` from `HeightObstruction.of_estimates` (`Existence.lean:19-23`: `Cube.Amplification`,
`fence_square`, `fence_plane`, `height_of_fence`) and the assembly nodes `TensorPrice.of_estimates`,
`TransferLaws.assemblyStep`, `RobustPrice`, `PriceGeometry`, `NoCrossing` (Diagonal/Tropical/WireGeometry). I did not read
that tree beyond those statements.

**B. One cold price per field with the height property** (`ERH/Price/HeightProfile.lean`, `Height/Obstruction.lean`).
1. `cold v` (HeightProfile 120-135): `H.val L T := log (v.ρ L T)` on `ℂ`; restricted to `K` (`exists_of_heightObstruction`,
   182-186). `tpUpper` (139-147) from `Tight.good.tp`.
2. `archOnly` (149-178): `ThermalPrice.Height` with `a ≡ −1`, `b = 0` gives `ArchOnly H`
   (`Height/ArchOnly.lean:17-22`): no integral `T ≠ 0` has, for every `n`, `T^⊗n = E + Z` with `archEu_w E ≤ e^{−n}` at every
   infinite place and `H(Z) ≤ n(H(T) − 1)`. The dyadic side is trivial: take `E = T^⊗n` (integral, `k = 0`).
3. `archOnly_height` (Obstruction 231-279) proves `ColdPrice.height` (`Height/Spec.lean:25-33`): if, frequently in `n`, for each
   `v ∈ s` some `Z_v` has `H(Z_v) ≤ n(H(T) − δ)` and `|T^⊗n − Z_v|_v ≤ e^{n a_v}`, then
   `Σ_{v∈s} w_v a_v + arch(T) ≥ 0`. Argument by contradiction with rates `r(∞_w) = log archEu_w T`, `r(v) = a_v`, mean `< 0`:
   (i) `glue` (`Height/Arithmetic.lean:110-139`, CRT via `FinPlace.integral_cutoff`, `Tr/Arith/Place/Approx.lean:98`):
   `Z = Σ d_v • Z_v` approximates `T^⊗n` at all finite places at once (outside `s` within `1`, by integrality), price
   `≤ n(H(T) − δ) + width(S) log|s|` (`val_sum_le`, `ERH/Price/Sum.lean:125`); (ii) `Pair.amplify` (105-133): split the
   `m`-th power by number of `Z` factors at threshold `θ` (`tpow_split`, `low`, `high`, `Height/Amp.lean:51-67`); `high`
   is cheaper by `θ·gap − toll` per factor (`val_high`, 132-154, `toll S = width S · log 2`), `low` is small at finite
   places (`fin_low`); (iii) `rescale` (`Arithmetic.lean:36-71`, Minkowski `exists_small_scalar`,
   `Tr/Arith/Gauge/Minkowski.lean:87-90`, cost `|log disc K|/[K:ℚ] + 1`) makes `c(T − Z)` integral with `|c|_w` small at
   infinity; (iv) `Pair.endgame` (143-183) amplifies `cT − cZ` again (`arch_low`) and contradicts `ArchOnly`.

**C. Thermalization: height ⇒ `ProductFormulaAt id`** (`ERH/Price/Envelope/*`, `thermalize`, `Close.lean:44-49`).
4. `Setting` (`Score.lean:39-44`): `H`, `height`, `s`, `t`. At `v ∈ s`, `av = |·|_v^t` (62-67).
5. `Points H av` (`Admissible.lean:43`): flex prices below the raw cost `H + logSup_av` (`BelowCost` 34-36, `cost`
   `Cost.lean:97`) with the sharp soft-sum fold at `width s`; compact (45-56). `upper` (62-65): below cost ⇒ `≤ H` on
   `av`-integral tensors.
6. `exists_approx` (124-152): for each `T` some point `p` with, for all `δ > 0` and large `n`, a `Z` with
   `H(Z) ≤ n(H(T) − δ)` and `logSup_av (T^⊗n − Z) ≤ n(p(T) − H(T) + 2δ)`. Built by `exists_minorant`
   (`Minorant.lean:271`): subadditive hull in exponential units, then a multiplicative eigenvector in its orbit cone
   (`OrbitCone.extract`, `Extract.lean:61`; `Tr/Schanuel/ThermalPrice/Eigenvector.lean:211` `Extract.find`), and `split`
   (96-120) keeps the large-norm summands.
7. `win` (`Score.lean:140-166`): the score `Σ_v w_v (p_v(T) − H(T)) + t·arch T` is `≥ 0` at that point: apply `height`
   with `a_v = (gap_v + 2δ)/t`, let `δ → 0`. Scores are an additive monoid under `⊗` (`score_tmul` 108-117).
8. `exists_wire_tight` (`Wire.lean:210`): `ScoreSystem.saturate` (`Tr/Schanuel/ThermalPrice/CompactSelection.lean:84-103`) with
   plane translations acting on points gives a winning point at which every wire balance is `0` (wire balance is a
   spendable penalty: `wire_chain` 170, `wire_penalty` 191), i.e. `p_v(wire a b) = H(wire a b) = dist(a,b) log|X|`.
9. `le_shared` (`Relay.lean:132-163`): wire-tight + `tpUpper` ⇒ shared labels priced `≥ width(s) log|I|`; this gives the
   direct-sum lower bound, so `upgrade` (`Close.lean:23-31`) turns the point into `PlanePrice av`s, which are the samples.

**D. Ultralimit to `ℚ̄`** (`ERH/Price/Descent.lean`, `Limit.lean`).
10. `from_subfield` (Descent 89-118): PF at `F` tests tensors over `K ⊂ F`: on each fibre `w | v` keep the sample of largest
    price; `Σ_{w|v} w_w = w_v` (`weight_above` 83-86); `arch` is extension-invariant (`arch_map` 73-75).
11. Stages = finite `IntermediateField ℚ ℂ` containing `i`, directed (262-281); `u = Ultrafilter.of atTop`; `project σ`
    (`σ : A →ₐ ℂ`) maps `A` to each stage, eventually a ring map on each number field (`Grows`, `grows_project` 287-296).
12. `cold_limit` (Limit 228): `H.val L T := lim_u p_s.val L (project ∘ T)` exists (values bounded by entries plus
    `W(s) log|X|`, `price_limit` 188) and is cold.
13. `Grows.sample` (Descent 204-224): stage samples' absolute values stabilize on each `x` (finitely many values of a
    number-field element over all places, `finite_range` 168), giving `av` on `A` (`track_of_stable`); prices converge
    (`price_limit`); `upper` passes to the limit. `Grows.pf` (227-253) passes the finite sum to the limit.

So `H` on `ℚ̄` is an ultralimit of `log v_F.ρ` (tensor profiles from the Schanuel library, one per stage field), pulled back
by one embedding `ℚ̄ → ℂ`. It is not built from the places of `ℚ̄` and not a limit in `t`.

## 3. Where plane position, width, height and archimedean size enter

- Positions: `Layout Plane X`. Every `PlanePrice` is translation invariant (`Price.translation`,
  `ERH/Price/Joint/Convex.lean:59`) and jointly convex in placement (`convexOn_real`, 18-30); `ColdPrice.hom` is scaling.
  Translations are the action in step 8. Collapse `L.map (a•·)`, `a → 0`, defines the residue price (Tangent).
- `Flat.width s` (`Tr/Tensor/Flat/Defs.lean:30-33`, Gaussian mean width): the soft-sum width in `Price.direct`; wires cost
  `dist(a,b)·log|X|` (`val_wire`, `Wire.lean:98`); shared labels `width(s) log|I|`; the costs `toll S`,
  `width S · log|s|` in step 3; the fold in `Admissible`.
- `WidthLE x h` (`ERH/Primes/Digit/Defs.lean:28-29`): `‖σ x‖ ≤ e^h` at every embedding. It does not enter the PF proof. It
  enters the PF's use: sensor outputs `S.z j l` (`Activation/Sensor/ProductFormula.lean:417`, `charged_generic` 352-368),
  lowered by `c/M·(h + R)`, and `Arch.pf_sensor` (`Activation/Arch/Sensor.lean:115-128`) turns it into the arch bound.
- Archimedean: `t·arch T` in the PF; `archEu ≤ e^{−n}` in `ArchOnly`; `cost K` (Minkowski) in `rescale`;
  `arch_words` (`Activation/Arch/Word.lean:44-49`) bounds `arch T ≤ nC + d` for the sector tensor in `pf_pressure`
  (`Activation/Arch/ProductFormula.lean:89-144`), which applies `ProductFormulaAt` to one near-optimal integral sector
  (`pf_view` 31-59). `pf_price` / `pf_bar` / `law.pf` (`Sensor/ProductFormula.lean:425-498`) then send `t → ∞` with
  parameter `c/t`.

## 4. Against our `OneSitePrice.lean` and `ManySiteLevelZ.lean`

**One site.** Take `K = ℚ` (all weights `1`: `deg = 1`, `[ℚ:ℚ] = 1`), `T = (Z)` on a one-entry layout. `val_one`
(`ERH/Price/Basic.lean:141`) gives `H(1) = P_p(1) = 0`; cold `val_smul` gives `H(Z) = 0`; the sample's `val_smul` gives
`P_p(Z) = t log|Z|_p`; `arch T = log|Z|`. The PF reads `t Σ_{p∈s} v_p(Z) log p ≤ t log|Z|`: our `total_drop_le` times `t`,
with the drop measured against `H` instead of against `P(1)`. The samples carry no information at one site.

**Many sites: what the PF gives (upper bound).** For `K = ℚ`, nonzero integer tensor `T` on `L : Layout Plane X`, finite set
`s` of primes, `t > 0`: there exist samples `P_p` (`PlanePrice` for `|·|_p^t`, `≤ H` on `p`-integral tensors) with
```
Σ_{p∈s} ( H.real L T − P_p.real L T ) ≤ t · log ‖T‖₂ ,   ‖T‖₂ = (Σ_x T(x)²)^{1/2}.
```
General `K`: `Σ_{v∈s} (deg_v/[K:ℚ]) (H(T) − P_v(T)) ≤ t Σ_{w|∞} (mult_w/[K:ℚ]) log ‖T‖_{w,2}`. No width term appears.

**Joining with `levelZ_manySite`.** For `T = Σ_i Z_i • U_i` (blocks on sites `S`, `L.supp ⊆ S`, `U_i` integer-valued,
`Z_i ≠ 0`, `n = |I|`), `B_p := H.real L T` is a valid block bound: `P_p(U_i) ≤ H(U_i)` (`Sample.upper`), `= H(Z_i•U_i)`
(cold), `≤ soft(width S, …) = H(T)` (`le_soft`, `ERH/Price/Soft.lean:215`; `H.direct`). Then at `t = 1`:
```
Σ_{p∈s} (min_i m_{p,i}) log p − |s|·width(S)·log n  ≤  Σ_{p∈s} (H(T) − P_p(T))  ≤  log ‖T‖₂ .
```
At general `t` (after restating `smul_int_le` for `|·|_p^t`, drop `t·m log p`) the width term is divided by `t`.
My observation, not theirs: the outer inequality is weaker than the entrywise fact that every nonzero entry of `T` is
divisible by `∏ p^{min m}`. The PF's content lies in tensors whose sample price falls below what entry divisibility
explains (`T^⊗n` close to a cheaper tensor), which is what `ColdPrice.height` bounds.

**What stating it on our objects takes.**
1. A reference cold price `H : ColdPrice A` with `ProductFormulaAt H i`, `i : ℚ →+* A`: our files price against per-prime
   `B_p`, not against `H`. `exists_pf` supplies `H` at `A = AlgebraicClosure ℚ`; I did not check whether its root
   (the `assemblyStep` nodes under `heightObstruction`) uses any axiom.
2. `FinPlace ℚ ≃ Nat.Primes` and `(v : FinPlace ℚ).abv = Rat.AbsoluteValue.padic p`. Their `abv_resPrime`
   (`Tr/Arith/Place/Value.lean:134-136`) gives `abv p = p⁻¹`; I found no equality with `Rat.AbsoluteValue.padic` in the files
   grepped.
3. Restrict each sample from `A` to `ℚ`: `Price.restrict P.price i (av_map …)` at `t = 1` (`rpow_one`) gives
   `PlanePrice (padic p)` on `ℚ`, i.e. `Price Flat.width _`, our `W := Flat.width`, `S := Plane`.
4. `IsBlock` and `L.supp ⊆ S` for `H.direct`; integrality of `U_i` for `upper`.
5. The quantifier: the PF gives `∃ P` per `(T, s, t)`; `levelZ_manySite` is `∀ P`, so it applies to those `P`.

## 5. Not read

- `Tr/Schanuel/TensorPrice/*` (except `Laws` class header), `Tr/Schanuel/Cube/*` (only `Amplification`, `Square` defs),
  `Tr/Schanuel/TensorHeight/*` except `Obstruction`, `Existence`, `Plane` (read) and the defs `FiniteObstruction`, `AtMost`,
  `tax`, `LocalBound`, `fence_square` statement; `ThermalPrice/Move`, `Operator`; `Eigenvector` beyond header and `find`.
- `Tr/Arith/Geometry/Transference.lean` (only `TransferLaws` in `Transfer.lean`); `Tr/Arith/Gauge/*` except `HasMean`
  (`Basic.lean:110-112`) and `exists_small_scalar`; `Place/Budget`, `RelativeLemmas` (names only), `Place/Product` beyond
  `product_formula`, `weighted_comap`, `sum_weight_comap`; `Approx` beyond `crt`, `integral_cutoff`.
- `Tr/Shared/MvPolynomial/*`: not read; used by `Activation/Arch/Summable.lean` (`pf_bose`), not by the PF proof.
- `Tr/Tensor/Diagonal/*`, `Robust`, `Tropical`, `WireGeometry`, `Flat/Upgrade` (relay `Chain`, `far`), `Flat/Profile`
  (`Tight`, `Conic`): not read.
- `ERH/Price/Tangent.lean` 120-307 (by lemma name only); `Minorant.lean` 80-130 private `rate` lemmas skimmed;
  `Hull.lean` statements only; `Sum`, `Basic`, `Soft`, `Direct`: only the lemmas cited.
- `ERH/Activation/Arch/{Bose,Summable}.lean`, `Sensor/{Tent,Mask,Read,Defs}.lean`, `Pressure/*`: statements cited only.
