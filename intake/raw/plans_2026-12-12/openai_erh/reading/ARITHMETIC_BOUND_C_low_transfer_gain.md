# ArithmeticBound, subtree C: low sensors, transfer, gain

Source: openai/math @ 0a7d702b (Dec 12, 2026), read-only. Paths are relative to
`lean/OAI/NumberTheory/ExtendedRiemannHypothesis/` unless they start with `Pressure/`, `Primes/`, `Price/`
(same root). Nothing here was built or run; `#print axioms` was not run on any name below.

## 0. Where subtree C enters `estimate` (`Activation/Theorem.lean:65-102`)

`gain H J V lows y = (J.center (V.withFinal lows y) - H.center V - charge lows) / n` (`Comparison/Gain.lean:62-64`).
`estimate` closes with `linarith only [hS, hT, bound]` (`Theorem.lean:102`) from three inequalities:

| step | source | inequality |
|---|---|---|
| `hS` | `LowSensors.Law` (this subtree), `Theorem.lean:88` | `S.bar V P ≤ P.price.center V + charge lows + n` |
| `hT` | `High.Law`, `High/Statement.lean:43` | `T.bar ≤ S.bar + 3 * n` |
| `bound` | `Extraction.Law.extract … 1`, `Theorem.lean:77,97`; `Extraction/Statement.lean:44` | `J.center (V.withFinal lows (g • y)) ≤ T.bar + n * 1` |

`withFinal_conj` (`Theorem.lean:35`) removes the Galois twist `g` from the left side. Summing:
`J.center ≤ H.center V + charge + n + 3n + n`, so the gain per lane is at most **5 = 1 (low) + 3 (high) + 1 (extraction ε = 1)**.
The low law also hands High its hypotheses: `hc : S.Charged V P (n * (m^2 * b^60))`, which is `n * High.budget s`
(`High/Parameters.lean:19`), and `cert : ∀ h j, High.Eligible s h⁻¹ V S (h • y j)`; and hands Extraction `cover`.
`Gain.Law` is not used in `estimate`; it is an instance consumed by `High.law` (`High/Bridge.lean:116`, applied at
`:108`).

`arithmeticBound` (`Theorem.lean:109-123`) installs `Mask.law` (`Pressure/Mask/Theorem.lean:15`, `:= @law_of_bose Bose.law`),
`LocalData.envelope` (`Pressure/Theorem.lean:25`, `:= @envelopeLaw Mask.law phaseLaw`), `Sensors.law`
(`Activation/Sensor/ProductFormula.lean:475`), `Gain.law` (`Activation/Gain/Final.lean:137`), and
`LowSensors.law Transfer.transfer` (`Low/Final.lean:85`, `Transfer/Main.lean:86`). All are theorems, none is a hypothesis.

## 1. Statements

**`LowSensors.Law`** (`Activation/Low/Statement.lean:24-35`). For every number field `K`, digit prime `Q`, `ScaleParams sa`, `C : ℕ`,
eventually along `Scale.large Q.q sa`, for every pricing `P : Pricing (𝓞 K) A` and every `Admissible Q s C V lows y`, there is
`S : Sensors (𝓞 K) E` with
1. `S.bar V P ≤ P.price.center V + charge lows + n`;
2. `S.Charged V P (n * ((s.m)^2 * (s.b)^60))`;
3. `∀ i, S.Covers (lows i).x Q.q (lows i).v`;
4. `∀ (h : Gal(K/ℚ)) j, High.Eligible s h⁻¹ V S (h • y j)`.

**`Transfer.Theorem`** (`Activation/Transfer/Statement.lean:27-38`). Data: `T : Bose R L X` (`X` finite), a surjection
`π : R →+* k` onto a field with `π x = 0 → (p : R) ∣ x`, a label signal `z : L → R`, tags `n ≤ m`, a compact `D ⊆ Momentum`, a
continuous positive gap `g` on `D`. If for every `P ∈ D`, every `A : SpectralAlgebra k m` and `φ : (L → k) →ₐ[k] A` that
*respects* the certificates of `T` (each `T.Tag p i (Signal.C y) f` forces `A.Pass i (φ (π ∘ y)) Q` wherever `g P < f.eval Q`)
has `A.Pass n (φ (π ∘ z)) P`, then `T.VTag p n z (fun f => ∀ P ∈ D, g P < f.eval P)`: after any embedding and for every `ε > 0`
there is a mask program (`Bose.Path`, `Gain/Path.lean:26`) of normalized cost `≤ ε` and a tag-`n` certificate whose profile
clears `g` on all of `D` (`Gain/VTag.lean:23-27`).

**`SpectralAlgebra k m`** (`Transfer/Defs.lean:60-83`): a `k`-algebra with closed failure spectra `spec i x ⊆ Momentum`,
`spec 0 = ∅`, monotone in `i`, saturating at `m`, `spec m x = ∅ ↔ x = 0`, `spec m 1 ⊆ {0}`, subadditive, scalar-stable; the
**product axiom** (failure of `x*y` at tag `i` at `P` gives `X SumsTo Y = P` with `X ∈ spec (a+1) x`, `Y ∈ spec (b+1) y`,
`a, b < i`, and `a + b < i` unless `X = Y = 0`); and **splitting** across every affine cut `⟪u,·⟫ = b` by linear maps `L + R = id`
with spectra on the two closed sides. `Momentum` (`Defs.lean:25`) is the closure of `x ↦ (u ↦ ⟪u, x⟫) : Plane → (Plane → EReal)`,
a compact Hausdorff space (`Transfer/Momentum.lean`).

**`Gain.Law`** (`Activation/Gain/Statement.lean:47-57`). Given a product-formula cold price `H`, old sensors `S` with
`S.Charged V (H.global i) U`, new sensors `T` with `WidthLE (T.z j l) h`, each tent inside a window `(d j, u j)` below `peak`,
and `Gains S V (T.z j) (T.tent j) (d j) (u j) (h + r)`:
`(r/2) * ((S ++ T).bar - S.bar) ≤ peak * (U + 4 * exp (-(r/2)) * ∑ j, 1 / d j)`.
`Gains` (`Gain/Statement.lean:34-44`): for every horizontal `s ∈ [d, u]` there are finitely many places `D` and tags `n v ≤ p_v`
with `goal ≤ ∑ v ∈ D, v.place.weight * (n v * dLog v.resPrime)` and a `VTag` at tag `n v` on `v.toWhole ∘ z` whose profile
exceeds the tent `t.W` by a uniform `δ` on a log-neighbourhood of `s`.

**`Sensors.Law`** (`Activation/Sensor/Law.lean:47-79`): `tendsto` (price converges along `barFilter`), `mono`, `convex` in a
common lowering, `exists_charged`, and `pf`, the product-formula comparison with intercept penalties (`:65-79`).

## 2. Proofs as arguments

### 2a. What a low sensor is, and how the charge is paid (`Low/*.lean`)

1. A `Low Q E` (`Comparison/LowSignal.lean:39-57`) is a label signal `x : E → 𝓞 K` with log width `h`, a holding cell
   (polytope) `cell`, a frequency `Band` `S` that is `Fundamental Q.q` (covers `ℝ_{>0}` under `q^ℤ` and has log length `log q`,
   `Primes/Band.lean:41-46`), a frequency floor `s`, and a destination depth `v`. Its residue copy goes to the site `v • axis`
   with value `Q.res ∘ x` in `ZMod q` (`LowSignal.lean:66-69`).
2. `charge a = log q * ∫ max (v * P 0 - cell.support P) 0 ∂angular` (`LowSignal.lean:72-73`). `Low.charge_eq`
   (`Comparison/Charge.lean:16-19`) rewrites it as `log q * ((cell ⊔ seg dest).width - cell.width)` via
   `Cell.width_sup_seg_sub` (`Price/Geometry/Width.lean:95`): log alphabet size times the Gaussian-width increase from adjoining
   the destination.
3. A resolution `r : Resolution` is `η ∈ (0, 1/16]` (`Low/Tune.lean:28-31`). Sensors are straight tents `Tent.near`
   (`Low/Near.lean:22`, profile `W s = a s - C |s - S|`) centred on a logarithmic net of mesh `η²` in each band interval
   (`Low/Net.lean:40-41,66,101-102`), slope `(1 + 4η) v`, steepness `v/η`. `Resolution.sensors` (`Low/Reach.lean:63-66`) puts
   one such tent on `(lows i).x` for every net point of every low signal.
4. Reach: every `y` log-`η²`-close to the band gets a tent with `v * y ≤ W y` (`Net.lean:116`, `Reach.lean:68`).
   `Reaches.covers` (`Reach.lean:52-56`) turns this into `S.Covers x q v` using that the band is a fundamental domain for `q`.
5. Support: a tent is nonnegative only within log distance `4η` of the band (`Net.lean:125-132`). `widen` (`Low/Allowance.lean:26-69`)
   restricts a homogeneous allowance `f` to the widened strips; `shell_integral` (`Angular/Radial.lean:177`) gives
   `∫_strip f d radial = (log-length of strip) * ∫ f d angular`, so the total is `(logLength + card * 8η) * ∫ f dangular`.
6. Installation (`Low/Accounts.lean:110-140`): take `f = excess cell ((1+4η) v)`. Then each tent satisfies
   `W (P 0) ≤ cell.support P + g P` with `∫ g d radial ≤ charge + 1/B`; the slope inflation costs `≤ 4ηB` by `mass_add`
   (`:58-73`, using `∫ max (P 0) 0 dangular = 1`), the widening costs `D * mass ≤ D * v`, and `Tuned.cost_error` absorbs both.
7. Pricing (`Low/Expense.lean:117-127`, `cost`): `Sensors.grouped` (`:52-80`) is the envelope bound `Bose.normPress_le_budget`
   (`Pressure/Mask/Envelope.lean:156`) with one allowance per low signal, against the empty sensor family. The reference read is
   `cell.support`: `V.center.HoldsOn cell x` (`LowOK.holds`) gives a tap at each vertex, and their sup is the support function
   (`read_support`, `Expense.lean:95-98`). So `S.bar ≤ center + ∑ (charge_i + 1/B) ≤ center + charge + n`, the last step because
   `card ι ≤ n B` (`error`, `:102-104`).
8. Archimedean charge (`Expense.lean:131-153`, `charged`; `Accounts.lean:164-213`, `lower`): lowering every low tent by
   `α (h + 3b)` loses at most `α b² budget`; the key inequality `double` (`Accounts.lean:150-161`) says that where a tent beats the
   support, the excess at twice the depth is `≥ s v / 4`. Entropy per sensor `exp(-3b)/(s/2)` sums to `≤ n` (`entropy`,
   `Accounts.lean:217`; `entropy_sum`, `Expense.lean:106`). With `ample` (`Final.lean:70-82`) the allowance is
   `n * m² * b^60`.
9. `Resolution.eventually_tuned` (`Tune.lean:45-75`) chooses `η = exp(-b)` and `B = b^d`; all error terms are polynomial times
   decaying exponential. In `law` (`Final.lean:85-99`) `L = log q`, `B = m^C` (since `m = b^J`).

### 2b. Eligibility: from admissibility to certificates (`Low/Final.lean:23-68`, `Low/Test.lean`)

1. `High.Eligible s g V S z` (`High/Eligible.lean:27-33`) asks, at every place `v` with `IsFrob v g` and `p_v > m`, and every `x`
   with `x * p_v` in the core band, for `VTag p_v m (v.toWhole ∘ z)` with profile `≥ (3/4) y 0` for `y 0` log-close to `x`.
2. `eligible` applies `tr` with `R = v.whole` (valuation ring at `v`), `k` its residue field, `π = residue`. The kernel
   hypothesis is `FinPlace.resPrime_dvd_whole` (`Low/Local.lean:40`): at an unramified place, residue zero implies divisible by
   `p`. `D` is the compact strip of momenta with horizontal coordinate in `[x e^{-ρ}, x e^{ρ}]`, gap `(3/4) μ` (`Final.lean:37-58`).
3. The transfer hypothesis (every respecting spectral algebra passes tag `m` at each `P ∈ D`) is `pass` (`Test.lean:105-141`):
   dilate momenta by `μ` (`Momentum.dilation`, `Low/Dilation.lean:53`; `A.normalize`) so the horizontal coordinate becomes 1
   and the gap 3/4, twist reduction by `h` (`red := residue ∘ toWhole ∘ h`), and invoke the **admissibility hypothesis**
   `Admissible.tag` (`Comparison/Gain.lean:57-59`), which states that outputs pass tag `s.m` at `P.s = 1` in every `Good` tag
   test. `Good` needs (i) availability: holdings give reads `⟨u, 0⟩`, hence `Pass` above the dilated gap; (ii) low first tags:
   `first` (`Test.lean:78-101`) uses `Sensors.Has.frobTag` (`Low/Frob.lean:50-54`) to turn the low sensor on `x` into a tag-1
   certificate on `h • x` with profile `t.W(p ·)/p`, which reaches the destination coordinate `v · μ · x'`.
   `q_ne` (`Test.lean:67-74`) uses `p_v > m ≥ q` so `q` is a unit in the residue field.

### 2c. The transfer theorem (`Activation/Transfer/*.lean`)

1. By contradiction (`Main.lean:86-107`): suppose no cheap program certifies tag `n` with profile clearing `g` on `D`.
2. **Stages.** For each depth `d`, finite cut set `C`, finite label set `F`, `build_chain` (`Pools.lean:142-155`) produces, at
   total program cost `< ε`, a chain of finite pools of signals closed to depth `d` under `-, +, *` and under **resolution**: a
   decomposition of each signal into pieces localized to the sign cells of `C` (`Resolution`, `Cell.lean:129-132`). Each
   resolution is one mask: `WallMask.exists_cheap` (`Wall.lean:213-232`) builds steep convex walls around every sign cell; by
   dominated convergence against a measure dominating all `bose t` (`cheap_index`, `:156-211`) its cost is `≤ ε`.
3. **Failure point.** Since no certificate clears `g` on `D`, `compact_tag` (`Gap.lean:27-45`, finite subcover by `sup` of
   certificates) gives a `P ∈ D` where *every* tag-`n` profile is `≤ g P` (`Main.lean:49-53`).
4. **Spectra at a fixed gap** `G = g P` (`Gap.lean:66-126`): `spec i x = {Q | every tag-min(i,m) profile f of x has f.eval Q ≤ G}`.
   Axioms: subadditivity from `Tag.add`; `spec m 1 ⊆ {0}` from taps of the constant 1; **`spec_kernel`: if `π ∘ f = 0` then
   `p ∣ Signal.C f` (`kernel_signal`, `:94-99`) and `Tag.dvd` gives a certificate of every height, so the spectrum is empty
   (`:126`).** This is where the p-adic collapse enters the transfer.
5. **Approximate product axiom** on resolved signals (`Cell.lean:171-197`): pick pieces `u s`, `v t` of the factors;
   `first_tag` (`Gap.lean:147`) locates each factor's first nonempty spectrum `a+1`, `b+1`; `count` (`Gap.lean:161-175`) uses
   `Tag.mul_add` (the paired-phase rule, `Pressure/Tag/Defs.lean:49-54`) to force `a + b < i` when a piece is off-centre; `locate`
   (`Cell.lean:116-124`) uses the infimal convolution tapped on the product (`conv_bound`, `:55-76`) to place the factor momenta
   in the right cells with `X' SumsTo Y' = P`.
6. **Limit** (`Compactness.lean:352-372`): index stages by `ℕ × Finset cuts × Finset labels` with an ultrafilter (`exists_net`,
   `:108-133`; thresholds shifted by `1/(i+1)` so no cut passes through 0); take the ring of bounded-complexity sequences
   (`Net.ring`, `:156`), spectra as ultralimits of sets (`ulim`, `Ulim.lean:19`), splittings from stage splittings
   (`Net.split`, `:223`), the exact product axiom because cut cells shrink (`eq_of_close`, `:271`; `product`, `:306`). Quotient
   by the null ideal `{x | spec m x = ∅}` (`Raw.lean:129`, `descend`, `:279`) gives a `SpectralAlgebra k m` with label spectra
   unchanged, a failing point `P ∈ D`, and the respect constraints (closed, so they pass to the limit).
7. That algebra contradicts the test hypothesis (`Main.lean:105-107`).

### 2d. The gain (activation) bound (`Activation/Gain/*.lean`)

1. `thermal` (`Final.lean:116-134`) proves `Thermal` (`Gain/Thermal.lean:37-44`): if each new sensor's loss from `plus` to `minus`
   tent is `Covered` (`Thermal.lean:24-33`: at every point of loss some tag `n_a ≤ p` pays `c * n_a * dLog p` with margin `δ`),
   then the thermal price at `v` of `S ++ T` is at most the cold bar of `S ++ T[minus]` plus `ε`. Steps: realize all virtual tags
   in one cheap path (`VTag.realize`, `Gain/VTagLift.lean:24`); build `LocalData` with `π^{p-1} = -p`, `beta = c * dLog p`
   (`datum`, `Final.lean:56-75`); apply `LocalData.EnvelopeLaw.compare` (`Pressure/Exchange/Law.lean:41-48`) with
   `TagCover` (`:29-36`); return along the path (`Bose.Path.compare`); `balance` (`Final.lean:32-51`) is
   `Bose.normPress_sum` (`Pressure/Mask/Reindex.lean:157`), the additivity of normalized pressure over concatenated mask families.
2. `law_of_thermal` (`Global.lean:133-202`): `design` (`:60-130`) perturbs every new tent by independent knobs (`perturb`,
   `Gain/Perturb.lean:129`; bends, `Gain/Bend.lean`), queries `Gains` at each knob centre, and sets
   `dir v k = n_k(v) * dLog p_v`; each step `θ - c • dir v` is `Covered` at `v`. The cost `B θ = (S ++ bent θ).bar` is monotone
   and convex in a common lowering (`Sensors.Law.mono`, `convex`).
3. `Sensors.Law.pf` plus `thermal` give, for small `c > 0`,
   `M * C θ (c/M * (h + R)) ≤ ∑_v w_v B (θ - c dir v) + c U'`.
4. `penalty_bound` (`Gain/Variation.lean:231-253`): at a point of differentiability (Rademacher, `differentiable`), the
   derivative is monotone; comparing the derivative of both sides at `c = 0` gives `D(∑ w_v dir v) ≤ fee * D 1 + U`; with
   `gain ≥ fee + surplus` in every knob and convexity in the diagonal (`cost_le_peak_mul`), `surplus * (b - base) ≤ peak * U`.
   Here `fee = h + R`, `surplus = R = r/2`.
5. `Sensors.law.pf` (`Sensor/ProductFormula.lean:475-500`) rests on `Arch.pf_pressure` / `pf_view`
   (`Activation/Arch/ProductFormula.lean:31,89`), which feed one near-optimal sector, lifted to an integral tensor over `K`, into
   `ColdPrice.ProductFormulaAt` (`Price/ProductFormula.lean:74-80`):
   `0 ≤ ∑_{v∈s} w_v (thermal_v price - cold price) + t * arch T`.

## 3. Where the three ingredients enter

**p-adic collapse.** (i) `Bose.Tag.dvd` (`Pressure/Tag/Defs.lean:34`): `p ∣ x` gives a tag certificate of every tag and every
profile. Used in `Gap.spectra.spec_kernel` (`Transfer/Gap.lean:126`): the reduction kernel has empty spectrum, which is what
lets the limit algebra live over the residue field `k`. (ii) `Bose.Tag.frob` (`Defs.lean:36-38`): `p ∣ x^p - z` and a read of `z`
at `g` give tag 1 on `x` at any `f` with `p f(P) ≤ g(pP)`. Used through `IsFrob v g` (`Primes/Frob.lean:26-27`,
`g•x - x^p ∈ v`, `e = 1`) in `frobTag_aux` (`Low/Frob.lean:27-44`). (iii) Price of a tag: one tag at `p` lowers a profile by
`beta = c * (p-1)/p^2 * log p` (`Pressure/Tag/Data.lean:44`; `dLog`, `Primes/Dirichlet.lean:47`), with `n ≤ p` tags. The
reduction mod the digit prime `q` enters only as the residue copies `Q.res ∘ x` and the cold price `J` on `ZMod q`; inside C,
`q` appears as the band period (`Fundamental Q.q`), the factor `log q` in `charge`, `Covers … Q.q`, and `q_ne`.

**Plane geometry.** Sensors are tents in the horizontal coordinate `P 0`. Cells and support functions: `cell.support`
(`Price/Geometry/Cell.lean:28`), `Cell.width = Flat.width vertices` (`:32`), `width_eq_angular` (`Angular/Width.lean:19`),
`width_sup_seg_sub` (`Price/Geometry/Width.lean:95`), the radial-to-angular shell formula (`Angular/Radial.lean:177`). In the
transfer, momenta live in the compactified plane (`Momentum`), cuts are affine half-planes, and cells are sign cells of a cut
arrangement (`Fits`, `Cell.lean:34`).

**Direct-sum law of prices.** Not used in subtree C. A word grep for `direct`, `soft`, `val_sum_le_soft`, `direct_tags`,
`val_label_soft`, `val_shared_soft` over `Activation/`, `Pressure/`, `Comparison/` finds no code hit (one comment); `Price/Sum.lean`
is imported only by files in `Price/` and by `SpectralPrice/TensorPrice.lean`. Additivity in C is at the pressure level:
`Bose.normPress_sum` (exact for concatenated mask families, `Reindex.lean:157`), `Mask.Law.lower/upper/tap`
(`Pressure/Mask/Law.lean:22-43`: each mask costs at least its dummy, at most dummy plus `∫ (profile - read)^+ d bose_t`), and the
envelope bound with one allowance per group (`normPress_le_budget`). The many-signal loss in C is `+ n` (one `1/B` per low
signal, `card ι ≤ n B`), not a `W(s) log n` term.

## 4. Relation to our `ManySiteLevelZ.lean` and `ManySitePrice.lean`

Ours: on their `Price`, a block sum `Σ Z_i U_i` with `p^{m_i} ∣ Z_i` is priced `≤ B - (min m) log p + W(s) log n`
(`manySite_drop`); over primes the total drop is `≥ Σ (min m_p) log p - |T| W(s) log n` (`levelZ_manySite`); the direct law is a
LogSumExp of width `W(s)` (`ManySitePrice.lean`).

Their steps that are the many-site LevelZ arithmetic side, in their language:
- **Collapse at one prime** = `Tag.dvd` / `Tag.frob` (§3). Theirs is a *certificate* statement (what can be read/lowered), not a
  price inequality on a block sum. The unit is `(p-1)/p^2 log p` per tag with `n ≤ p`, so the most a prime gives is
  `((p-1)/p) log p`; ours is `m log p` with `m` unbounded.
- **Sum over primes vs the archimedean side** = `Gains` (`goal ≤ Σ_v w_v n_v dLog p_v`, `Gain/Statement.lean:40`) against
  `goal = h + r` with `h` the archimedean log width, closed by the product formula `ProductFormulaAt` through `Sensors.Law.pf` and
  `penalty_bound`. This is the shape of `levelZ_manySite` plus our `total_drop_le`: weighted p-adic gains bounded by the
  archimedean height through the product formula. Their weights are `v.place.weight = deg v / [K:ℚ]` and the gain is a derivative
  of pressure, not a drop of one tensor's price.

New relative to our files: the transfer theorem (virtual spectral algebras, ultralimit of failure spectra, wall masks, momentum
compactification); the low charge as `log q` times a width increment of a plane cell; the tent sensors and their resolution
tuning; the thermal/cold envelope comparison by tag covers; the differentiation argument. None uses the `W(s) log n` loss our
`manySite_drop` carries; our `price_blocks_le` has no counterpart in C.

## 5. Not read

- `Pressure/**` proofs (14,616 lines): `Mask.law_of_bose`, `Bose.law`, `envelopeLaw`, `phaseLaw`, `pairedLaw`, Tag rules'
  soundness (`Tag/Proof`, `ArtinHasse`, `Dwork`, `Paired`). Read only the statements `Pressure/Mask/Law.lean`,
  `Pressure/Exchange/Law.lean`, `Pressure/Tag/Defs.lean`, `Pressure/Theorem.lean`, `Pressure/Mask/Theorem.lean`, the two lemmas in
  `Mask/Envelope.lean:120-200` and `Mask/Reindex.lean:140-175`, and `Tag/Data.lean:30-55`.
- Skimmed (headers and lemma names only): `Transfer/Momentum.lean`, `Transfer/Ulim.lean`, `Low/Dilation.lean`, `Transfer/Wall.lean:80-100`,
  `Gain/Perturb.lean`, `Gain/Bend.lean`, `Gain/PathPressure.lean`, `Gain/Variation.lean:46-158`, `Activation/Sensor/ProductFormula.lean:1-370`
  (damping, `charged_generic`, `convex_bar`), `Activation/Arch/{Sensor,Bose,Word,Summable}.lean`, `Activation/Sensor/Tent.lean`,
  `Activation/MaskPrice/*`.
- Not opened: `High/*` proofs (only `Statement`, `Eligible`, `Parameters:19-23`, `Bridge` by grep), `Extraction/*` (only `Statement:28-44`,
  `Cover:27-35`), `ColdPrice.exists_pf`, `Primes/Scale` beyond the structure, `Primes/Band` beyond `Covers`/`Fundamental`.
