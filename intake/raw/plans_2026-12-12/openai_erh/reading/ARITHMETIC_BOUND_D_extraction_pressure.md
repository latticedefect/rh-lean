# ArithmeticBound, subtree D: extraction, pressure, tensor geometry

Source: openai/math @ 0a7d702b, `lean/OAI/NumberTheory/`. Below, `ERH/` = `ExtendedRiemannHypothesis/`, `TT/` =
`Transcendence/Tensor/`. Read only; nothing of theirs was built or run.

## 0. Where each part enters `arithmeticBound` (`ERH/Activation/Theorem.lean:109`)

Import closures (computed from the `import` lines):
- `ERH/Activation/Extraction/Final.lean` closes over 113 modules, `ERH/Pressure/Theorem.lean` over 158. Neither contains
  `TT/Diagonal`, `TT/Robust`, `TT/Tropical`, `TT/WireGeometry`, `TT/Flat/Profile` or `TT/Flat/Upgrade`. From `TT/` they
  use only `Layout`, `Layout/Basic`, `Layout/Restrictions`, `Price`, `Flat/Defs`, `Flat/Geometry`, `SensorTwo/*`.
- The tensor-geometry core enters `arithmeticBound` only through the cold price `H`: `Theorem.lean:117`
  `ColdPrice.exists_pf` (`ERH/Price/Global.lean:20`) ← `Price.localProductFormula` ← `Price.Height.exists_price`
  (`ERH/Price/Height/Close.lean:18`) ← `heightObstruction` (`ERH/Price/TensorHeight.lean:47`), which assembles
  `NoCrossing` (Diagonal), `PriceGeometry` and `MetricResults` (WireGeometry), `BlockObstruction` (Tropical), `RobustPrice`
  (Robust).
- Extraction gives `ext` (`Theorem.lean:77`, `Law.extract K (Q.c + C) D 1`, so width `w = Q.c + C`, site bound `D`,
  `ε = 1`) and `bound` (`Theorem.lean:97`). The pressure laws enter as instances: `Mask.law`, `LocalData.envelope`
  (`Theorem.lean:110-111`).

## 1. Exact statements

**`IsReduction`** (`ERH/Activation/Extraction/Reduction.lean:18`):
```lean
def IsReduction {A R k : Type} [Field A] [CommRing R] [Field k]
    (P : Pricing R A) (ρ : R →+* k) (J : ColdPrice k) : Prop :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) (T : X → R),
    J.val L (ρ ∘ T) ≤ P.price.val L (P.map ∘ T)
```
Supplied by `ColdPrice.ProductFormulaAt.exists_reduction` (`ERH/Price/Residue.lean:28`): a product formula at `i` gives,
for every surjection `ρ : 𝓞 K →+* F`, a cold price `J` on `F` with `J.val L (ρ ∘ T) ≤ H.val L (i ∘ T)`.

**`Extraction.Law`** (`ERH/Activation/Extraction/Statement.lean:28`):
```lean
class Law : Prop where
  extract (K : Type) [Field K] [NumberField K] (w C ε : ℝ) (hw : 0 ≤ w) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∀ {A : Type} [Field A] (H : ColdPrice A) (i : K →+* A) (Q : DigitPrime K) (J : ColdPrice (ZMod Q.q)),
      IsReduction (H.global i) Q.res J →
      ∀ (p : ℕ) [Fact p.Prime] (ρ : 𝓞 K →+* ZMod p) (J' : ColdPrice (ZMod p)),
      IsReduction (H.global i) ρ J' → (m : ℝ) ^ 2 ≤ Real.log p →
      ∀ {E ι : Type} [Finite E] [Nonempty E] [Fintype ι] {n : ℕ}
        (V : View Plane E) (lows : ι → Low Q E) (z : Fin n → E → 𝓞 K) (S : Sensors (𝓞 K) E),
      (∀ a, S.Covers (lows a).x Q.q (lows a).v) →
      (∀ j, S.CoversSmall (z j) p (1 / 100) C) →
      (∀ j e, WidthLE (z j e) (w * m)) →
      J.center (V.withFinal lows z) ≤ S.bar V (H.global i) + n * ε
```
Proved: `Extraction.law [Sensors.Law] : Law` (`Final.lean:120`; also uses `[Mask.Law]`, `Final.lean:38`).
`V.withFinal lows y = V.withLows lows ⊔ View.copy finalSite (fun e i => y i e)` (`ERH/Comparison/Gain.lean:39`),
`finalSite = (1/100) • axis` (`Gain.lean:35`), `withLows` copies each residue `Q.res ∘ x` to `(lows i).v • axis`
(`ERH/Comparison/LowSignal.lean:87`). `S.bar V P` is the limit along a fixed ultrafilter `barFilter ≥ atTop` of
`P.maskPrice t V S.masks S.z` (`ERH/Activation/Sensor/Defs.lean:44,47`).

**The extraction bound as used** (`Theorem.lean:97-99`), after `withFinal_conj`:
`J.center (V.withFinal lows y) ≤ T.bar V (H.global i) + n * 1`, with `T` the sensor family from the high stage. Then
`gain ≤ 5` is `linarith` on this, `hS` (low sensors) and `hT` (high stage), `Theorem.lean:100-102`.

**Pressure main theorems** (`ERH/Pressure/Theorem.lean:21,25`): `LocalData.phaseLaw : PhaseLaw :=
phaseLaw_of_paired` with `pairedLaw`, and `LocalData.envelope : EnvelopeLaw := envelopeLaw`. Also `Mask.law : Mask.Law :=
law_of_bose Bose.law` (`Pressure/Mask/Theorem.lean:15`), with `Bose.law` (`Bose/Proof.lean`) and `Graded.law`
(`Sector/Proof.lean`).
- `EnvelopeLaw.compare` (`Exchange/Law.lean:41`): for masks `plus, minus : ι → Mask` on signals `z` with `T.Taps (z i) 0`,
  `(plus i).profile 0 < 0` and `D.TagCover T (z i) (plus i).profile (minus i).profile`,
  `D.Rel (fun P t => T.normPress P t plus z) (fun H t => T.normPress H t minus z)`: thermal pressure with the plus masks
  is at most cold pressure with the minus masks, up to `o(1)` as `t → ∞`, uniformly over admissible pairs (`Rel`,
  `Exchange/Defs.lean:37`). `TagCover` (`Exchange/Law.lean:29`): wherever `f P > max 0 (g P)`, some tag `n a ≤ p` with
  certificate `T.Tag p (n a) z (l a)` has `f P ≤ max 0 (g P) + n a * D.beta` and `f P + δ a ≤ l a P`.
- `PhaseLaw.phase` (`Tag/Law.lean:45`): `D.Good T w`, `T.Tag p n x f`, `n ≤ p`, `T.Tapped y g`, `y` with zero constant
  term, and a uniform gap `n * D.beta + δ ≤ f P + g (-P)` give `D.Good T (w * D.phase n (x * y))`.
- `Mask.Law` (`Mask/Law.lean:22`): `lower`: `T.press P t w + M.dummy t ≤ (T.mask M z).press P t _`; `upper`: given
  `T.Read z g` with `M.profile 0 < g 0`, `(T.mask M z).press ≤ T.press + M.dummy t + ∫ (M.profile − g)⁺ d(bose t)`;
  `tap`: same with one affine tap `a`, `a.b < g 0`.

## 2. The mathematics

### 2a. What pressure is
1. `Pair` = site in the plane plus intercept, the affine function `P ↦ ⟪site, P⟫ + b` (`Pressure/PL/Pair.lean`). `PL`
   = functions generated from pairs by `⊔`, `⊓` (`PL/Basic.lean:21,84`); `Cvx` = finite max of pairs (`PL/Cvx.lean`);
   infimal convolution `conv` and its calculus (`PL/Conv.lean`).
2. A graded array (`Sector/Defs.lean:40`) is a placed tensor with label legs (view `label`), row legs at `row x` and tap
   legs at `tap i`, each indexed by degrees `ℕ`, coefficients `coeff l d` and an additive score. Its sector at `n` copies
   and total degree `d` is a finite tensor; `rate = (price of the sector + score d) / n`; `pressure = ⨆ n d, rate`
   (`Sector/Defs.lean:84`). This is a free energy over all tensor powers.
3. `Graded.Laws p` (`Sector/Law.lean:39`), for any `PlanePrice p`: additivity on products, finite case = ordinary price,
   reindexing, monotonicity in held labels, face restriction, diagonal and kernel comparisons with integral local maps
   (`kernel_copy`, :107, can also emit a new copy of a label at a site), joint convexity in placements and scores (:125),
   translation invariance, and the wire formula (:144): one row and one tap with coefficient `[d_row = d_tap]` and score
   `b·k`, `b < 0`, has pressure `ℓ · log(1/(1 − exp(b/ℓ)))`, `ℓ = ‖tap − row‖`.
4. Proof of the wire formula (`Sector/Wire.lean:51,91`): the sector at `n` copies and degree `k` is a shared label of
   alphabet `Word n k` (words of `n` naturals summing to `k`) between the two sites, so it costs
   `width {tap,row} · log #Word = ℓ log #Word` (`Price.cost_copies`, `ERH/Price/View/Sum.lean:37`, with
   `Flat.Cap.width_pair`, `TT/Flat/Geometry.lean:127`); the supremum over `n, k` of `(ℓ log #Word(n,k) + b k)/n` is the
   Bose–Einstein value (`Sector/Geometric.lean:75`).
5. A Bose system (`Bose/Defs.lean:43`) is labels, rows and taps of polynomial signals at pairs; `press` (`Bose/Press.lean:51`)
   is the pressure of its graded array (taps raised to powers). `Taps`/`Read` (:67, :86) are the free derivations: taps
   add, multiply (sites fixed, intercepts add), are convex in the pair and can be lowered; reads take `⊓` on sums and `⊔`
   on alternatives. `Bose.LawAt` (`Bose/Law.lean:23`) lists what is used: empty system = centered label price, products
   add, rows are free, derivable taps are free, convexity, row substitution, the wire formula.
6. The Bose measure `bose t` (`Measure/Defs.lean:38`) is the planar projection of a radial 3D density whose axis marginal
   is `1/(4t² sinh²(x/2t))`. For a hinge, `∫ (p P)⁺ d(bose t) = ‖p.site‖ log(1/(1 − exp(p.b/t/‖p.site‖)))`
   (`Measure/Hinge.lean:39`), i.e. the wire formula. The measure is determined by its hinge integrals
   (`Measure/Unique.lean:190`), and a number obeying every hinge-sum comparison is the Bose integral
   (`Measure/Sandwich.lean:332`).
7. A mask (`Mask/Basic.lean:31`) is a head clause and side clauses (fresh rows), each a finite max of pairs; `profile` =
   min of clauses (:81); `dummy t = ∫ dummyProfile d(bose t)` (`Mask/Defs.lean:17`). The scalar formula
   (`Mask/ProofScalar.lean:130`): one row with taps along itself costs `∫ (env a − c) d(bose t)`, proved by sandwiching
   with hinge sums (6). `law_of_bose` (`Mask/Proof.lean:343`): the upper bound pays side rows by the scalar formula, then
   head taps; the lower bound "completes" each side variable one at a time.
8. Phase and envelope: `LocalData` (`Tag/Data.lean:30`) carries Dwork's `π` with `π^(p−1) = −p` and `s` with
   `s^(p²) = p^-(p−1)`; `beta = c (p−1)/p² log p`. `Admissible` (`Tag/Local.lean:27`): hot `P` with `log P.v p = −c log p / t`
   dominated by cold `H` on integral tensors. `Tag` (`Tag/Defs.lean:28`): certificates built from reads, divisibility by
   `p`, Frobenius congruences `p ∣ x^p − z` with `p f P ≤ g (p•P)`, and product rules. `phaseLaw_of_paired`
   (`Tag/Proof.lean:105`) inducts over certificates; the two-sided product rule uses paired rows `u, v` with weight
   `e(−uv)` and `PairedLaw` (`Exchange/Paired.lean:125`: cold exchange is exact, thermal loses `o(1)`). Integrality of
   `exp(π(SX − S^p X^p))` at slope `(p−1)/p²` is `Tag/Dwork.lean`. `envelopeLaw` (`Exchange/Envelope.lean:75`) adds
   the minus masks, requests simple masks exactly covering the excess (`TagCover.exists_eligible`,
   `Exchange/Cover.lean:50`), and applies `tagPressure`
   (`Exchange/TagPressure.lean:212`).

### 2b. Extraction (`Final.lean`)
1. Rewrite the final tuple copy as the join over lanes of single copies at `finalSite` (`Final.lean:134`).
2. `lows_le` (:40): `J.center (V'.withLows lows) ≤ S.bar V' P`. (a) Center ≤ mask price at every `t` (mask lower law,
   `center_le_maskPrice`), pass to the bar. (b) Each residue copy costs `≤ c/t` mod `q` by `Reach.copy`
   (`Residue.lean:67`): the sensor covers the momenta `s/qⁿ` on the axis, and `maskPrice_frob`
   (`ERH/Reflection/FrobRead/MaskPrice.lean:21`) bounds an exact copy with a covering read by `A q / t`; `c/t → 0` in the
   bar (`bar_error`, :28). (c) `IsReduction.maskPrice` (`Residue.lean:25`): reduction lowers mask price, sector by
   sector.
3. Per lane, `Lane.copy_le` (:98): `S.bar (W ⊔ copy s w) P ≤ S.bar W P + (2|d| + 2‖s‖) δ`, given a box with
   `log #C ≤ B δ`, `log #Z' ≤ log #Z + δ`. It combines:
   - `amplify` (`Amplify.lean:222`), at each `t`: `B (price(V ⊔ copy s w) + catalystPrice) ≤ B price V + (2|d| + ‖s‖)
     log #C + B ‖s‖ log #Z'`. `B` copies share one interpolation scalar `c ∈ C`. Source view: `c` copied at `±d·axis`
     and `s`, and the lines `z_i + c w_i ∈ Z'` at `s` (copy cost `‖p‖ log #J` each, `maskPrice_copy`,
     `ERH/Activation/MaskPrice/Kernels.lean:73`). The catalyst masks are read for free: `c` at `±d·axis` gives `c` at every
     `a·axis`, `|a| ≤ d` (tap convexity), so `c·w` is read facetwise with the tent profile and `z = (z + cw) − cw` with the
     capped profile (`Tent.lean:63`, `Cap.lean:49`). Decoding by `exists_decoder` (`Interpolate.lean:29`, Lagrange in the
     shared index: `Σ_d K d (z + s_d f(a)) b = [a = b]` when `#I·#A < #D`) through `kernel_copy` gives the target. Products
     and powers add.
   - `catalyst_lower` (:78): `‖s‖ log #Z ≤ catalystPrice t + c/t`. The atom at `s` costs `‖s‖ log #Z`
     (`Price.center_atom`, `Kernels.lean:66`, width `{0, s} = ‖s‖`), reduced mod `p` injectively, copied at `c/t` by
     `Reach.copy`, lifted back by `IsReduction.maskPrice`.
   Dividing by `B` cancels the catalyst; the per-copy cost of `C` is `≤ δ`.
4. `exists_box` (`Box.lean:174`): for large `m`, `B = m²`, `W` ⊇ widths `≤ H m`, `C = {1..(B+1)#W}` so `log #C = O(m) ≤ Bε`,
   `Z, Z'` consecutive in a chain of width boxes chosen by pigeonhole (`small_growth`, :64); catalysts have width `O(m)`
   so they are injective in `ZMod p` once `m² ≤ log p`.
5. Sum over lanes by `View.price_join_le_add` (`ERH/Activation/MaskPrice/Join.lean:12`): `n ε`.

### 2c. Tensor geometry (`TT/`)
1. `TP L T p` (`TT/Price.lean:78`): price upper bound by asymptotic short sums of wire networks of cost
   `Σ dist · bits` (:61). `Width A w` (:83): sharing a label among sites in `A` costs `≤ w` per bit.
2. `Flat.width S = √(2π) E sup_{x∈S} ⟪g, x⟫` (`TT/Flat/Defs.lean:30`); `width {a,b,c} = perim3 a b c`
   (`Flat/Geometry.lean:100`); `width {a,b} = dist a b` (:127); `Cap.chain` (:387): a point of maximal norm is added in
   at most `#s` cap steps, each with exact triangle increment.
3. WireGeometry: from any `LogPrice` (`TT/WireGeometry/LogPrice.lean:13`: restriction-monotone, additive on products and
   powers, `val (wire s t X) = d s t · bits X`, `val (T+U) ≤ max + penalty`), `PriceGeometry.assemblyStep`
   (`WireGeometry/Crossing.lean:694`) proves `WireLaws d` (`Defs.lean:55`): pseudometric (triangle by moving a wire),
   Busemann convexity, and the shifted-crossing inequality. For families: CAT(0) comparison (`Comparison.lean:297`),
   one four-point violation puts every planar metric in the family (`Comparison.lean:304`), Kirszbraun extension with
   constraints (`Kirsz.lean:201`).
4. Diagonal: `NoCrossing` (`TT/Diagonal/PatchCrossing.lean:80`) says `CrossingRule` (:70) fails: the crossing
   `[x₁ = x₃ ∧ x₂ = x₄]` on `w`-bit labels is not, at every width, within `2^{−Aw}` mod `2^{Aw}` of `≤ 2^{w/D}` dyadic
   square contractions with heights `2^{Cw}`. `NoCrossing.assemblyStep` (`Diagonal/Final.lean:43`) is a diagonalization:
   crossing ⇒ patch ⇒ compression ⇒ phases A and B, contradicting `HostDiagonal` (`Host.lean:66`). "Diagonal" here is
   this argument, not the diagonal tensor.
5. Tropical: `assemblyStepBlock` (`TT/Tropical/Crossing.lean:266`): with `NoCrossing`, the modular wire family has a
   non-tree metric (`Square.nonTree`, :257), hence all planar metrics, hence `BlockObstruction`
   (`TT/Robust/BlockSpec.lean:57`): no wire network has a block discount `δ > 0` at every precision and arbitrarily small
   entropy (`Tropical/Block.lean:302`).
6. Robust: `RobustPrice.assemblyStep` (`TT/Robust/Final.lean:423`): `BlockObstruction ⇒ RobustPrice`
   (`Robust/Spec.lean:55`): for targets built from wires (`dist · bits`) and triangle labels (`perim3 · bits`)
   (`IsTarget`, :26), there are no `Z` of price `w − g` with denominators `2^{un}` and `D` of price `w + h` divisible by
   `2^{vn}` with `Σ‖Yⁿ − Z − D‖ ≤ 2^{−n}`, when `u h < v g`. The proof is a triangular-grid amplifier.

## 3. General versus specific
- Pure tensor geometry, valid for arbitrary tensors and any price satisfying the axioms: all of 2c; `Layout`,
  `Layout/Restrictions`; `ERH/Price/Basic`, `Sum`, `Soft` (§4); the sector calculus and Bose laws (any `PlanePrice`,
  any `Pricing`); `PL`; the Bose measure; the mask law; `exists_decoder`; `price_join_le_add`.
- p-adic but local and generic (any prime, any `CharZero` field): `LocalData`, `Tag`, Dwork integrality, `PhaseLaw`,
  `PairedLaw`, `EnvelopeLaw`; `IsReduction`, `IsReduction.maskPrice`, `Reach.copy`, `maskPrice_frob`.
- Specific to the finite comparison: `Extraction.Law` and its proof (`𝓞 K`, `DigitPrime`, `Low`, `Sensors` covering,
  `finalSite`, the box over width balls of `𝓞 K`, `m² ≤ log p`), `Admissible`, `gain`, `ArithmeticBound`.

## 4. Relation to our `OneSitePrice.lean`, `ManySitePrice.lean`, `ManySiteLevelZ.lean`
Ours use only `ERH/Price/Defs.lean`: `FlexPrice` scalar and tensor laws, `Price` direct law. In theirs:
- Our `price_blocks_le` (upper bound `M + W(s) log n`) is attained: a sum of `n` deltas on distinct labels costs
  `soft (W s) 0 = W s · log n` (`val_label_soft`, `ERH/Price/Sum.lean:60`; `soft_const`, `ERH/Price/Soft.lean:195`).
- Our one-site free term `P.real (oneSite S) (scalar 1)` is `0` by their `val_one`.
- Our `total_drop_le` is the one-site product formula; their many-site form is `IsReduction`, from
  `ProductFormulaAt.exists_reduction`, used twice in extraction (mod `q` for lows, mod `p` for the catalyst).

Next facts to state, in order (exact statements; `P : FlexPrice S v` or `P : Price W v`):
1. `ERH/Price/Basic.lean:141` `val_one (L : Layout S X) [Nonempty X] : P.val L (fun _ => 1) = 0`;
   :154 `val_const (L) (c : K) [Nonempty X] : P.val L (fun _ => c) = logBot (v c)`;
   :159 `entry_le_val (L) (T : X → K) (x : X) : logBot (v (T x)) ≤ P.val L T`;
   :189 `val_delta [DecidableEq X] (L) (x : X) : P.val L (fun y => if y = x then 1 else 0) = 0`.
   They make `real_scalar` read `P.real (oneSite S) (scalar c) = Real.log (v c)` for `c ≠ 0`.
2. `ERH/Price/Sum.lean:119` `val_wire [DecidableEq S] (a b : S) (X : Type) [Finite X] [Nonempty X] :
   P.val (Layout.wire a b X) (wire X K) = ↑(W {a,b} * Real.log (Nat.card X))`; :112 `val_shared [DecidableEq S]
   [Nonempty I] (f : I → S) (X) [Finite X] [Nonempty X] : P.val (Layout.shared f X) (shared I X K) =
   ↑(W (Finset.univ.image f) * Real.log (Nat.card X))`; with `TT/Flat/Geometry.lean:127` `width_pair (a b : Plane) :
   width {a, b} = dist a b`, a plane wire costs `dist a b · log #X`.
3. `ERH/Price/Sum.lean:125` `val_sum_le (hs : s.Nonempty) (hL : L.supp ⊆ s) {T : I → X → K} {b : WithBot ℝ}
   (h : ∀ i, P.val L (T i) ≤ b) : P.val L (∑ i, T i) ≤ b + ↑(W s * Real.log (Fintype.card I))`: our `price_blocks_le`
   without `IsBlock`; :153 `val_le_of_entry_le` (entry bound plus `W s · log #X`).
4. `IsReduction` (§1), as the statement of the many-site residue door.

Porting cost: (1) needs `TT/Layout/Restrictions.lean` (395 lines: `Layout.pure_eq`, used by `val_le_of_pull`) and
`ERH/Price/Basic.lean`; (2)-(3) add `ERH/Price/Soft.lean` and `Sum.lean`; `width_pair` needs `TT/Flat/Geometry.lean`
and `Shared/GaussianAbsolute`. None of these is in our `sources/` (42 files). Not compiled here.

## 5. Not read
- Read end to end: `ERH/Activation/Theorem.lean`, all eleven `ERH/Activation/Extraction/*.lean`; `Pressure/Theorem.lean`,
  `Mask/Theorem.lean`, `Mask/Law.lean`, `Mask/Defs.lean`, `Tag/Law.lean`, `Tag/Defs.lean`, `Tag/Local.lean`, `Tag/Proof.lean`,
  `Exchange/Law.lean`, `Exchange/Envelope.lean`, `Exchange/Defs.lean`, `Bose/Defs.lean`, `Bose/Law.lean`, `Bose/Press.lean`,
  `Bose/Proof.lean`, `Sector/Law.lean`, `Sector/Proof.lean`, `Sector/Wire.lean`, `Measure/Defs.lean`; `TT/Layout.lean`,
  `TT/Price.lean`, `TT/Flat/Defs.lean`, `TT/WireGeometry/Defs.lean`, `LogPrice.lean`, `TT/Robust/Spec.lean`,
  `BlockSpec.lean`, `TargetPrice.lean`, `TT/Diagonal/PatchCrossing.lean`, `Final.lean`, `ERH/Price/TensorHeight.lean`,
  `Global.lean`, `Residue.lean`, `Height/Close.lean`.
- Partly read (statements, headers, or only the proofs cited above): the other `Pressure` files cited in §2a;
  `TT/Flat/Geometry`, `Flat/Profile` and `Layout/Restrictions` (outlines); `WireGeometry/Crossing`, `Comparison`,
  `Tropical/Block`, `Tropical/Crossing`, `Robust/Final` (headers and final theorems); `Diagonal/Host`, `Soup`, `Scale`,
  `Near`, `MesoSpec`, `PatchSpec`, `GrammarSpec`, `SoupFast` (headers or one definition); `ERH/Price/Basic`, `Sum`,
  `Soft`, `View/*`, `Activation/MaskPrice/*`, `Sensor/*`, `Comparison/Gain`, `LowSignal`, `Reflection/FrobRead/*`.
- Not read: the bodies of about 110 other `Pressure` modules (about 900 theorems and lemmas in all, only the ones named
  here); about 67 of the 75 `TT/Diagonal` files (24,100 lines); `Robust/Grid`, `Labels`, `Table`, `TablePush`,
  `AmplifyPrice`, `Routes`, `AmplifierSpec`; `Tropical/Object`, `Simulation`, `Trajectory`, `Separation`, `Laws`;
  `WireGeometry/Kirsz`, `Realize`; `TT/Flat/Upgrade`, `Flat/Mask`; `Schanuel/TensorPrice`, `Cube`,
  `HeightObstruction.of_estimates`; the proofs of `Sensors.Law`, `High`, `Low`, `Gain` and `Transfer` (other subtrees).
