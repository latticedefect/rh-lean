# ArithmeticBound: their proof, read, against our files

Tom: "Read their bound".

Source: openai/math @ `0a7d702b`. Four readers each read one part, read-only, and each report is in `reading/`:
- `A_product_formula`: the cold price and the product formula;
- `B_high_excess`: the high side, where the prime excess enters;
- `C_low_transfer_gain`: the low sensors, the transfer theorem and the gain law;
- `D_extraction_pressure`: extraction, pressure and the tensor geometry.

Line numbers below are theirs, as the reports give them. Nothing of theirs was built or run, and `#print axioms` was not run
on any of their names. This file joins the four reports and sets them against `OneSitePrice`, `ManySitePrice`,
`ManySiteLevelZ`, `CountJoin` and `ExcessJoin`. The node itself is `ERHUnder.arithmeticBound` (`by sorry`); its statement
is in `FILL.md` §3.

## 1. The chain

`arithmeticBound` (`Activation/Theorem.lean:109-123`) builds the two cold prices:
- `H` is `H.restrict i`, where `H` comes from `ColdPrice.exists_pf` at `AlgebraicClosure ℚ` and `i = IsAlgClosed.lift`;
- `J` comes from `residue (hPF i) Q.res`, a cold price on `ZMod q` below `H` (`IsReduction`).

It installs seven laws, all of them theorems in their tree: `Mask.law`, `LocalData.envelope`, `Sensors.law`, `Gain.law`,
`LowSensors.law Transfer.transfer`, `Extraction.law` and `High.law`.

`estimate` (`Theorem.lean:65-102`) closes by `linarith` from three bounds. Each lane's gain is at most `5`.

| step | law | inequality | per lane |
|---|---|---|---|
| `hS` | `LowSensors.Law` (C) | `S.bar ≤ H.center V + charge lows + n` | 1 |
| `hT` | `High.Law` (B) | `T.bar ≤ S.bar + 3n` | 3 |
| `bound` | `Extraction.Law`, `ε = 1` (D) | `J.center (V.withFinal lows (g • y)) ≤ T.bar + n` | 1 |

`withFinal_conj` removes the Galois twist `g`. The low law also hands the high law its charge, `n·m²b⁶⁰`, and its
certificates (`Eligible`), and hands extraction its covers.

## 2. The four parts, as mathematics

**A. The cold price and the product formula** (`Price/ProductFormula.lean`, `Global.lean`, `Envelope/*`, `Descent.lean`).
- `ProductFormulaAt H i` says: for each nonzero integral tensor `T`, finite set of places `s` and `t > 0`, there is one
  `t`-thermal plane price per place (a sample, `≤ H` on integral tensors) with
  `Σ_{v∈s} w_v (H(T) − P_v(T)) ≤ t · arch T`, where `arch T = Σ_{w|∞} w_w log ‖T‖_{w,2}`.
- The proof has four steps.
  1. An arithmetic input from their Transcendence tensor tree, `HeightObstruction`. It is not read past its statement.
  2. One cold price per field, `log ρ` of a tensor profile, with the height property. Its proof glues by CRT, amplifies
     tensor powers, rescales by Minkowski and contradicts `ArchOnly`.
  3. Thermalization: a minorant and an eigenvector in an orbit cone, then wire-tight saturation.
  4. An ultralimit over number fields inside `ℂ`, which gives `H` on `ℚ̄`.
- The residue price `J` comes from the positional tangent at total collapse (`Price/Tangent.lean`). It uses only the
  existence of samples.

**B. The high side** (`Activation/High/*`, 13 files).
- It runs three stages of tent sensors.
- **Stage 1 is the only use of the prime excess.** It is one line, `seed_surplus.enough` (`Seed.lean:162-170`):
  `height + gain ≤ m·(log q/d + b/m) ≤ m·core.weight x (primeWeight h⁻¹)` at `x·X ∈ H`.
- Stages 2 and 3 use only `Chebotarev K`'s qualitative band density, at `x → 0⁺`, "no rate, no uniformity". They also use
  the auxiliary split prime's size, `log ell ≤ 2m²`, for the stage-3 mesh.
- Each place pays a tag:
  - **core places** (Frobenius `g`) pay tag `m`, through the low sensors' certificates;
  - **boost places** (Frobenius `1`, split) pay tag `1`, through `Tag.frob`.
- `Gain.Law` turns "finite-place tag weight `≥ h + r`" into a bounded cost increase. This is the product-formula comparison.
- The cost is `≤ 1` per stage, so `≤ 3` in all.

**C. Low sensors, transfer, gain.**
- The low charge is `log q` times the Gaussian-width increase of a plane cell when the destination is adjoined.
- The low sensors are straight tents on a logarithmic net. They are priced by the mask envelope bound, with a loss of `+n`.
- The transfer theorem (`Activation/Transfer/*`) gives the high side's tag-`m` certificates. It argues by contradiction:
  stages of signal pools closed under ring operations and cell resolution (cheap wall masks), failure spectra at a fixed
  gap, an approximate product axiom, then an ultralimit to a `SpectralAlgebra` over the residue field.
  - The `p`-adic collapse enters at `spec_kernel`: `p ∣ x` gives a certificate of every height (`Tag.dvd`), so the
    reduction's kernel has empty spectrum.
- The gain law differentiates the pressure at a point of differentiability (Rademacher). `Sensors.Law.pf` feeds one
  near-optimal sector into `ProductFormulaAt`.

**D. Extraction and pressure.**
- Extraction (`Activation/Extraction/*`, 11 files) bounds the mod-`q` center by the sensor bar. Residue copies cost `c/t`
  (`Reach.copy`, `maskPrice_frob`). A catalyst is used per lane: `B = m²` copies share one interpolation scalar, decoded
  by Lagrange interpolation through `kernel_copy`. A width box chosen by pigeonhole needs `m² ≤ log p`, so the catalysts
  are injective mod `p`. Lanes add by `price_join_le_add`.
- Pressure (`Pressure/*`, about 14,600 lines, statements only) is a free energy over all tensor powers of a graded array.
  - The Bose measure has hinge integrals `‖site‖ log(1/(1 − e^{b/t/‖site‖}))`, which is the wire formula.
  - A mask law gives a lower bound by the dummy and an upper bound by `∫ (profile − read)⁺`.
  - Dwork's `π`, with `π^{p−1} = −p`, gives the phase law, with one tag priced `c (p−1)/p² log p`.
- The general tensor geometry (`Transcendence/Tensor/*`: WireGeometry, Diagonal, Tropical, Robust) enters
  `arithmeticBound` **only through `H`** (`exists_pf` ← `heightObstruction`). Extraction and pressure import none of it
  beyond `Layout`, `Price`, `Flat/Defs`, `Flat/Geometry` and `SensorTwo`.

## 3. The three ingredients, across the parts

- **`p`-adic collapse.**
  - `Tag.dvd`: `p ∣ x` certifies every tag. It is used in the transfer's `spec_kernel`.
  - `Tag.frob`: `p ∣ x^p − z` (through `IsFrob v g`) certifies tag 1 at the dilated profile. It is used for the low
    certificates and the boost places.
  - The unit is `dLog p = (p−1)/p² log p` per tag, with at most `p` tags.
- **Product formula.** `ProductFormulaAt` is used twice:
  - in `Sensors.Law.pf`, which drives the gain law;
  - in `exists_reduction`, which gives `J` mod `q` and `J'` mod the auxiliary prime, used in extraction.
- **Plane geometry.**
  - The tents read the horizontal coordinate.
  - `Flat.width` (Gaussian mean width) is the soft-sum width.
  - Wires cost `dist(a,b) log |X|`, and the charge is a width increment.
  - In the transfer, momenta lie in a compactified plane.
- **Digit prime `q`.** It enters only through `log q / d`:
  - in the output height, `m·log q/d + C√log m`, whose main term cancels against `m·core.weight ≈ m·log q/d`;
  - in `BandExcess`;
  - in the low charge;
  - through the residue copies, `Q.res`, in extraction.

## 4. Against our files

**`OneSitePrice`** (A §4). Take `K = ℚ` and a one-entry tensor `(Z)`. The product formula reads
`t Σ_{p∈s} v_p(Z) log p ≤ t log |Z|`, which is our `total_drop_le` times `t`. At one site the samples carry no information.

**`ManySitePrice`** (D §4).
- Our `price_blocks_le` (upper bound `M + W(s) log n`) is attained: `n` deltas on distinct labels cost `W(s) log n`
  (`val_label_soft`).
- Their `val_sum_le` (`Price/Sum.lean:125`) is `price_blocks_le` without `IsBlock`.

**`ManySiteLevelZ`** (A §4, C §4).
- The product formula gives the many-site upper bound on our side's quantity: `Σ_{p∈s} (H(T) − P_p(T)) ≤ t log ‖T‖₂` for
  the samples it supplies.
- Joined with `levelZ_manySite` at `t = 1`, it gives
  `Σ_p (min_i m_{p,i}) log p − |s| W(S) log n ≤ Σ_p (H(T) − P_p(T)) ≤ log ‖T‖₂`.
  - This needs, all unwritten: `FinPlace ℚ ≃ Nat.Primes` with `abv = padic p`, the restriction of each sample to `ℚ`,
    and `H` as the block bound `B_p`.
  - Reader A notes that the outer inequality is weaker than the entrywise divisibility. The product formula's content is in
    tensors whose sample price falls below what divisibility explains (`ColdPrice.height`).
- Their machine does not pay our `W(s) log n`.
  - The many-signal loss in C is `+n`.
  - Their collapse unit per prime is at most `((p−1)/p) log p` (`dLog` per tag, `≤ p` tags). Ours is `m log p`, with `m`
    unbounded.
  - Their gain is a derivative of pressure, not the drop of one tensor's price.

**`CountJoin`, `ExcessJoin`** (B §4).
- The excess enters only at `seed_surplus.enough`, as the real number `core.weight x (primeWeight h⁻¹)`.
- On `ℚ(ζ_N)`, `ExcessJoin.excess_iff_charSums_of_large` now writes `s.Excess σ_a⁻¹` as
  `log q/φ(N) + b/m ≤ Re(φ(N)⁻¹ Σ_χ χ(a)⁻¹ Σ_{p in the band} χ(p) dLog p)` at every `t ∈ H`, once `N b² < X`.
- `Schedules` and `eventually_schedules` take arbitrary weights `wa wb : Nat.Primes → ℝ`, so they could be stated with these
  character sums directly.
- `Bridge.gains` needs `wa = primeWeight g`, because the certificates sit at places with `IsFrob v g`. On `ℚ(ζ_N)` that is
  `primeWeight (galPow N a)`.
- **What does not reach it as stated.** `LevelJoin`'s and `GmJoin`'s Riesz count is a different count:
  - its weight is `log p·(y/p − 1)⁺`, not `dLog`;
  - its cut-off is `p ≤ y`, not a band;
  - its class is `1` at a level.
- `LevelJoin.levelCount_eq` takes any weight and would apply with `dLog`.

## 5. What the reading says about where the arithmetic sits

- Of the whole bound, only stage 1 of the high side touches the primes quantitatively, and only through the band excess at
  one regular scale.
- Everything else is a `p`-adic and plane-geometric machine that turns that excess into a contradiction with the gain lower
  bound: prices, pressure, transfer, extraction, the product formula.
- The machine's own arithmetic input is `HeightObstruction`, from their Transcendence tensor tree, through `H` only.
- So the object both outside proofs share with ours is the Frobenius-class count:
  - OpenAI's band excess (`ExcessJoin`);
  - Alpöge's `Gm` on windows (`GmJoin`);
  - our levels through Frobenius = Hecke (`NOTES.md`, "Deeper").
- The tensor machine is how OpenAI bounds that count from above. It has no counterpart in the record.

## 6. Next facts to state on our pin, in order

1. `Price/Basic.lean`: `val_one`, `val_const`, `entry_le_val`, `val_delta`. They make `real_scalar` read `log v(c)`.
   - Porting needs `Transcendence/Tensor/Layout/Restrictions.lean` (395 lines) and `Price/Basic.lean`.
2. `Price/Sum.lean`: `val_wire`, `val_shared`, with `Flat/Geometry.lean:127` `width_pair`, so that a plane wire costs
   `dist(a,b) log #X`.
   - Porting adds `Price/Soft.lean`, `Sum.lean`, `Flat/Geometry.lean` and `Shared/GaussianAbsolute`.
3. `val_sum_le`, which is `price_blocks_le` without `IsBlock`.
4. `IsReduction`, as the statement of the many-site residue door.
5. `FinPlace ℚ ≃ Nat.Primes` with `(v : FinPlace ℚ).abv = Rat.AbsoluteValue.padic p`. Their `abv_resPrime` gives
   `abv p = p⁻¹`; nothing in the files grepped gives the equality. This lets `ProductFormulaAt` be stated at `ℚ` on our
   one-site and many-site objects.
6. `Bridge.gains` and `Schedules` at `ℚ(ζ_N)`, with `primeWeight (galPow N a)` and the `ExcessJoin` form.

None of the files for 1–3 is in `sources/` (42 files).

## 7. Not read

Each report's last section lists its own gaps. The large ones are:
- their Transcendence tensor height tree under `HeightObstruction`. This includes about 67 of the 75 `Diagonal` files
  (24,100 lines), most of `Robust`, `Tropical` and `WireGeometry`, and `Schanuel/TensorPrice` and `Cube`;
- the proofs in `Pressure/*` (about 110 modules);
- `Price/Tangent.lean` 120-307;
- the proofs of `Sensors.Law` and the `Arch/*` files;
- whether `exists_pf`'s root uses any axiom. It was not checked.
