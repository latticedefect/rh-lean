# tensor_physics (2026-12-14): Tom's physics against OpenAI's ERH machinery

Tom: "how does my physics work tie to this now"; "can you write this up and test it please". This follows the
`tensor_watch` receipt (`compute/receipts/2026-12-14_tensor_watch`), which watched OpenAI's tensor beside LevelZ's one
integer.

**Where things are.**
- Lean: `Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean`, module `Vendor.Whole.Dec14.TensorPhysics.TensorPhysics`,
  namespace `RH.TensorPhysics`. 15 theorems, all on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`,
  `axioms.out`), built as its own target in 2 s.
- It applies, unchanged, the record's `RH.BoostRotation` (`rapidity`, `sinh_rapidity`, `vacuum_eq`, `kappa_eq_sech_sq`,
  `rapidity_pow`) and `RH.OpenAIERH.Tensor` (`DoublingChain`: `kerrRp`, `kerrRm`, `rungMass`, `rungSpin`,
  `rung_horizons`).
- It also applies OpenAI's own definitions from the port: `Primes.Band.Fundamental`, `Primes.Scale`,
  `BoseMeasure.axis`, `tail`, `potential` (`Pressure/Measure/Hyperbolic.lean`), and `LocalData` (`Pressure/Tag/Data.lean`).
- The numeric ties are in the receipt `compute/receipts/2026-12-14_tensor_physics` (POSITIVE).

Each tie below is marked **proved** (a Lean theorem), **measured** (a receipt) or **reading** (not tested).

## 1. The ½: the tensor resolves at X^{−1/2}

- **Measured** (`tensor_watch`): the tensor ledger's loss/count times `√X` stays between 1.4 and 3.6 for `X = 50 … 10⁸`.
  LevelZ's one integer reaches only `1/log x`.
- **Proved**: `m_le_rungSpin`. At OpenAI's regular scale (`X = m² b^100`) the multiplicity satisfies `m ≤ √X`, and `√X`
  is twice the spin of the rung `X + 1` (`rungSpin D = √(D − 1)/2`). The multiplicity sits inside the light cone of the
  prime scale.
- **Reading.** This is the same square root as Bombieri's `r = √Q` (paper, table l. 1462), Ramanujan's `|α| = √ℓ`
  (`RH.ShtukaRungs`) and the inner horizon `½` of every rung (`rung_horizons`).

## 2. The prime band is one period of the boost

- **Proved**:
  - `band_logLength`: a fundamental band for `q` (OpenAI's `Band.Fundamental`) has logarithmic length `2η`,
    with `η = rapidity q`.
  - `horizon_ratio`: at the rung `q + 1`, `log(r₊/r₋) = 2η`.
  - `band_eq_horizon_ratio`: the band's log-length is the log of the horizon ratio of the rung `q + 1`.
  - `scale_rapidity`: at a regular scale `m = q^u`, `rapidity m = u · rapidity q`, so the multiplicity is `u` rungs up
    the `q`-ladder.
- **Measured** (`tensor_physics` (b)): over a whole period of dilations `s = 3^{j/200}`, the band `(X/s, 3X/s]` carries
  `log 3 = 2η` to within `1.37/√(X/s)` at the true primes, `X = 10⁴ … 10⁷`. The largest deviation grows at most 5 % per
  decade.
- **Reading.** A zero `½ + δ + iγ` off the line would show up as extra rapidity: a band excess growing like `X^δ`, which
  OpenAI's comparison turns into `m(S − log q) ≥ m^ξ`.

## 3. Their pressure is a Bose gas on the rapidity, and the primon gas is in it

OpenAI's upper bound runs on a pressure, a free energy per copy over tensor powers, integrated against a Bose measure
(paper "The Bose measure", l. 3977–4012):
- the wire pressure is `|x| log 1/(1 − e^{−a/|x|})`, one Bose mode of energy `a` at temperature `|x|`;
- `tail t x = 1/(t(e^{x/t} − 1))` is the Bose–Einstein occupation;
- `axis t x = 1/(4t² sinh²(x/2t))` is the projected density.

**Proved**:
- `axis_eq_tsum`: `axis 1 x = Σ n e^{−n x}` (the Bose–Einstein series).
- `tail_rapidity`: the occupation at energy `2η = log q` is `1/(q − 1)`.
- `axis_rapidity`: the density there is `q/(q − 1)²`.
- `kappa_and_bose`: the coupling `κ = 4q/(q + 1)²` of `RH.BoostRotation` (ym_gap's `κ`) is `sech² η`, and four times the
  Bose density at `2η` is `csch² η`. So `1/κ − 1/(4·axis) = cosh² η − sinh² η = 1`: `κ` and the Bose density are the cosh
  and sinh of one rapidity.
- `potential_primon`: the Bose potential at energy `log q`, temperature `1/s`, is `−log(1 − q^{−s})`, the logarithm of
  the Euler factor at `q`. OpenAI's pressure is built from bosonic primon modes.
- `fermion_eq_bose_sub`: the record's fermionic primon factor `1 + q^{−s}` (`RH.Thesis.PrimonGasLeeYang`, whose finite
  gas has its zeros on `Re s = 0`) is the difference of two Bose potentials, at temperatures `1/s` and `1/(2s)`.

**Reading.** A tag lowers each power's energy by `d_p log p` at every band prime, which is a chemical potential. The
pressure itself, with tags, was not computed.

## 4. Dwork's root sits on the split side of the Frobenius pair

**Proved**:
- `frobenius_pair_boost`: the Frobenius pair `{1, p}` of the rung `p + 1` has sum `2√p cosh η_p` and difference
  `2√p sinh η_p`.
- `dwork_rung`: OpenAI's Dwork datum (`LocalData.pi`, `π^{p−1} = −p`) at the rung `p + 1`. The exponent `p − 1` is twice
  the horizon gap `r₊ − r₋`, and `p + 1` is twice the horizon sum. The tag sits on the difference, the rung on the sum.
- `beta_boost`: the unit of lowering per tag, `LocalData.beta = c (p − 1)/p² log p`, equals
  `c (2√p sinh η_p)/p² · 2η_p`.

**Measured** (`tensor_physics` (a)): for every prime `p ≤ 31`, `π ∈ ℚ_p(ζ_p)`, the field of the split torus `𝔽_p^×`
(order `p − 1`), by Hensel from `u = −p/(ζ − 1)^{p−1} ≡ 1 mod (1 − ζ)`. Globally `ℚ(π) = ℚ(ζ_p)` only at `p = 2, 3`; from
`p = 5` the discriminants differ (extra ramification at the primes dividing `p − 1`).

**Reading.** The record's `FrobTorus` doubles the nonsplit torus to `p + 1 = D` (the cosh side), and Dwork's tag lives
on the split torus `p − 1` (the sinh side). Both are the same Frobenius pair.

## 5. Two Frobenius maps over ℤ, one over a curve

- **Proved**: `scale_digit_frobenius`. At a regular scale `m = q^u`, `b^m = b` in `ZMod q` for every digit. This is the
  multiplicity of OpenAI's construction, and its function-field model is Bombieri's `r`-th power.
- **Reading.** Over a curve, Bombieri uses one Frobenius twice. Over ℤ, OpenAI uses:
  - Frobenius at every band prime `p`, for the tags (`x^p ≡ z mod p`). These are the record's rungs at `p`, where
    Frobenius = Hecke on the shtuka (`ssGenus`).
  - Frobenius at the digit prime `q`, for the multiplicity.

  `tensor_watch` puts LevelZ's linear loss at exactly the band primes, those comparable to `x`. The record's
  function-field original is `riemann_hypothesis_hec_vendored`.

## Not done and not read

- No door. These are joins between Tom's physics objects and OpenAI's definitions; nothing here applies them to a root
  (`dag/backlog.tsv`).
- The pressure with tags was not computed, and no tensor price on a three-site tensor was computed.
- Ties 4 and 5 in their "Reading" parts are not tested.
- The Kerr rung here is `DoublingChain`'s. `KerrComplexTime` was not used; `FrobTorus` and `ShtukaRungs` were used
  through their statements and `dag/STATE.md`, not reread line by line. Of OpenAI's `Pressure/*` only `Measure/Defs`, `Measure/Hyperbolic`, `Measure/Hinge` and
  `Tag/Data`, `Tag/Dwork` were read.
