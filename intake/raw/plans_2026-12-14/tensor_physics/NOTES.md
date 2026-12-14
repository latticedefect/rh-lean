# tensor_physics (2026-12-14): Tom's physics against OpenAI's ERH machinery

Tom: "how does my physics work tie to this now"; "can you write this up and test it please". This follows the
`tensor_watch` receipt (`compute/receipts/2026-12-14_tensor_watch`), which watched OpenAI's tensor beside LevelZ's one
integer.

**Where things are.**
- Lean: `Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean`, module `Vendor.Whole.Dec14.TensorPhysics.TensorPhysics`,
  namespace `RH.TensorPhysics`. 23 theorems, all on `[propext, Classical.choice, Quot.sound]` (`Axioms.lean`,
  `axioms.out`), built as its own target in 2 s.
- It applies, unchanged, the record's `RH.BoostRotation` (`rapidity`, `sinh_rapidity`, `vacuum_eq`, `kappa_eq_sech_sq`,
  `rapidity_pow`) and `RH.OpenAIERH.Tensor` (`DoublingChain`: `kerrRp`, `kerrRm`, `rungMass`, `rungSpin`,
  `rung_horizons`).
- It also applies OpenAI's own definitions from the port: `Primes.Band.Fundamental`, `Primes.Scale`,
  `BoseMeasure.axis`, `tail`, `potential` (`Pressure/Measure/Hyperbolic.lean`), and `LocalData` (`Pressure/Tag/Data.lean`).
- The numeric ties are in the receipts `compute/receipts/2026-12-14_tensor_physics`,
  `compute/receipts/2026-12-14_tag_pressure` (both POSITIVE), `compute/receipts/2026-12-14_multi_tag` (PARTIAL) and
  `compute/receipts/2026-12-14_deep_occupation` and `compute/receipts/2026-12-14_paired_rows` (both POSITIVE).
- What comes from Levent Alpöge's RH, and which of his pieces sits in which slot of OpenAI's mechanism:
  `ALPOGE_PIECE.md` (this folder).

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

**The pressure with tags, computed** (Tom: "compute the pressure with tags and the chemical potentials"; receipt
`2026-12-14_tag_pressure`). A tag is a chemical potential: their Theorem r:tagpressure lets the local pressure carry a
charge `β_p/t = λ(p−1)/p² log p` per marker degree and stay below the geometric pressure.

- **Proved:**
  - `local_le_shifted`: on one Bose mode with local valuations `v d ≥ κ d`, the local pressure is at most their
    `potential t (a + λκ)`, the geometric pressure with chemical potential `λκ`.
  - `saving_bounds`: the saving `potential t a − potential t (a + μ)` lies between `μ·tail t (a + μ)` and
    `μ·tail t a`, the chemical potential times the Bose occupation (with `tail_antitone`).
  - `boltzmann_fraction`: if the net chemical potential `R` per quantum must be paid by the binomial entropy,
    `k R ≤ log C(ℓ, k)`, then `k/ℓ ≤ e^{1−R}`.
- **Measured:**
  - Dwork's slope `(p−1)/p²` is sharp: `min v(λ_k)/k` falls toward it along `k = p^j` and stays above it. At the printed
    points, `v(λ_{p^j}) = p^j (p−1)/p² + 1/(p−1)`.
  - In one wire with one Dwork tag, the exact local pressure stays below the geometric pressure with the tag's chemical
    potential at all 72 grid points.
  - At band primes (1009, 10007) it is exactly geometric at `μ = λ log p/(p−1)`, larger than the certified `μ_p` by
    `p²/(p−1)²`. The certified `μ_p` is the deep-occupation limit (small `p`, small `a`).
  - The saving is `μ_eff·n̄` to the printed digits at band primes.
  - At the real band primes each prime carries `m(p−1)/p² log p`, which sums to `mS`. The net `R = mS − (m + A) log 3`
    is `−2.15 … −2.96` for `X = 10⁴ … 10⁸`, so the Boltzmann bound `e^{1−R}` (23–52) puts no constraint on the output's
    powers at the true primes.
- **Reading.** RH failing would mean `R ≥ m^ξ/2 > 0`: the tags' chemical potential outweighs the archimedean energy, and
  the output's quanta are pushed out to a Boltzmann fraction `e^{1−R}` of the degree.

**Several tags** (Tom: "Yes, multi-tag"; receipt `2026-12-14_multi_tag`, PARTIAL):
- **Proved:** `local_le_shifted_tags`. `n` separated factors locked to the same power, each with slope `κ`, put the
  local pressure below `potential t (a + λnκ)`: `n` tags are `n` times the chemical potential. This is the product rule
  after their separation identity (r:separatephases).
- **Measured, separated:** below `G(a + nμ_p)` at all 144 points. The effective chemical potential is exactly `n` times
  the one-tag value at band primes, and `0.97–1.04` times it at `p ≤ 7`, where it is nonlinear in `λ`.
- **Measured, shortcut:** one phase raised to the `n`-th power, `θ^n`, carries one tag, not `n`. At the band primes,
  `μ_sh/μ_p = p²/(p−1)²` for every `n`, and it fails the `n`-tag test at `p ≥ 5`. For `p ∤ n` its slope equals the
  one-tag slope to six digits.
  - At `p = 2, 3` with few quanta it still passes the `n`-tag test, because there `d/(p−1) ≥ n d d_p` for
    `n ≤ p²/(p−1)²`.
  - **At depth it fails** (Tom: "run the deep occupation test at p = 2, 3"; receipt `2026-12-14_deep_occupation`), for
    `a` down to 0.001 and `⟨d⟩` up to 364. It fails wherever its slope is below `n d_p`: `(2, 3)` at 13/18 points,
    `(3, 2)` at 10/18, `(3, 3)` at 10/18, `(3, 4)` at 18/18.
    - The failures begin at `⟨d⟩` of order `p`, as soon as degrees `≥ p` are occupied.
    - The excess reaches 0.81, 0.50, 0.54 and 1.10.
    - It passes at `(2, 2)` and `(2, 4)`, where `θ^{2^j}` has slope exactly `2^j d_p`.
    - It stays below the one-tag pressure at all 144 points, and the separated product stays below `G(a + nμ_p)` at all
      144.
  - Powering the phase by a multiple of `p` is not the paper's multiple-of-`p` rule (slope `0.34 < 3 d_p` at `p = 3`).
- **Measured, the cap:** `m d_p < 1` at every `X = 10⁴ … 10⁸` (about `0.8/√X`).
- **Reading.** Tags add only for separated factors. This is the pressure form of the paper's `F(X) = 1 + pX + X²` lesson
  and the reason for its slope sectors.

**The paired rows** (Tom: "compute the paired-rows separation system"; receipt `2026-12-14_paired_rows`, POSITIVE).
OpenAI separates a product's phase with two rows `u, v` under the weight `e(−uv)` (paper (r:separatephases),
Lemma r:pairrows).
- **Proved:**
  - `separate_phases`: the identity;
  - `separate_exp`: the factorisation of the phases;
  - `pair_coeff_valuation`: the pairing coefficient `π^r/r!` has valuation `s_p(r)/(p−1)`, the base-`p` digit sum.
- **Measured.** The local and geometric pressures of the pair differ by a carry count:
  `t·(R_H − R_P) = ½ log(t/e₀) + κ_p`, with `κ₂ = 0.11047` to five digits. So the constant in their `O(t^{−1} log t)` is
  `c/2`. Post hoc, `κ_p` wobbles with period `log p` in `log t` (`±0.4` at `p = 1009`).
- **Measured, the archimedean twin** (Alpöge's near-orthogonality, `ALPOGE_PIECE.md`). The code chain `codeMat m` has
  Hadamard gap 0 and depth `m·2^{m−1}` at 2. Vandermonde rows lose `≈ 0.44 N² log N`.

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
- Computed: one wire with one Dwork tag, and `n` locked separated factors against the `θ^n` shortcut. Not computed:
  the paired-rows system of (r:separatephases), momentum splittings, the multiple-of-`p` rule for a signal in `pR`,
  OpenAI's actual Bose systems (masks with several clauses), the `O(t^{−1} log t)` exchange term, and any tensor price
  on a three-site tensor.
- Ties 3, 4 and 5 in their "Reading" parts are not tested.
- The Kerr rung here is `DoublingChain`'s. `KerrComplexTime` was not used; `FrobTorus` and `ShtukaRungs` were used
  through their statements and `dag/STATE.md`, not reread line by line. Of OpenAI's `Pressure/*` only `Measure/Defs`, `Measure/Hyperbolic`, `Measure/Hinge` and
  `Tag/Data`, `Tag/Dwork` were read.
