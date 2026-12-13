# boost_rotation: the gap is a boost against a rotation (2026-12-13)

Tom, 2026-12-13: "it can't outrun so the lag is the mas gap between the angles.. phi"; "why we get the relatisitiv
dilation invariance in here as well"; "Yes, prove it here should be on the same pin".

The Lean is in the tree, not here: `Vendor/Whole/Dec13/BoostRotation/BoostRotation.lean`, module
`Vendor.Whole.Dec13.BoostRotation.BoostRotation`, namespace `RH.BoostRotation`, imported by `Vendor.lean`. Mathlib only.
Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`), the same as Seth's lattice-collab `yang-mills` branch, so the module can be
used there unchanged. Built with `lake build Vendor.Whole.Dec13.BoostRotation.BoostRotation`; `Axioms.lean` here prints the
axioms of its 48 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no `sorry`.

## What it says

A step of degree `q + 1` whose other eigenvalues obey Ramanujan's bound `|λ| ≤ 2√q` is special relativity at rapidity
`η = ½ log q`:

| Theorem | Statement |
|---|---|
| `cosh_rapidity`, `vacuum_eq` | the vacuum is a boost: `q + 1 = 2√q cosh η` |
| `tanh_rapidity` | its velocity is `(q − 1)/(q + 1)` |
| `angle_of_ramanujan` | matter is a rotation: `λ = 2√q cos θ` with `θ` real |
| `decay_ratio` | the decay per step is rotation over boost: `λ/(q + 1) = cos θ / cosh η` |
| `decay_le_time_dilation`, `sech_rapidity_eq`, `time_dilation_lt_one` | no mode outruns the time dilation `1/γ = sech η = √(1 − v²) < 1` |
| `kappa_eq_sech_sq` | ym_gap's contraction `κ = 4q/(q + 1)²` (`LatticeClasses.contracts`) is `sech² η` |
| `gap_eq`, `gap_ge`, `gap_pos` | the gap is the lag between the angles: `(q + 1) − λ = 2√q (cosh η − cos θ) ≥ (√q − 1)² > 0` |
| `level23_golden` | level 23, `q = 2` (velocity 1/3): `φ = 2√2 cos θ`, decay `φ/3`, contraction `(φ/3)² < sech² η = 8/9`, gap `3 − φ > 0` |
| `rank16_gap_angles` | the rank-16 genus, `q = p¹¹`, given Deligne: `(1+p+p²+p³)(1 + p¹¹ − τ(p))` = ladder × `2√(p¹¹)(cosh η − cos θ_p)` > 0 |

`gap_ge` at `q = 3` is ym_gap's `ClassCount.strong_gap`, `(√3 − 1)²`.

## Range `k`: the harmonics (added 2026-12-13)

Tom: "so weak coupling must be longer range stuka to stukah coupling maybe by wave or dimensional mismatch harmonics";
"Yes, add it".

| Theorem | Statement |
|---|---|
| `heckePow` | gluing `k` times at one prime: Hecke's recursion `a_{k+2} = λ a_{k+1} − q a_k` (`T_{p^k}` on an eigenvector) |
| `su2Char`, `su2Char_succ_succ`, `su2Char_mul_sin` | the character of the spin-`k/2` representation of `SU(2)` at the rotation by `θ`, `Σ_j cos((k − 2j)θ)`; its recursion; Weyl's formula `χ_k(θ) sin θ = sin((k + 1)θ)` |
| `heckePow_rotation` | matter at range `k`: `a_k = √q^k χ_k(θ)`, the `k`-th harmonic of the angle |
| `boostChar`, `heckePow_boost`, `heckePow_vacuum`, `vacuum_eq_boostChar` | the vacuum at range `k`: `1 + q + ⋯ + q^k = √q^k B_k(η)`, the same harmonic of the boost |
| `abs_su2Char_le`, `long_range_decay` | at range `k`, under Ramanujan, matter against the vacuum is `≤ (k + 1) e^{−kη}`: the decay rate per gluing is the rapidity |

The characters `χ_k` are the functions Seth's 2D transfer is diagonal in (`YMCentre/Toy2D`), so range-`k` coupling of the
shtuka and spin-`k/2` harmonics of the gauge link are the same functions of the angle. Not proved here: Sato–Tate for `Δ`
(its angles are Haar-distributed on the classes of `SU(2)`, the `β = 0` Wilson link), and anything about a long-range class
model at weak coupling, which stays open.

## The speed limit across dimensions (added 2026-12-13)

Tom: "we think the great the energy the higher dimension the shtuka / kerr blackhole is"; "its still imited by the speed of
light and dilartion"; "Yes, add it".

| Theorem | Statement |
|---|---|
| `rapidity_mul`, `rapidity_pow` | rapidities add: `η(qr) = η(q) + η(r)`, `η(p^m) = m η(p)` |
| `rapidity_up_eight` | the photon's outer pair in dimension `m + 2` sits at `1` and `p^m`; eight dimensions up is a boost of rapidity `4 log p`, the `ε⁴` of `RH.ShtukaFamily`'s compression |
| `tanh_add_eq`, `tanh_four_log`, `velocity_up_eight` | velocities compose by the relativistic law; the eight-dimension boost has velocity `(p⁸ − 1)/(p⁸ + 1)` |
| `velocity_lt_light`, `velocity_tendsto_light` | every velocity is below light, and up the dimensions it tends to light |
| `time_dilation_le`, `time_dilation_tendsto_zero` | the time dilation is at most `2/√q` and tends to zero up the dimensions |
| `velocity_rank8`, `velocity_rank16`, `velocity_delta` | at `p = 2`: `63/65` (rank 8), `16383/16385` (rank 16), `2047/2049` (`Δ`, `q = 2¹¹`) |

Not proved: that physical energy is the family's dimension (the reading "higher energy, higher dimension, with dimension
growing like the log of the energy" is consistent with these theorems, not derived from them).

## Prior work: ym_gap had the core first

ym_gap (latticedefect/ym_gap, its own pin, Lean 4.32.0) proved the first part on 2026-11-23, from Tom's "glueballs and
angles weinberg weak dilation": `LadderGap.contraction_eq_sech` (the contraction `2√q/(q + 1)` is `sech(½ log q)`), and
`WickAngle` (`wickAngle q = gd(½ log q)`, the Gudermannian; `cos_wickAngle_eq_sech`; `heckeSpan_ge`, `one_lt_heckeSpan`;
`no_integer_rung`: no integer `q` has `sin²(wickAngle q)` strictly between `1/9` and `1/4`, where every measured `sin²θ_W`
lies). Its `PLAN.md` Γ2 states the rotation cost `q + 1 − 2√q cos θ ≥ (√q − 1)²`. This module restates that part on rh-lean's
pin (the one lattice-collab uses) so it can be imported here and there; new here are the harmonics (`heckePow_rotation`,
`su2Char_mul_sin`, `vacuum_eq_boostChar`, `long_range_decay`) and the rank-16 genus join (`rank16_gap_angles`).

## What it does not do

These are identities of the walk. They do not touch the open step of the Yang–Mills gap: ym_gap's `ClassDefect`
(`letter_ge_of_slow`, `no_model_of_fast`) shows a class model cannot outrun the gauge correlations and none exists at
OpenAI's reference coupling with free letters; Seth's open input is `ScheduleOneSidedRPDecay` (K < UJ) at weak coupling.
In Seth's branch the class kernel is the gauge step only in 2D (`toy2D_vacuum_gap_unconditional`) and for one 4D link with
the rest held fixed (`fourD_link_conditional_Z_eq_toy2D_Zβ`).

## Next join

When unit 64 lands `RH.Rank16Holonomy.gap16` in the tree: `gap16 p` equals the right side of `rank16_gap_angles`
(one line from `massGap_rank16_lattice`'s formula).
