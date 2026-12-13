# class_gauge_bridge: a Ramanujan step against the one-link SU(2) class law (2026-12-13)

Tom, 2026-12-13: "Yes, build it".

The Lean is in the tree: `Vendor/Whole/Dec13/ClassGaugeBridge/ClassGaugeBridge.lean`, module
`Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge`, namespace `RH.ClassGaugeBridge`, imported by `Vendor.lean`. Mathlib
only, plus `RH.BoostRotation` (same folder date). Built with `lake build Vendor.Whole.Dec13.ClassGaugeBridge.ClassGaugeBridge`.
`Axioms.lean` here prints its 45 theorems into `axioms.out`: every one is `[propext, Classical.choice, Quot.sound]`, no
`sorry`. Numbers: receipt `compute/receipts/2026-12-13_class_gauge_bridge/`, script
`compute/sage/class_gauge_bridge/class_gauge_bridge.py`.

The setup is restated from the mathematics; no Lean from any other repository is copied, imported or quoted.

## What it says

| Theorem | Statement |
|---|---|
| `clebschGordan` | `χ₁ χ_{k+1} = χ_{k+2} + χ_k` (`χ₁ = 2 cos θ`): the tensor rule `½ ⊗ (k+1)/2 = (k+2)/2 ⊕ k/2` |
| `hecke_tensor` | gluing once more at the prime on matter `λ = 2√q cos θ`: `T_p T_{p^{k+1}} = √q^{k+2}(χ_{k+2} + χ_k)` (from `heckePow_rotation`) |
| `classWeight`, `classZ`, `classMoment`, `decayRatio`, `r1` | the one-link law `e^{2β cos θ} sin²θ` on `[0, π]` (Weyl's class density times the Wilson weight `e^{β tr U}`), its normalisation, its spin-`k/2` moment, the ratio `∫ χ_k w / ((k + 1) ∫ w)`, and `r1 = decayRatio 1` |
| `classZ_pos`, `abs_decayRatio_le_one` | the law is positive at every coupling; `|decayRatio k β| ≤ 1` |
| `classZ_zero`, `decayRatio_zero` | strong coupling is Haar, the Sato–Tate law: `∫₀^π sin² = π/2`, and every harmonic `k ≥ 1` has ratio `0` at `β = 0` |
| `moment_ibp`, `width_ibp` | the two integrations by parts: `3 ∫ cos θ · w = 2β ∫ e^{2β cos θ} sin⁴θ` (against `sin³θ e^{2β cos θ}`) and `2β ∫ (1 − cos θ) w = 2 ∫ w − ∫ e^{2β cos θ}(1 − cos θ)` (against `sin θ (1 − cos θ) e^{2β cos θ}`) |
| `r1_zero`, `r1_nonneg`, `r1_pos`, `r1_le` | `r1 0 = 0`; `0 ≤ r1 β ≤ 2β/3` for `β ≥ 0`, `> 0` for `β > 0` |
| `r1_lt_one`, `mul_one_sub_r1_lt_one`, `one_sub_inv_lt_r1`, `tendsto_r1_atTop` | `r1 β < 1` and `β (1 − r1 β) < 1` at every coupling, so `1 − 1/β < r1 β` and `r1 → 1` as `β → ∞` (weak coupling) |
| `continuous_classZ`, `continuous_classMoment`, `continuous_decayRatio`, `continuous_r1` | every ratio is continuous in the coupling |
| `cross_pos`, `r1_strictMono` | `M₁(a) Z(b) < M₁(b) Z(a)` for `a < b`, by the symmetrised kernel `(2cos θ − 2cos φ)(w_b(θ)w_a(φ) − w_a(θ)w_b(φ)) > 0`; so `r1` is strictly increasing |
| `exists_r1_eq` | every level in `[0, 1)` is `r1` of some `β ≥ 0` (intermediate value theorem) |
| `couplingStar`, `couplingStar_spec`, `r1_couplingStar`, `couplingStar_unique` | **the bridge**: for `q > 1` exactly one `β*(q) ≥ 0` has `r1 β*(q) = sech(½ log q) = 2√q/(q + 1)` |
| `couplingStar_bounds` | `3 sech η/2 ≤ β*(q) < 1/(1 − sech η)` |
| `gauge_slower_above`, `gauge_slower_strict` | for `β' ≥ β*(q)` and `|λ| ≤ 2√q`: `|λ|/(q + 1) ≤ sech η ≤ r1 β'` (strict on the right past `β*`): above `β*(q)` the gauge step decays more slowly than every Ramanujan step at `q` |
| `gauge_faster_below` | for `β' < β*(q)`: `r1 β' < 2√q/(q + 1)`, so the extremal Ramanujan step (`|λ| = 2√q`) decays more slowly than the gauge step |

Helpers `hasDerivAt_F1`, `hasDerivAt_F2`, `classMoment_one`, `classMoment_one_eq`, `r1_eq`, `r1_eq_sin4`, `one_sub_r1`,
`integral_sin4_pos`, `sech_rapidity`, `sech_mem_Ico` are listed in `Axioms.lean` too; the private kernel lemmas are used by
`cross_pos`.

## Doors

`hecke_tensor` applies `RH.BoostRotation.heckePow_rotation`; `gauge_slower_above` and `gauge_slower_strict` apply
`RH.BoostRotation.decay_le_time_dilation`. No door to RH or GRH: `dag/backlog.tsv` row `no door: RH.ClassGaugeBridge`.

## The numbers (receipt `2026-12-13_class_gauge_bridge`, VERDICT PARTIAL)

`r1(β) = I₂(2β)/I₁(2β)` to 6.7e−16 on 18 couplings in `[0, 30]`; `Z(0) = π/2`; `decayRatio k 0 = 0` for `k = 1..5`;
every value inside the Lean bounds and increasing.

| q | sech η | β*(q) | β_W, plaquette (2β*) | β_W, 4D link with six aligned staples (β*/3) |
|---|---|---|---|---|
| 2 | 0.94281 | 12.98257 | 25.965 | 4.3275 |
| 3 | 0.86603 | 5.45638 | 10.913 | 1.8188 |
| 5 | 0.74536 | 2.78014 | 5.5603 | 0.9267 |
| 7 | 0.66144 | 2.02329 | 4.0466 | 0.6744 |
| 11 | 0.55277 | 1.43271 | 2.8654 | 0.4776 |
| 2¹¹ (Δ) | 0.04417 | 0.08846 | 0.1769 | 0.0295 |
| 2¹⁴ | 0.01562 | 0.03125 | 0.0625 | 0.0104 |

Normalisations: Wilson's action `(β_W/2) tr U_p`. One plaquette has `β' = β_W/2`. A 4D link sees `(β_W/2) tr(U S)` with `S`
the sum of its six staples, `S = κV`, `V ∈ SU(2)`, `0 ≤ κ ≤ 6`, so `β' = κ β_W/2 ≤ 3β_W`.

Against the SU(2) crossover `β_W ≈ 2.30` at time extent 4 (the brief's value; not found in rh-lean's own record): `β*(2)` is
not there in either normalisation (negative, `LIVE_PROOF.md` §8). At `β_W = 2.30` a link has `β' ≤ 6.90`, where
`r1 = 0.8934 < sech(½ log 2) = 0.9428`: every link at the crossover is below `β*(2)`. Post hoc: `β*(q)` sits at
`β_W = 2.30` for `q = 15.35` (plaquette) or `q = 2.63` (aligned staples), neither a prime power.

## What it does not do

It does not decide whether a class model exists for the 4D gauge theory at weak coupling (ym_gap's `ClassDefect`: a class
model cannot outrun the gauge correlations). It fixes, for each `q`, the one coupling past which a one-link class law decays
more slowly than any Ramanujan step at `q`. The 4D link's effective coupling depends on the staple norm `κ`, a dynamical
quantity not computed here. Higher harmonics: `decayRatio k` is defined, bounded, continuous and zero at `β = 0`;
its monotonicity and limit are proved only for `k = 1`.
