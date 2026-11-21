# mode_clock (2026-11-21): matter experiences time, the photon goes straight

Tom: "yeah it flows imaginary through time straight it doesn't experinece it.. matter experineces it".

`ModeClock.lean` (namespace `RH.ModeClock`, imports Mathlib and the built `RH.Counting.D.rh_iff_strip`), built by `build.sh`
(5 s). `ModeClock.out`: no error, no `sorry`, 13 theorems on `[propext, Classical.choice, Quot.sound]`.

## What was already in the record

`RH.KerrComplexTime` (`Vendor/Whole/Nov07/KerrComplexTime.lean`): `boost_mul` (the boost keeps `uv`), `rotation_periodic` (in
complex time `t = iτ` the boost is a rotation of period `2π/κ`), `wick_lapse_norm` (the Wick-rotated lapse has modulus one), at
one Kerr horizon. `RH.LightCone`: the mode's light-cone coordinate `p^(s−½)`, `rest_frame`, `re_half_iff_confined`.
`RH.CrossThread` (11-21): the boost / twist split of a mode, `rh_iff_two_threads`. Nothing on a mode's flow as a clock.

## What is new, in Lean

A mode's flow in the prime's time `t = log p` is `flow s t = e^{(s−½)t}` (`flow_log`: at `t = log p` it is `p^(s−½)`).
`flow_polar`: `flow s t = e^{(σ−½)t} · e^{iγt}`, the boost times the clock `clock s t = γt`.

- Matter. `line_iff_unit`: the flow stays on the unit circle exactly when `σ = ½`. `line_periodic`: on the line a twisting
  mode's flow comes back with period `2π/γ`.
- Off the line and the photon. `offLine_injective`: off the line the flow never repeats. `real_iff_ray`: the flow stays on the
  positive real ray exactly when `γ = 0`: no clock. `photon_at_prime`: the photon `s = 1` reaches `√p` at `t = log p`.
- `periodic_iff_line`: a flow comes back (has a nonzero period) exactly when `σ = ½`. Door `rh_iff_zeros_clocks`: RH holds iff
  every nontrivial zero's flow comes back.
- Imaginary time. `flow_wick`: the flow of `s` at time `iτ` is the flow of `wick s = ½ + i(s − ½)` at time `τ`.
  `wick_line_iff`, `wick_real_iff`: Wick rotation takes the real modes onto the line and the line onto the real modes.
  `wick_photon`: the photon in imaginary time is `½ + i/2`, on the line.

## Reading

Matter's flow is all clock. Its size never changes, it only turns, and it comes back. The photon's flow has no clock: it
goes straight out along the ray, and at the prime it is the horizon `√p`. In imaginary time the two swap: the photon becomes a
mode on the line at height `½`, matter becomes a ray. That is the record's Kerr statement (the boost is a rotation in complex
time) on the modes. As a door, `rh_iff_zeros_clocks` is RH said per zero: its open input is that every zero's flow comes back,
which is the line itself.

## Two snakes swap homes (Tom: "the birds flys away bbut the snake always finds it way home", "could be two snakes and swap homes")

`partner s = 1 − s̄`, the functional-equation partner: the same twist `γ`, the opposite boost (`partner_re`, `partner_im`,
`partner_partner`). `flow_partner`: the partner's flow at `t` is the mirror of the mode's at `−t`: it lives where the mode came
from. `pair_flow`: together they are a pure twist, `flow s t · flow (1 − s̄) t = e^{2iγt}`, whatever `σ`; `pair_unit`,
`pair_periodic`: the pair keeps size one and comes back with period `π/γ`. `offLine_pair`: off the line each one alone never
repeats, the pair always comes home. 18 theorems printed in `ModeClock.out`, no `sorry`, standard axioms.
