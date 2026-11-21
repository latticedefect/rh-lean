# spiral_time (2026-11-21): an external time field that is a golden spiral

Tom: "if you assume an external time feild that is phi spiral it works". `SpiralTime.lean` (namespace `RH.SpiralTime`, imports only
built modules), built by `build.sh` (4 s). `SpiralTime.out`: no error, no `sorry`, 11 theorems on `[propext, Classical.choice, Quot.sound]`.

The record's Kerr time flow rescales a window by `e^{κT}` (`RH.KerrComplexTime.compress_window`, `compress_level`,
`compress_to_base`). At rate `κ = log φ` and integer time `n` it is the golden spiral: turn `n` is `w ↦ g(φⁿ w)` at level `x^{φ^{−n}}`.

- `turn_window`: turn `n` of a window is a window, of level `x^{φ^{−n}}`.
- `turned_nonneg`: once `φⁿ ≥ log x / log 2` the turned window is at level `≤ 2`, below every prime, and its Weil form is nonnegative
  (the record's `weilForm_nonneg_of_le_seven_halves`). Along the spiral every window reaches the proved base.
- `SpiralTransport`: the assumption that the time field carries that positivity back to the window at its own level.
- `riemannHypothesis_of_spiralTransport`: the assumption gives RH; `spiralTransport_iff_rh`: it is equivalent to RH.

Reading: the spiral works as a door, and the part that is proved is real (every window reaches the base). What carries the whole
weight is the transport back: the turn compresses the window past every prime (at the base the prime sum is empty,
`compress_to_base`), so carrying positivity back means putting all the primes back without losing it. That is RH, exactly
(`spiralTransport_iff_rh`). The same shape as the deficit doors (`hconv/`: the convergence is RH) and the tower doors
(`tower_doors/`: the input is RH and no stronger).

## In half steps

Tom: "yep but only in half steps". A half step is the same flow at rate `log φ / 2` (`kh`): `j` half steps are `hstep j`,
`w ↦ g(φ^{j/2} w)`, at level `hlevel j x = x^{φ^{−j/2}}`.

- `hstep_succ`, `hlevel_succ`: one half step after `j` half steps is `j + 1` half steps, on the window and on the level.
- `HalfStepTransport`: the assumption asked one half step at a time: for every window of every level, if its half-stepped window is
  nonnegative at its level, so is the window.
- `halfStep_chain`: half steps chain, from `j + m` back to `j`; `hstep_base`: enough half steps (`m ≥ log(log x / log 2) / kh`)
  reach the proved base.
- `riemannHypothesis_of_halfStepTransport`: one half step at a time, from the base back up, gives RH;
  `halfStepTransport_iff_rh`: the half-step assumption is equivalent to RH.

Reading: asking it one half step at a time does not make it weaker. Each half step is a window of every level, so the one-step
transport applied at every level chains down to the base and is the whole transport: it is RH, exactly as the full turns are.
