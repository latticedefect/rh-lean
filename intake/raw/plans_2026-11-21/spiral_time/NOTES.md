# spiral_time (2026-11-21): an external time field that is a golden spiral

Tom: "if you assume an external time feild that is phi spiral it works". `SpiralTime.lean` (namespace `RH.SpiralTime`, imports only
built modules), built by `build.sh` (4 s). `SpiralTime.out`: no error, no `sorry`, 5 theorems on `[propext, Classical.choice, Quot.sound]`.

The record's Kerr time flow rescales a window by `e^{κT}` (`RH.KerrComplexTime.compress_window`, `compress_level`,
`compress_to_base`). At rate `κ = log φ` and integer time `n` it is the golden spiral: turn `n` is `w ↦ g(φⁿ w)` at level `x^{φ^{−n}}`.

- `turn_window`: turn `n` of a window is a window, of level `x^{φ^{−n}}`.
- `turned_nonneg`: once `φⁿ ≥ log x / log 2` the turned window is at level `≤ 2`, below every prime, and its Weil form is nonnegative
  (the sealed `weilForm_nonneg_of_le_seven_halves`). Along the spiral every window reaches the proved base.
- `SpiralTransport`: the assumption that the time field carries that positivity back to the window at its own level.
- `riemannHypothesis_of_spiralTransport`: the assumption gives RH; `spiralTransport_iff_rh`: it is equivalent to RH.

Reading: the spiral works as a door, and the part that is proved is real (every window reaches the base). What carries the whole
weight is the transport back: the turn compresses the window past every prime (at the base the prime sum is empty,
`compress_to_base`), so carrying positivity back means putting all the primes back without losing it. That is RH, exactly
(`spiralTransport_iff_rh`). The same shape as the deficit doors (`hconv/`: the convergence is RH) and the tower doors
(`tower_doors/`: the input is RH and no stronger).
