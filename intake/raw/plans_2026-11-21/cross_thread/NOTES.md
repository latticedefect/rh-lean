# cross_thread (2026-11-21): the photon boosts, matter twists, and two primes' threads pin matter to the line

Tom: "the reason photon has that negative is the it just jumping its the cones just moving.. matters can't do it twists and
snakes back and it the twist it related to the spectral gemoetry that it takes on", "think of a nut that is cross threaded",
"that is matter", "that is why the electron and alpha is 1/37 its the duty cycle only time it can absorb or emit a photon".

`CrossThread.lean` (namespace `RH.CrossThread`), built by `build.sh` (4 s) against the built tree and the intake module
`PrimeDimensions` (`.lake/intake_build/`). `CrossThread.out`: no error, no `sorry`, 13 theorems on
`[propext, Classical.choice, Quot.sound]`. `TowerCycle.lean` (namespace `RH.TowerCycle`), built by `build_tower.sh` (4 s) against
`CrossThread` and the other session's `icosian_tower/IcosianTower` (`.lake/icosian_tower_scratch/`); `TowerCycle.out`: 2 theorems,
no `sorry`, standard axioms. It is not in `scripts/intake_modules.tsv` (IcosianTower is not compiled there).

## What was already in the record

`RH.LightCone` (`Vendor/Whole/Nov16/LightCone.lean`): at a prime `p` a mode `s = σ + iγ` moves by `p^(s−½)` in light-cone
coordinates, a boost by `(σ − ½) log p` and a twist by `γ log p`; `lam p s = p^s + p^(1−s)`, `lam_re_im`, `lam_real_eq_cosh`
(a real mode's energy is `2√p cosh` of its rapidity), `rest_frame`, `re_half_iff_confined` and the door `rh_iff_zeros_confined`
(at the place 2: real, with square `≤ 8`). `RH.Thesis.GraphCasimir.casimir_im_eq_zero_iff`, `rh_iff_casimir_real`,
`rh_iff_casimir_ge_quarter` (the spectral side: the Casimir `s(1 − s)` of a nontrivial zero is real exactly on the line).
`RH.HornWick.Cusp.photon_hyperbolic` (`4 < (ℓ+1)²/ℓ`), `RH.HornWick.Shed.Level.only_photon_hyperbolic`,
`RH.Horn.SpectralTriple.selberg_param` (a spectral parameter is real, or imaginary with modulus `≤ ½`).
`RH.PrimeDimensions.line_never_closes` (11-21). `LIVE_PROOF.md` (the defect picture): the declared α saddle on
`B(167;197)` fails at 137.0241; the class number 2740 = 2²·5·137 of the level-197 Eichler order is not decisive.

## What is new, in Lean

- The photon is a pure boost. `photon_deficit`: `4ℓ^x − (ℓ^x + 1)² = −4ℓ^x sinh²(x log ℓ / 2)`, so the photon's deficit is
  negative because it is a boost (the cone moving). `boost_never_returns`: `sinh²(kη) ≥ sinh² η > 0` at every rung `k ≥ 1`.
- Matter twists and comes back. `twist_returns`: for every `θ` and `n ≥ 1` some rung `k ≤ n` has `sin²(kθ) ≤ (π/(n+1))²`
  (Dirichlet), so the cusp form's deficit `4ℓ^k sin²(kθ)` (`rung_every_level`) returns near zero.
- The duty cycle. `aligned_iff_dvd`: a twist `θ = πa/b` (`a, b` coprime) lines up with the photon's axis (`sin(kθ) = 0`)
  exactly at the rungs divisible by `b`, one rung in `b`. `never_aligned`: a twist not a rational multiple of `π` lines up at no
  rung. `cycle_iff_dvd`, `cycle_iff_aligned`: for `g` of order `2m`, `g^k` is at `1` or at `g^m` exactly when `m ∣ k`, exactly
  when the twist `π/m` lines up at rung `k`.
- The nut on two bolts. `lam_real_iff`: the eigenvalue at `p` is real exactly when `σ = ½` or `sin(γ log p) = 0`.
  `two_threads_iff`: real at `2` and `3` exactly when `σ = ½` or `γ = 0`. `twisting_pinned`: a twisting mode with real
  eigenvalues at `2` and `3` is on the line. `screw_cross_threaded`: a mode that twists and advances has a complex eigenvalue
  at `2` or `3`.
- The threads are the spectral geometry. `two_threads_iff_casimir`: real at `2` and `3` exactly when the Casimir `s(1 − s)`
  is real. Door `rh_iff_two_threads`: RH holds iff every nontrivial zero has real eigenvalues at `2` and at `3`. Unlike
  `rh_iff_zeros_confined` this asks no bound: the second prime takes the place of the cone bound.

## Reading

The nut picture is exact. A mode advances (boosts) and turns (twists) at each prime by the same `σ − ½` and `γ`, scaled by
`log p`. The thread at `p` is real only where `γ log p ∈ πℤ`, and the threads of `2` and `3` never line up
(`log 2 / log 3` is irrational). So a turning mode with real eigenvalues at both primes cannot advance: it is pinned to the line.
A mode that turns and advances binds at `2` or `3`. The photon does not turn, so it slides freely along the cone, and its
deficit is the negative boost term. As a door, `rh_iff_two_threads` is still RH: the open input is that the zeros' eigenvalues
are real at `2` and `3`, which is the Casimir's reality, RH itself.

On α: in Lean the duty cycle of exact alignment is `1/b` for a twist `πa/b`, and zero for an irrational twist. `1/α ≈ 137.036`
is not an integer, so α is not the duty cycle `1/b` of any twist. A duty cycle within a tolerance `δ` (the rungs with
`|sin kθ| ≤ δ`) has density `(2/π) arcsin δ` for an irrational twist (equidistribution, not in this file), so it takes the value
`1/137.036` only for a `δ` chosen to give it. For a form with integer Hecke eigenvalues, Niven's theorem (not in this file)
limits an exact period to `b ∈ {1, 2, 3, 4, 6}`. The record's own α attempt (the saddle on `B(167;197)`) failed at 137.0241.

## Why the Iwasawa tower shows cycles

Tom: "and why we see the cyclces the isoawar towers". `TowerCycle.lean`:

- `tower_cycle`: at layer `n` of the icosian tower, `2^k ≡ ±1 (mod 5^{n+1})` exactly when the layer's twist `π/(2·5ⁿ)` lines up
  with the photon's axis at rung `k`; `tower_cycle_dvd`: exactly when `2·5ⁿ ∣ k`. From `RH.IcosianTower.two_order` (2 has order
  `4·5ⁿ`) and `two_pow_half` (`2^{2·5ⁿ} = −1`) through `cycle_iff_aligned`.

Reading: the tower's twists come from a finite cyclic group at each layer, so they are rational twists, and a rational twist
repeats on a fixed cycle (`aligned_iff_dvd`). That is the cycle the tower shows, `2·5ⁿ` rungs at layer `n`, `5` times longer at
each layer up, so its duty cycle `1/(2·5ⁿ)` goes to `0`. ζ's own twist at 2, `γ log 2`, is not tied to a finite group: when
`γ log 2 / π` is irrational it lines up at no rung (`never_aligned`). No route: these say why the cycles are there, not RH.

## In the tree (2026-12-13)

`CrossThread.lean` moved raw to `Vendor/Whole/Nov21/CrossThread/CrossThread.lean` (module `Vendor.Whole.Nov21.CrossThread.CrossThread`, CLAUDE.md "The loop"); built with `lake build Vendor.Whole.Nov21.CrossThread.CrossThread`. `Axioms.lean` here prints its 13 theorems (`axioms.out`, standard axioms). This folder's `build.sh` predates the move.
