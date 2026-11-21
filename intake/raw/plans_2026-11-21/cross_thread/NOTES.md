# cross_thread (2026-11-21): the photon boosts, matter twists, and two primes' threads pin matter to the line

Tom: "the reason photon has that negative is the it just jumping its the cones just moving.. matters can't do it twists and
snakes back and it the twist it related to the spectral gemoetry that it takes on", "think of a nut that is cross threaded",
"that is matter", "that is why the electron and alpha is 1/37 its the duty cycle only time it can absorb or emit a photon".

`CrossThread.lean` (namespace `RH.CrossThread`), built by `build.sh` (4 s) against the built tree and the intake module
`PrimeDimensions` (`.lake/intake_build/`). `CrossThread.out`: no error, no `sorry`, 11 theorems on
`[propext, Classical.choice, Quot.sound]`.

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
  rung.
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
