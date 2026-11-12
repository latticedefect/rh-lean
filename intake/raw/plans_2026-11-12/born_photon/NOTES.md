# The Born witness with the photon at its exact angle

Tom 2026-11-12: "are you sure you're not missing something we proved the photon exactly with identities and L functions",
"you should fix it".

## What was wrong

`../../plans_2026-11-11/born_floor/` proved that the thesis's Born witness (copied unchanged there: `bornWitness`,
`satakeAngle = arccos(t/(2√q))`) never falls below `2 ĝ(0)²` (`bornWitness_photon_floor`), and the thesis's own runs put
that floor 10²–10⁶ times above the Weil form. Read as "the Brandt/Born route cannot converge", that was a mistake: the
floor is the photon placed at the wrong angle. Its parameter is `(q + 1)/(2√q) = cosh(½ log q) > 1`, outside the range of
`arccos`, which Mathlib clamps to `0`; so the photon is counted at frequency `0`. The thesis's witness also feeds the
angle itself to `ĝ`, without the `1/log q` its own runs 376, 377 use.

## What this file proves

`BornPhoton.lean` (`test.sh`; `BornPhoton.out`: 9 axiom lines, `[propext, Classical.choice, Quot.sound]`), against the
intake module `BornFloor`; namespace `RH.BornPhoton`.

| statement | what it says |
|---|---|
| `satakeU_photon` | the photon's Satake parameter is `(q + 1)/(2√q) = cosh(½ log q)` |
| `imFreq_photon` | its exact (imaginary) angle in units of `log q` is `1/2` |
| `termExact_photon` | its term at that angle is `(∫ g(w) cosh(w/2) dw)²` |
| `integral_cosh_eq_poleMoment` | for an even `g`, `∫ g(w) cosh(w/2) dw = M₀(g)`, the pole moment |
| `weilForm_pole_split` | `weilForm x g = 2 M₀(g)² + (the archimedean and prime terms)` |
| **`bornWitnessExact_photon`** | in the fixed witness `bornWitnessExact` (every eigenvalue at its exact angle, frequencies in units of `log q`), the photon's term is `2 M₀(g)²`, the Weil form's pole term |
| `bornWitnessExact_photon_poleFree` | on a pole-free window the photon contributes `0`: no floor |
| `old_photon_angle` | where the old floor came from: the thesis's angle of the photon is `arccos(cosh(½ log q)) = 0` |

This is the sealed photon identity of the DAG applied to the Born witness: `RH.CascadeBridge.photon_carries_zeta` (the
photon's eigenvalues `σ₁(n)` carry `ζ(s) ζ(s − 1)`), `RH.Hammer.WeilCohnElkies.photon_reads_pole` (the photon kernel
reads `π M₀²`), `RH.Hammer.WeilCohnElkies.weilForm_eq_kernel_photon`.

## What is left

The photon matches `ζ`'s pole exactly; the open input of the Born–Brandt route is the cusp part: whether
`2 Σ_{cusp} ĝ(θ_f / log q)²` over the Brandt levels converges to the photon-free Weil form (the same convergence as the
Brandt-sites and YM-realisation doors). The thesis's runs measured the old witness, so they say nothing about the fixed
one; a run of `bornWitnessExact` against `weilForm` on pole-free windows has not been done.

Not frozen; filed in `dag/backlog.tsv`.

## Measured (2026-11-12): `compute/receipts/2026-11-12_born_exact` — negative

Registered before the run; every control passes (307b reproduced). The photon term is `≈ 1e−26` on the pole-free windows, so the
floor is gone; but the fixed witness and its periodised form grow in proportion to the Brandt dimension (`B/dim`
level-independent over levels 101 … 3001: Sato–Tate) and pass through the Weil form without converging. Post hoc, no single
normalisation fits all windows (`W/(B_exact/dim)` from about 160 at `x = 2` to 1.1 at `x = 11`). A witness from the Hecke-2
eigenvalues of one prime measures their Sato–Tate average; matching the Weil form needs the eigenvalues at every prime (the
prime comb) and the archimedean term, which this witness does not carry.
