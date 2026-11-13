# The ground-state door with a general limit

Tom 2026-11-12: "wire all of them" (item: a ground-state door matching what the data shows).

`GroundStateDoor.lean`, compiled at the pin against the intake modules in `.lake/intake_build/` (`test.sh`; `GroundStateDoor.out`:
no errors, no warnings, both theorems on `[propext, Classical.choice, Quot.sound]`). Namespace `RH.ConnesVSQuad.GroundLimit`.

| statement | what it says |
|---|---|
| `ftOn01_zero_real` | under H2 and H3 at a level `x > 1`, every zero of the ground state's transform `ftOn01 g` is real (Theorem 6.1, `RH.ConnesVSQuad.theorem_6_1_weil`, through `ftOn01_eq_ftl2`) |
| **`riemannHypothesis_of_weil_ground_states_limit`** | H2, H3 at a sequence of levels and `c k · ĝ_k(σ_k · (−i(s − ½)))` converging locally uniformly on `Re s > ½` to an analytic `L`, `L 2 ≠ 0`, vanishing at every zero of `ζ` there, give Mathlib's RH (the sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`) |

Why: `door_ground_states` and `breathing_ladder_2` show the ground states' transforms approach `Ξ` times a smooth envelope, not `Ξ`
itself; the intake door `riemannHypothesis_of_weil_ground_states` asks for `xiLine`. This one asks for any limit carrying `ζ`'s zeros.
Its open inputs: H2 and H3 proved at a sequence of levels (numerically true at every computed level), and the convergence with a
limit that vanishes at every zero of `ζ` on `Re s > ½`, an off-line one included.

Not frozen; filed in `dag/backlog.tsv`.
