# The ground-state door with a general limit

Tom 2026-11-12: "wire all of them" (item: a ground-state door matching what the data shows).

`GroundStateDoor.lean`, compiled at the pin against the intake modules in `.lake/intake_build/` (`test.sh`; `GroundStateDoor.out`:
no errors, no warnings, every theorem on `[propext, Classical.choice, Quot.sound]`). Namespace `RH.ConnesVSQuad.GroundLimit`.

| statement | what it says |
|---|---|
| `ftOn01_zero_real` | under H2 and H3 at a level `x > 1`, every zero of the ground state's transform `ftOn01 g` is real (Theorem 6.1, `RH.ConnesVSQuad.theorem_6_1_weil`, through `ftOn01_eq_ftl2`) |
| **`riemannHypothesis_of_weil_ground_states_limit`** | H2, H3 at a sequence of levels and `c k s · ĝ_k(σ_k · (−i(s − ½)))` (`c k` differentiable and zero-free on `Re s > ½`) converging locally uniformly on `Re s > ½` to an analytic `L`, `L 2 ≠ 0`, vanishing at every zero of `ζ` there, give Mathlib's RH (the sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit`) |

| `xi_eq_zero_of_zeta`, `xi_two_ne_zero` | `ξ` vanishes at every zero of `ζ` with `Re s > ½` (they lie in the strip); `ξ(2) ≠ 0` |
| **`riemannHypothesis_of_weil_ground_states_envelope`** | the same with the limit `E · ξ`, `E` analytic on `Re s > ½`, `E 2 ≠ 0`: the zero condition becomes automatic |

**A caution on the general door.** Its hypothesis "`L` vanishes at every zero of `ζ` with `Re s > ½`" concerns off-line zeros only;
under RH there are none and it is vacuous, so for a general `L` the door's content lies only in which functions converge (the sealed
Hurwitz door is satisfiable with constant approximants exactly when RH holds). The useful form is the envelope door: the ground states'
transforms converging to `E · ξ` is a statement about these functions that RH alone does not supply, and it is the shape measured
(`ĝ_x ≈ Ξ ×` a smooth positive envelope, `breathing_ladder/NOTES.md`). That convergence is the route's real open input.

Why: `door_ground_states` and `breathing_ladder_2` show the ground states' transforms approach `Ξ` times a smooth envelope, not `Ξ`
itself; the intake door `riemannHypothesis_of_weil_ground_states` asks for `xiLine`. This one asks for any limit carrying `ζ`'s zeros.
Its open inputs: H2 and H3 proved at a sequence of levels (numerically true at every computed level), and the convergence with a
limit that vanishes at every zero of `ζ` on `Re s > ½`, an off-line one included.

Not frozen; filed in `dag/backlog.tsv`.
