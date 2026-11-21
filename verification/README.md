# verification/ — the final rungs of the validation ladder

Both checks are for the day the roots `RH.riemann_hypothesis` and `RH.generalized_riemann_hypothesis` are proved; until then `Solution.lean` builds with `sorryAx` and
these folders are the contract. Scripts and patches are from anthropics/fermats-last-theorem (Apache-2.0,
`LICENSE.flt-tools`), with only the theorem names changed. Linux only (bash, git, python3, GNU coreutils; nanoda also
needs `patch`, `cargo`). Not runnable on this Mac as written.

- `comparator/`: `Challenge.lean` states, with Mathlib only (`sorry` by design), `RiemannHypothesis` and GRH for
  Dirichlet `L`-functions as the alpo.ge tree states it (`GRH_for_comparator`: `L(χ, s) ≠ 0` on `Re s > ½`;
  `GRH_zeros_for_comparator`, `GRH_primitive_zeros_for_comparator`: zeros in `0 < Re s < 1` on the line, all and
  primitive characters), and the deep Riemann hypothesis (`DRH_for_comparator`, Tom 2026-11-21: for every non-principal `χ` and
  real `t`, the partial Euler products `∏_{p ≤ x} (1 − χ(p) p^{−(1/2+it)})⁻¹` converge, to a nonzero limit wherever
  `L(1/2 + it, χ) ≠ 0`; stronger than GRH for those `L(s, χ)` by Conrad 2005), and the deep Riemann hypothesis for `ζ` in the record's form
  (`DRH_zeta_for_comparator`: the pole-corrected partial Euler products converge locally uniformly on `Re s > ½`, the
  hypothesis of the record's `RH.DeepRH.zeta_pole_corrected_door`); `config.json` names all six. The two deep forms have no
  solution side (the tree has no deep-RH root); in the other direction they are doors: intake
  `RH.DRHDoors.riemannHypothesis_of_deepRHZeta` (the `ζ` form gives `RiemannHypothesis`, proved) and
  `everyCharacter_of_deepRH` (both forms give the GRH root's statement, proved, standard axioms: Conrad's step,
  the nonvanishing of `L(s, χ)` right of the line, and a point of the line where `L(½ + it, χ) ≠ 0`); for characters one
  point of the line is enough: `RH.ClockSum.everyCharacter_of_clockSums` asks, per character, one height where the clock sum
  `Σ_p (z_p + z_p²/2)`, `z_p = χ(p) p^{−(½+it)}`, converges, and `clockSum_of_deepRHChar` derives that from the deep form. `Solution.lean` proves `RH_for_comparator` from the root
  `RH.riemann_hypothesis`, `GRH_for_comparator` from the second root `RH.generalized_riemann_hypothesis`, and the two strip
  forms from that one (`GRHStrip.zeros_of_grh`: change of level to the primitive character, nonvanishing Euler and gamma
  factors for `Re s > 0`, the functional equation of the inverse primitive character). `run.sh` fetches leanprover/comparator and lean4export at
  the toolchain's tag, replays the whole proof, Mathlib included, through the Lean kernel, and checks the statement and
  every constant it mentions are identical to the challenge. Verdict: last line of `.verify-work/wrapper/comparator.log`.
- `nanoda/`: an independent kernel in Rust re-checks the exported environment. `patches/` are FLT's four performance
  and instrumentation patches; none touches a typing rule.

Daily, on this machine: `lake build FinalCheck` (axiom check under `#guard_msgs`) and `lean4checker` over our own
modules; those are rungs two and three. These two folders are rung four.
