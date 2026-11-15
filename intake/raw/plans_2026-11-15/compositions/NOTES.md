# compositions — doors for proved statements that no door applied

Tom 2026-11-15: "did you not look at the intake dag and what is important?", "do we wire it all in and togther",
"Yes, both in order".

Source of the list: `dag/intake_graph.jsonl` and `dag/routes.jsonl` as of 2026-11-15. Doors take 80 named predicates as
hypotheses; 53 intake theorems conclude one of them and are applied by no door. Each was read against the doors that take
its conclusion. `Compositions.lean`: 3 theorems, compiled with `test.sh` (no errors, no warnings), axioms
`[propext, Classical.choice, Quot.sound]` (`Compositions.out`). Intake only, nothing frozen.

## Composed
| Door | What it applies | Open input |
|---|---|---|
| `RH.RungRoute.riemannHypothesis_of_isometry` | sealed `rungMap_of_isometry` at `D = 2`, sealed `riemannHypothesis_of_rungMap_two` | an isometry `W`, `v`, real `c` with `ξ′/ξ(s) = 2⟪v, x⟫ − ⟪v, v⟫ + c·i` whenever `Re s > ½`, `ξ(s) ≠ 0`, `x − cayD(½, s) W x = v` |
| `RH.RungRoute.riemannHypothesis_of_contraction` | sealed `rungMap_of_contraction` at `D = 2`, the same door | the same with a contraction `W` and its defect operator |
| `RH.ConnesVSQuad.Wire.riemannHypothesis_of_density_ground_states` | `specialQ_continuousOn` (`connes_quadratic/Prop41.lean`), `riemannHypothesis_of_specialQ_ground_states` (`wire_connes`) | H1, H2, H3 and `hconv` for the matrices `qDensity (L k) (D k)` of continuous densities |

The two sealed operator theorems were used by no door, sealed or intake. Earlier the same day: `plans_2026-11-15/golden_door/`
(the golden field) and `wilson_cycles/GrassmannLoops.lean` (the level door in loop form).

## Read and not composed, with the reason
- `RH.QiChain.pfLevelK_succ_of_K3`, `pfLevelK_of_gapK` (`ℚ(i)` ladder step from a gap and K3): K3 is measured to hold at
  steps 2–4 and to fail from step 5 (`compute/receipts/2026-11-08_dedekind_transfer`, cited in the theorem's docstring);
  levels 4 and 5 are proved by certificate, so a door on K3 from level 5 would rest on an input measured false.
- `RH.HurwitzWilson.crossing_boltzmann_nnKernel` (the Wilson Boltzmann weight is a nonnegative kernel) with
  `RH.YMPositivity.riemannHypothesis_of_weilKernel_limit`: the Boltzmann weight is `exp` of a real number, positive at
  every pair, while the Weil kernel is bilinear and takes negative values (`h = −g`), so no pull-back of it converges to
  the Weil kernel; the door would be vacuous. `overlap_nnKernel` (`Re Tr(A B†)`) pulled back is a Gram kernel of matrices,
  a case of the Hilbert-space door already in `ym_positivity/WeilKernel.lean` (`gram_nnKernel`).
- `RH.FoldStepChase.foldStepAt_four_of_sevenEighths`, `rungs_definite_of_sevenEighths` (zero-free right of `7/8` gives
  the rungs `7/2 < D ≤ 4`): a rung `D` is "no zero on the line `Re = D/4`", so with the sealed `rh_of_rungDefinite` the
  composition is valid (zero-free right of `7/8` and the rungs `2 < D ≤ 7/2` give RH) but only splits the strip at `7/8`;
  the fold door `riemannHypothesis_of_quasiRH_and_foldStepAt` already takes a zero-free half-plane as its input. Not
  written. (An earlier version of this line said the rungs are nested; they are not.)
- `RH.ConnesVSQuad.lamStar_two_lt`, `lamStar_le_rayleigh`, `lamStar_eq_lamStarOf`: bounds at one level; the ground-state
  doors ask for H2 and H3 along a sequence of levels with convergence, which these do not supply.
- `RH.EisensteinPoint.ladder_rungDefinite_iff`, `RH.KerrComplexTime.lattice_rungs`: rungs on the ladder `4cos²(π/n)` and
  at `8k`, `8n + 12`, not the rungs `2 < D ≤ 4` near `2` that the sealed `rh_of_rungDefinite` needs.
- `RH.NaturalHodgeWiring.riemannHypothesis_of_windowRealisation_tower`: its hypothesis is refuted
  (`RH.RealisationNoGo.windowRealisation_tower_false`), so nothing can be composed into it.
- Already covered by a door of the same folder (the unused theorem is a variant): `xiIsLeeYangLimit_of_vitali`
  (`vitali_leeyang` has ten doors on `hbd`, `hseg`), `pfMat_of_energy_dilation` and the other `OneWindow.pfMat_*`
  (`rh_iff_energy`), `statPos_iff_cross` (`riemannHypothesis_of_cross`), `nonempty_hodgeRealisation_of_limitWindowRealisation`
  (the tower-limit door), `weilCriterionK_iff`, `pfLevel_of_grass_completion`, the `null_window` statements (sealed doors).
- The one-sided results of `one_sided_riesz/OneSidedWire.lean` (`zeroFreeAbove_of_oneSided`, `rungs_definite_of_oneSided`,
  `foldStepAt_four_of_oneSided`, `realRooted_of_oneSided`): another session's work in progress, left to it.
