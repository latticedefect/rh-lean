# door_repairs — two doors whose statements could not be used, repaired (2026-11-17)

Tom: "can you take a look at the rh lean proof and look for unwired insights and connections and proof pathways that may
seem to be have forgotten", "anything we tried that was wronge but now we know there was a mistake and could be fixed like
it should work", "or an assumption changed", then "Yes, file them".

Two files, each `lake env lean` exit 0, every theorem's axioms printed (`*.out`), within `[propext, Classical.choice,
Quot.sound]`. Intake, not sealed. Existing namespaces, so no new area in `scripts/viewer.py`.

* `GalerkinRepair.lean` — namespace `RH.Flips`, 3 theorems, one door. Imports the sealed `Vendor.Nov01.Flips` and the
  frozen `Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core`.
* `GroundStateRepair.lean` — namespace `RH.ConnesVSQuad.GroundLimit`, 2 theorems, two doors. Imports the sealed
  `Vendor.Whole.Nov12.GroundStateDoor`.

## 1. The Galerkin door of the widening step

**What was wrong.** The frozen `RH.Flips.widenCore_of_dilation_galerkin` (`dag/STATE.md` §6: "vacuous as frozen") asks
`hnd : ∀ N, NondegAlong (fun i : Fin N => ψ i) (n + 1)`. At `N = 0` the pole vector is the only vector of `Fin 0 → ℝ`,
which is zero, and `NondegAlong` asks it to be nonzero: `not_nondegAlong_zero` proves no family meets it. The proof
(`Vendor/Nov01/Flips.lean`, `widenCore_of_dilation_galerkin_vendored`) uses `hnd N` only to get `PFMat` of the `N`-th
truncation for `widenCore_of_galerkin_all`, and the empty truncation has `PFMat` with nothing to prove. So the slip is in
the statement, not in the argument.

**The repair.** `widenCore_of_dilation_galerkin_pos`: the same statement with `hcont` and `hnd` asked only for `0 < N`,
proved by the vendored proof with the case `N = 0` closed by `simp`.

**The door.** `riemannHypothesis_of_dilation_galerkin`: at every `n ≥ 2`, level-2 windows `ψ n k` whose nonempty
truncations have continuous, nondegenerate dilation paths to level `n + 1`, with the dilates dense (the Galerkin
closure), give Mathlib's `RiemannHypothesis` through the sealed widening-step door `RH.Stitch.riemannHypothesis_of_widen_core`
(the door's `PFLevel n` argument is not used).

**What it still needs.** `hnd` at every level: no truncation's Gram form on the pole-free vectors degenerates anywhere on
the dilation path `t ∈ [2, n + 1]`, plus `hcont` and `hdense`. RH-strength (it gives `WidenCore n` at every `n`, which is
the live path's open statement `widen_core_ge_three` and more); a coordinate of kind 1, positivity carried continuously
from level 2 instead of level by level. The sealed `paths/FirstFailure` matrix form (`Vendor/Nov01/Flips.lean`, the
theorem after the door: a first failure along the path is a degeneracy) is the converse picture. No computation of the
path's determinants is in the record.

## 2. The ground-state doors of the Connes–van Suijlekom route

**What was wrong.** The sealed doors put a constant `c k : ℂ` in front of the transform of the ground state on `[0, 1]`,
`ftOn01 g z = ∫₀¹ g(t) e^(−izt) dt`. A ground state with even coefficients is symmetric about `t = ½`, so
`ftOn01 g (w) = e^(−iw/2) · C(w)`, `C` the transform centred at `½` (`plans_2026-11-16/thesis_holonomy/NOTES.md`, "Second
look"). At `w = σ · (−i(s − ½))` the factor is `e^(−σ(s−½)/2)`: a phase on the critical line, not a constant off it.

* **[by hand, thesis_holonomy]** Half plane (`riemannHypothesis_of_weil_ground_states_limit`, `_envelope`,
  `Vendor/Whole/Nov12/GroundStateDoor.lean`; the same shape in `Vendor/Whole/Nov12/QiGroundStateDoor.lean` for `ℚ(i)`): if
  the centred transforms converge to a limit nonzero at two points of different real part, a constant `c k` makes
  `e^(−σ_k Re(s₁ − s₂)/2)` converge to a nonzero number, so `σ_k` stays bounded. The hypothesis is not contradictory by
  itself (the uncentred product is bounded by `‖g‖₁`), but it cannot hold together with centred convergence at a growing
  scale, which is what the ground states were measured to do.
* **[by hand, 2026-11-17]** Whole plane (`riemannHypothesis_of_specialQ_ground_states`, `riemannHypothesis_of_weil_ground_states`,
  `riemannHypothesis_of_weil_pairing_ground_states`, `Vendor/Whole/Nov10/WireConnes.lean`: `c k · ftOn01 (g k) (σ_k z) →
  xiLine` locally uniformly on `ℂ`). Even coefficients (`hev`) give `g(1 − t) = g(t)` almost everywhere (same Fourier
  coefficients), hence `ftOn01 g (w) = e^(−iw) · ftOn01 g (−w)` and `F_k(z) = e^(−iσ_k z) · F_k(−z)` for the door's
  `F_k`. `xiLine` is even and nonzero at `z = i r` for small real `r ≠ 0` (`ξ` has no real zero in `(0, 1)`), so
  `e^(σ_k r) = F_k(ir)/F_k(−ir) → 1` and `σ_k → 0`. The scale cannot grow with the level; these doors can be entered
  only with `σ_k → 0`. Not in Lean.
* `rh_of_toeplitz_ground_states` (same module) has a constant `c k` in front of `Σ_{j ≤ n_k} ξ_j e^(iσ_k t j)`, uncentred
  by `n_k/2` in the same way; not checked.
* The envelope measured in `compute/receipts/2026-11-12_door_ground_states` ("`Ξ` times an envelope") was taken on the
  line, where the factor is a phase; off the line the centred transform was not measured.

**The repair.** `riemannHypothesis_of_weil_ground_states_limit_cfun`, `_envelope_cfun`: the sealed `_limit` and `_envelope`
with `c : ℕ → ℂ → ℂ`, each `c k` differentiable and zero-free on `Re s > ½`; the proof is the sealed one (the product's
zeros are those of `ftOn01`, Theorem 6.1 makes them real, the sealed Hurwitz door closes). **[by hand]** The choice
`c k s = c_k · e^(σ_k(s − ½)/2)` makes `hconv` the convergence of `c_k · C_k(σ_k · (−i(s − ½)))`, the centred transform.

**What they still need.** H2 and H3 at every level of the sequence, and `hconv`; unchanged otherwise (`dag/STATE.md` §4,
Connes–van Suijlekom row). The three whole-plane doors and the two `ℚ(i)` doors are not repaired here.

## 3. The window tower

`RH.NaturalHodgeWiring.windowRealisation_tower` (frozen, open) is refuted in the sealed DAG:
`RH.RealisationNoGo.windowRealisation_tower_false`, `RH.RealisationNoGo.not_windowRealisation_tower`
(`Vendor/Whole/Nov07/RealisationNoGo.lean`) and `RH.Connections.WindowTower.not_windowRealisation_tower`
(`Vendor/Whole/Nov08/WindowTowerRefuted.lean`), each `¬ windowRealisation_tower_statement`; the intake copy recompiled
2026-11-17 on standard axioms (`lean_verify`). `dag/STATE.md` §6 said "not filed"; corrected. Nothing is in
`Refutations/`.

## 4. Not done

The whole-plane no-go of §2 in Lean; repairs of the three `WireConnes` doors and the two `ℚ(i)` doors; the Toeplitz door;
the rerun of `door_ground_states` with the centred transform off the line.
