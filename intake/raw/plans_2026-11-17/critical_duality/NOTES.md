# critical_duality — duality at the critical level (2026-11-17)

Question (Tom, via the lead session): at a critical level `y*` of `W_n` we have `PosAt n y*`; how much of
`ApproxFar y*` (`Vendor/Whole/Nov16/Bootstrap.lean`, `RH.Bootstrap.NullWire`) follows from it, and what does not.

`CriticalDuality.lean`, namespace `RH.Bootstrap.CriticalDuality`, on the sealed `Vendor.Whole.Nov16.Bootstrap`:
one definition, 11 theorems. `lake env lean` exit 0, no warnings; every `#print axioms` line is
`[propext, Classical.choice, Quot.sound]`. No `sorry`, no stub. No door is sealed; nothing committed.

## What each statement says

* `TailDom n y` (def): there are `T ≥ 0` and `C` with `∫_{τ > T} ĝ² ≤ C · W_n(g)` for every level-`y` window `g` of zero
  pole moment.
* `tailDom_of_approxLift`: an `ApproxLift n y` gives `TailDom n y` (`T = max T_S 0`, `C = π/m`; let `ε → 0` in the margin
  estimate of `no_null_of_approxLift`).
* `tailDom_of_approxFar`: `1 < y`, an `ApproxFar y` and `W_n = W_y` on level-`y` windows give `TailDom n y`.
* `no_null_of_tailDom`: `TailDom n y` excludes the null vector (no `g*`, `∫ g*² = 1`, in the level-`y` window, that is an
  `L²` limit of pole-free level-`y` windows with `W_n → 0`). Fatou beyond `T`, then the sealed entire-transform argument
  `cosTransform_eq_zero_of_ae_ray`, then dominated convergence on `(0, T]`. No far part, no duality.
* `pfLevel_succ_of_critical_tailDom`: `n ≥ 2`, `PFLevel n`, `TailDom n y*` at every critical `y* ∈ [n, n+1]` give
  `PFLevel (n+1)`.
* `riemannHypothesis_of_steps_or_tail`: the door `riemannHypothesis_of_steps_or_critical` with `TailDom n y*` in place of
  `Nonempty (ApproxFar y*)`. By `tailDom_of_approxFar` it is the more general door.
* `critical_obstruction`: `n ≥ 2`, `PFLevel n` and a level-`(n+1)` pole-free window with `W_n < 0` give a `y*` with
  `n ≤ y* < n + 1`, `PosAt n y*`, `¬ PosAt n y` for all `y > y*`, and `¬ TailDom n y*`, `IsEmpty (ApproxLift n y*)`,
  `IsEmpty (ApproxFar y*)`.
* `step_iff_no_critical_below`: for `n ≥ 2` with `PFLevel n`, `PFLevel (n+1)` iff no `y* ∈ [n, n+1)` is critical.
* `step_iff_critical_approxFar`, `step_iff_critical_tailDom`: for `n ≥ 2` with `PFLevel n`, `PFLevel (n+1)` iff every
  critical `y* ∈ [n, n+1)` carries an `ApproxFar y*` (resp. `TailDom n y*`).
* `farkas_of_approxLift`, `farkas_of_approxFar`: approximate lifts / far completions give `Σ c_i W(g_i) ≥ 0` whenever
  `Σ c_i ĝ_i² ≥ 0` on `τ > 0`, with the `c_i` of either sign (positivity on the nonnegative part of the span of the `ĝ²`,
  not only on its cone). No margin is used.

## Reading (not Lean)

* `ApproxFar` splits into two necessary conditions: the B-free one (`farkas_*`: odd-pair positivity, the dual of the
  Hahn–Banach separation of `Ex` from `annihilator + nonnegatives`) and the margin one (`tailDom_*`), which comes only
  from the uniform bound `F_ε ≥ −B` (through `exists_margin`). The door needs only the margin one.
* `PosAt n y*` gives neither. The margin condition at a critical level `y* < n+1` is refuted outright whenever that level
  exists (`critical_obstruction`): a positive representing measure at criticality must vanish where `ĝ*² > 0`, so it is
  carried by the real zeros of the entire `ĝ*`, and no function with a uniform margin represents the form. Duality there
  can at best hold in measure form or without `B`; that is not in Lean here.
* So `PosAt ∧ X → ApproxFar` at critical levels holds only for `X` that implies the step (`step_iff_critical_approxFar`).

## Read, skimmed, not checked

Read end to end: `Vendor/Whole/Nov16/Bootstrap.lean`; `intake/raw/plans_2026-11-16/modular_bootstrap/FarDual.lean`;
`NOTES.md` §4i there; `Definitions/Def_RH_Thesis_WeilForm.lean`, `Def_RH_Thesis_Transfer.lean`;
`Theorems/Thm_RH_Stitch_TransferStep_widen_core_ge_three.lean`; `docs/SESSION_NOTES.md`.
Statements only: `null_vector_of_failure_vendored`, `widen_core_of_no_null_vector_vendored`,
`null_vector_euler_lagrange_vendored`, `fatou_real`, `tendsto_cosTransform_of_l2`, `integrableOn_sq`,
`integral_sq_spectral` (`Vendor/Nov08/NullWindow.lean`); `IsNullVector`, `PosAt`
(`Definitions/Def_RH_Connections_NullWindow.lean`); `widen_core_iff`.
`dag/STATE.md`: rows "Level certificates (ζ)" and "Null window (route 1)" only. Searched (names) `Theorems/`, `Vendor/`,
`Definitions/`, `intake/` and `dag/STATE.md`, `dag/INVENTORY.md`, `LIVE_PROOF.md` for tail domination / coercive /
Farkas: no statement of this form; the Lax–Milgram and Galerkin "coercive" files are a different statement.
Not read: `RH.LevinsonStep` and the odd-sector files; `compute/` receipts; `intake/raw/plans_2026-11-17/widen_core_attempt/`
(another agent's folder, by instruction).
