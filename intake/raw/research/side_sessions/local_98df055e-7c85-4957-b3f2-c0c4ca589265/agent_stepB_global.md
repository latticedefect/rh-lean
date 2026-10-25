# Step B: the global Euler correction and the free-row lines (agent_stepB_global, 2026-10-24)

## Result (Lean trace, `wiring_report.sh` re-run ~02:10)
`DescentBMotive.beta_le_descB`: **9 sorry leaves (was 15)**; axioms `propext, sorryAx, Classical.choice, Quot.sound`.
- Gone: `ProbeEuler.unramifiedClosed_open_region_bound_descB`, `ProbeEuler.unramifiedClosed_second_region_bound_descB`
  (the global Euler leaves), and `continuedRowOnLines_x_transport_descB`, `continuedRowOnLines_z_transport_descB`,
  `calibrated_physical_tuple_sum_descB`, `sourceRowTerm_selected_base_descB` (the free-row lines). No new named input on
  this path.
- Left: step B `floor/balanced/high_source_margin_descB`, `source_gram_power_descB`, `noCommonZero_descB`; step A
  `floor/balanced/high_source_margin_descA`, `source_gram_power_descA`.
- Off this path (non-motive copy `zeta_nonzero_descB`, OpenAI's strict-clause contract at θ_B):
  `PrincipalSignalComparison.sourceCorrection_differentiable_descB`, `sourceCorrection_bound_descB` are now the named
  sorries there in place of the Euler leaves. They state OpenAI's strict clause for its own uncontinued
  `sourceCorrection` on `Re s > θ_B`; not expected to hold (OpenAI's product converges absolutely only for
  `Re s > 2/3`). `sourceRowTerm_selected_base_descB` stays in the tree as a sorry with no consumer on the trace.

## Finding (global correction)
At θ_B OpenAI's `globalClosedCorrection η S x w z = ∏'_𝔭 idealClosedCorrection η 𝔭 x w z` does not converge absolutely:
each factor carries `(1 − R)⁻¹`, `R = A Q^{4−6x−6z}` ≈ `Q^{−0.71}`. For `Re x + Re z ≤ 5/6` OpenAI's `tprod` is Lean's
junk value, so no statement about it on the step-B region is the right one. Lean-computed (scratch
`stepB_global/GDirty.lean`): 78 declarations in the closure of OpenAI's `fixed_high_bound` and final theorem carry
`globalClosedCorrection` in their statement; 66 were in the step-B copy, 12 were not (4 definitions —
`globalClosedCorrection`, `continuedSourceMultiplier`, `arithmeticMultiplier`, `residueArithmetic` — and 8 algebraic or
measurability lemmas).

## What was built
* `Bridge/DescentBGlobalCont.lean` (standard axioms):
  `globalClosedCorrection_descB η S x w z := motiveL S η (x + z − 1/6) · resProduct η S x w z`
  (`resProduct = ∏'_{𝔭∉S} residualClosed(N𝔭, A_𝔭, η(𝔭), 1, x, w, z)`).
  - `cont_hasProd`: OpenAI's local factors multiply to it on `Re x ≥ 5/8, Re w ≥ 9/10, Re z ≥ 4/25, Re(x+z) > 5/6`.
    Corollaries: `cont_eq_global`, `cont_eq_global_openai`, `signal_cont_eq` (same signal as OpenAI's `sourceCorrection`).
  - `cont_analytic_x/w/z`.
  - `resProduct_bound`: `‖Res − 1‖ ≤ ½` under the residual tail `∑ 20 N𝔭^{−37/25} ≤ 1/6`.
  - `motiveL_growth`/`motiveL_bound`: `‖motiveL S η s‖ ≤ motiveConst · (1 + |Im s|)^motiveDeg` on `Re s ≥ ½`. From
    `primL_strip_growth`, absolute convergence on `Re ≥ 2`, and `‖excFactor‖ ≤ 2^#`.
  - `cont_norm_le`, `cont_source_bound`, `cont_measurable`.
  - `local_lower`/`local_inverse_le`.
  - `unramifiedClosed_defect_half`: `‖U − 1‖ ≤ ½` for `Q ≥ 480`. This is all the slot chains used of the second-region
    bound.
  - `exists_tail_cutoff`.
* `Bridge/DescentBGlobalContour.lean`: OpenAI's four G-baked definitions and their lemmas with the continued
  correction. The proofs are OpenAI's.
* `scripts/descB_patches.py`:
  - rename G → G_B, plus the 11 dependent names;
  - `CorrectionTail_descB` gains `residual_small`;
  - 38 declarations re-proved. The bounds carry the motive factor: degrees 8→8+n, 5→5+n, 2→2+n, constants
    C→C·motiveConst. The signal comparison takes `‖H s‖ ≤ A(1+|Im s|^J)`. The large-Re identities go through
    `cont_hasProd`.
  - the two Euler leaves are SKIPped.
  - Free-row lines: `eps = 1/25` in place of `1/4`, with `FirstTail (1/4)` → `FirstTail (1/50)` (OpenAI's
    `of_ge_one_fiftieth`; `1 + 1/25 ≤ θ_B + ½`). The selected local factors come from `HalfLinesSelected`
    (`continued_selected_tuple_bound_line`, `continuedCompensatedLocal_bound_line`, `μ = 1/25`). No `_half` object is
    needed: the step-B line `Re x ≥ θ_B` is above OpenAI's `51/100`.

## Gotcha
Importing the motive (`MotiveHecke` → … → `ContractProbe` → OpenAI's final assembly) brings
`HeckeInverseAmplification.PrimeIdeal` into scope. 91 step-B modules open both `HeckeInverseAmplification` and
`ProbePhysical` and write a bare `PrimeIdeal`. OpenAI means `ProbePhysical.PrimeIdeal` there: their trunk import closures
contain `IdealFactorization` and not `InverseAmplificationAggregate`. The config qualifies it.

## Method
New proofs were checked first in a scratch `DescentBGlobalTest.lean` against the built step-B tree with the LSP. That
file has been removed; a copy is in the scratchpad `stepB_global/`. The scratch file was then converted to patches, and a
scratch generator run was diffed against the tree. Each locked build restored the previous tree on failure
(`stepB_global/try_build.sh`).
