# V203 author handoff: uncarried signed-shell ratio corollaries

2026-11-01. Author `/root/v203_formalizer`. **Lean candidate; author iteration passes. Fresh combined validation, transitive axiom inspection and independent review remain root-owned release gates.** No mathematical premise is missing from the stated corollaries. Both source files are frozen for review; no further author edits are planned.

The definition is literal:

    uncarriedShell n hn t = (V176.carrier n t)⁻¹ * V176.mixedShell n hn t.

It removes only the existing unit carrier from the original full signed source. V176.mixedShell retains every JointHistory and ordered return pair, physical k/12, original total logarithms including zeros, and its original normalization. The definition is not made from the target asymptotic formula. `uncarriedShell_eq` derives the accepted exact coefficient-plus-offProfile decomposition from `V176.mixedShell_eq` and the unit carrier norm.

The public endpoints, all in `DesertOctavian.V203`, are:

* `actual_uncarriedShell_relative_bound`: there exist C≥0 and K>0 before every integer n≥2 and every real |t|≥1, with

      ‖uncarriedShell n hn t / (V159.c_id : ℂ) - 1‖
        ≤ (168/5) * (C/n + K*n^4*(n^16/|t|)^(1/7681)).

* `actual_uncarriedShell_uniform_relative_polylog`: for every a>0 and η>0, there exist one N:ℕ with N≥2 and one T>1, before every n≥N and every real |t|≥T satisfying n≤(log|t|)^a, with relative error≤η. The dependent witness `∃ (N : ℕ) (_hN : 2 ≤ N), ...` permits the positive-shell proof argument in the unchanged source definition; it does not weaken the quantifiers. N is chosen from C and η, independently of height. T uses the accepted V199 uniform helper. The proof bounds n^4 by n^5 only for the window corollary; the quantitative endpoint keeps n^4 exactly.

* `uncarriedShell_gap_of_half_relative`: relative error≤1/2 implies Re(uncarriedShell)≤−5/336 and norm≥5/336 for that original positive shell and real height.

* `actual_uncarriedShell_uniform_polylog_gap`: the same joint N/T window has those real-part and norm bounds, obtained by setting η=1/2.

The other public declarations are `uncarriedShell`, `uncarriedShell_eq`, `baseline_abs_lower` and `relative_error_norm`. There are eight public declarations across the two owned modules. No native shortcuts, admissions, custom axioms or raised limits are used.

These are explicitly labeled corollaries of accepted estimates. They provide no independent signed source/height cancellation, no bound on the original carrier-weighted mixed gate and no RH implication. The separate carrier, signed-height and growing-height RH obligations remain unchanged. No reciprocal-sector exclusion or paper phase-atom claim is formalized here.

## Accepted suppliers and source hashes

| Source | Exact supplier | SHA256 |
| --- | --- | --- |
| formal/modern/ResidualDecay.lean | V174.abs_signedHistoryCoefficient_sub_baseline_le_inv | `2d070bd9697266afab6558b2b4571887a5f80c4dd0220e83cc8cab267a14b750` |
| formal/modern/MixedShell.lean | V176.mixedShell, V176.carrier, V176.mixedShell_eq | `edf8fd1f9fc17559dd83e14364e01eeea2e3d709148ac26bab3b5c1825a2afdc` |
| research/candidates/v199-off-profile-gate/GateBounds.lean | V199.actual_offProfile_cutoff_bound, V199.carrier_norm | `632dfd1d33ab460b2594867c4302f0cf39d4b1ba07bbe59233b03ed8c4cd95d1` |
| research/candidates/v199-off-profile-gate/PolylogWindow.lean | V199.polylog_window_small_of_bound | `41c6ce836a7160d3bf1008ee56c4dbbcf6da458074eb5975f22e4f1cc59a9b2d` |
| research/candidates/v201-baseline-orientation/OriginalBaseline.lean | V201.actual_c_id_le_neg_five_div_168, V201.actual_c_id_neg | `2c5971d029a81723557c35d6b7146a1e98ccc8fbc193bc8b9e9a635062615640` |

## Source freeze and iteration evidence

| Owned module | SHA256 |
| --- | --- |
| ShellRatio.lean | `3d9dda536cb2ecea32ac0515a60a2133fd88f605c243dcf62342a0e82dc8b780` |
| PhaseLock.lean | `b109138564af18d075aeadc648408826de4f30facba19e35f666eb4aaf4f0306` |

`.build/v203-formalizer/iter03/BUILD_RESULT.json` records PASS for both freshly compiled modules, exit0, empty logs and matching source/object/log hashes. Result SHA256: `471943869c807fc107753d32e57bf24323c0dc3b4a963ef50f4207d7f6f6b110`. Iteration harness `.build/v203-formalizer/iterate.py` SHA256: `32b700ced06d3d23a53b26405aff3bc84e23971c37d1d9e6a377460540f249b3`.

Before each iteration the harness checked every source/object/log triple in the accepted V199 author build (27 targets), accepted V201 author build (10 targets), and all 251 unchanged modern baseline modules; it also checked every supplier build input pin, upstream manifest identity, available object inventory, Lean executable hash and pinned dependency HEADs/clean tracked trees. Cached author result identities are `8cd66022828da76487bdb22bd2043eb889af2e0468e5e15e52d44c1e4cb2d713` (V199) and `7250cf96eb292495fa61da62113a188929272648f0303d658cb806b372b3c3c0` (V201). Reuse is iteration-only, not the fresh combined release check.

The pinned offline image is `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`, using Lean4.28.0. Repository mount is read-only; only the owned iteration directory is writable. The exact host invocation, from `/Volumes/data/Projects/motu`, is:

```sh
docker run --rm --pull never --network none --platform linux/arm64 -v /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab:/repo:ro -v /Volumes/data/Projects/motu/.rh-worktrees/lattice-collab/.build/v203-formalizer:/repo/.build/v203-formalizer --entrypoint python3 sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea /repo/.build/v203-formalizer/iterate.py iter03 ShellRatio PhaseLock
```

The exact driver check ran before every write/build. Initial Docker socket denial is preserved in `.build/v203-formalizer/docker-socket-diagnostic.log` and was resolved through approved socket access. `iter01` preserves a real-cast norm elaboration failure; `iter02` preserves a nested absolute-value syntax failure. Neither changed the statement or proof limits. The final proof sources compile without warnings. All author jobs are complete.

Next action: root runs the prepared fresh combined dependency build and complete defining-module axiom/type/definition audit, freezes its evidence, and dispatches a fresh independent reviewer. Accepted claim171 and current_runV202 remain unchanged until those gates pass.
