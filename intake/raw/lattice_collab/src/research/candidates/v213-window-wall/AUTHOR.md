# V213 polylog-window equivalence WALL (author record)

Evidence level: `lean_candidate`. Independent nonauthor review is pending; this
author record is not acceptance. This is a scoped WALL lemma, not progress on
the signed bound: it proves no parent obligation
(`actual_mixedGate_independent_polylog_lower_bound`) and no RH statement.

The author build `.build/v213-author-01/BUILD_RESULT.json` passes all 37 fresh
targets (26 V177-V199 closure modules, 9 V201 baseline-orientation modules,
WindowWall, Audit) against the 251 hash-verified baseline modules of
`.build/source-rebuild-final-2026-10-31`, in the offline pinned image
`sha256:615d1fbc...` with network none and default proof limits. All 49
immutable INPUTS.json pins match (NEXT_TASK.md is navigation only). Every
non-Audit compiler log is empty. The defining-module audit covers all 5
constants of module WindowWall: 5 literal public declarations, 0 private and
0 generated constants. Each depends only on propext, Classical.choice and
Quot.sound. Audit.log also records the exact elaborated statements (`#check`)
of both endpoints and of the three suppliers used.

## Endpoints (namespace DesertOctavian.V213)

`actual_mixedGate_window_equivalence : ∃ M : ℝ, 0 ≤ M ∧ ∀ a : ℝ, 0 < a →
∀ η : ℝ, 0 < η → ∃ T : ℝ, 1 < T ∧ ∀ t : ℝ, T ≤ t → ∀ X : ℝ, 2 ≤ X →
X ≤ (Real.log t)^a → |V176.mixedGate X t - V159.c_id * originalMangoldtGate X t| ≤ M + η`.

`actual_mixedGate_window_two_way`: the same `∃ M, 0 ≤ M ∧ ∀ a > 0, ∀ η > 0,
∃ T, 1 < T ∧` followed by the conjunction of (1) the window bound above,
(a) `∀ L : ℝ → ℝ, (∀ t ≥ T, ∀ X window, -L t ≤ V176.mixedGate X t) →
∀ t ≥ T, ∀ X window, originalMangoldtGate X t ≤ (L t + M + η) / (-V159.c_id)`,
and (b) `∀ U : ℝ → ℝ, (∀ t ≥ T, ∀ X window, originalMangoldtGate X t ≤ U t) →
∀ t ≥ T, ∀ X window, V159.c_id * U t - (M + η) ≤ V176.mixedGate X t`, where
"X window" is `2 ≤ X → X ≤ (Real.log t)^a`. M and T are shared by all three
clauses. `(Real.log t)^a` is the real power with real exponent a, as in V199.

Helpers over arbitrary reals: `abs_sub_le_of_split` (triangle inequality),
`upper_of_lower` and `lower_of_upper` (pointwise transfers for c < 0).

## Proof route

M is the constant of `V176.mixedGate_arithmetic_remainder_bound` (the V175
residual bound; independent of a, η, X, t). For given a, η, T is the one given by
`V199.actual_offProfileGate_uniform_polylog_decay a η`, so
`|V176.offProfileGate X t| ≤ η` on the window. The triangle inequality gives (1).
(a) and (b) apply (1) pointwise with `V201.actual_c_id_neg : V159.c_id < 0`:
dividing by `-c_id > 0` (`le_div_iff₀`) and multiplying an upper bound by
`c_id ≤ 0` (`mul_le_mul_of_nonpos_left`), keeping the inequality directions.

## Scope limits

The objects are unchanged: V176.mixedGate and offProfileGate with
DesertTransfer.gateWeight, the exact floor cutoff Finset.Icc 2 ⌊X⌋₊, every
integer n (all prime powers), the literal carrier, the original Mangoldt/taper
gate DesertOctavian.originalMangoldtGate, and V159.c_id with no imposed value.
Heights are positive, t ≥ T > 1 (one-sided). No all-real |t| endpoint is claimed.
On these windows the mixed reader carries no information beyond c_id times the
original gate up to M + η, so a mixedGate lower bound and a signed upper bound
on originalMangoldtGate are interchangeable. Neither bound is supplied here.
The signed G/H bound (equivalently a window mixedGate lower bound), the
growing-height statement and the exact RH implication remain open. Actual height
and V176-V212 keep their proved scopes.
