# Blind read-back — `replan/walk-angle`, 6 statements (2026-10-29)

Auditor: a fresh Claude Opus agent that saw only the six stubs (read with `git show replan/walk-angle:<path>` @ 27ec59e) and Mathlib through lean-lsp; it proved all six in scratch and checked them numerically. No plan, registry, receipts, notes or commit messages. Nothing written in the repository. Report verbatim in §1; comparison in §2.

## 1. The auditor's report, verbatim

# Gate A blind read-back: replan/walk-angle @ 27ec59e

Read only the six `Theorems/Thm_RH_WalkAngle_*.lean` files (via `git show`). Each statement was elaborated and
**proved in scratch** with `lean_run_code` (same four Mathlib imports, `Architect`/`@[blueprint]` dropped), with
no `sorry`. A Python numerical check was also run. Nothing was written to the repository.

## Statements

1. **two_sqrt_le_tree** — for real `q > 0` and any real `σ`, `2√q ≤ q^σ + q^(1−σ)` (Real.rpow with a positive base).
   This is AM–GM, since `q^σ · q^(1−σ) = q`. True. It is not vacuous, and it is easy. The docstring says "never below
   2√q (AM–GM)", which matches. The (q+1)-regular-tree framing is interpretation only. **OK**
2. **tree_eq_two_sqrt_iff** — for `q > 1`, `q^σ + q^(1−σ) = 2√q ↔ σ = 1/2`. True. Equality in AM–GM forces
   `q^σ = q^(1−σ)`, and `log q > 0` then gives `σ = 1/2`. The hypothesis `q > 1` is needed (at `q = 1` every σ gives
   equality), though `q ≠ 1` would also suffice. The docstring matches. **OK**
3. **tree_on_line** — for `q > 0` and `t : ℝ`, `(q:ℂ)^(1/2 + t i) + (q:ℂ)^(1 − (1/2 + t i)) = ↑(2√q cos(t log q))`.
   The coercions are correct: `t` is cast ℝ→ℂ inside `t * I`, and the right-hand side is a real cast to ℂ. With
   `q > 0` the complex power is `exp(log q · s)` with `log q` real, so the identity holds. True. The docstring says
   "real and inside the bound". The Lean states the equality only. "Real" holds by the cast, but "inside the bound"
   (`|·| ≤ 2√q`) is not stated; it follows at once from `|cos| ≤ 1`. **OK** (minor wording)
4. **gap_eq_angle** — for `q > 0`, `θ ∈ [0, π/2]` and `cos²θ = 1/(q+1)`, `(√q − 1)² = 2(q+1)·sin²(θ − π/4)`. True.
   On that range, `sin θ = √q·cos θ` (so `tan θ = √q`), and both sides equal `q + 1 − 2√q`. The range hypothesis is
   essential. Without it, `sin θ = −√q cos θ` is possible and the right side becomes `(√q + 1)²`; the numerical check
   at θ = −0.3 confirms the statement then fails. The hypotheses are satisfiable for every `q > 0`
   (`θ = arccos(1/√(q+1))`), so it is not vacuous. The docstring matches. **OK**
5. **gap_three** — `(√3 − 1)² = 2·tan(π/3 − π/4)`, that is, `4 − 2√3 = 2(2 − √3)`. True; it is a closed numeric
   identity. The docstring's "the walk angle is π/3" is not in the Lean, where π/3 is simply written in; it is
   correct, since `cos²(π/3) = 1/4 = 1/(3+1)`. Note the general identity is `tan(θ − π/4) = (√q − 1)/(√q + 1)`,
   which gives "gap = 2 tan(θ − π/4)" only when `q − 1 = 2`. So this is a q = 3 coincidence, not an instance of
   statement 4; the docstring does not claim otherwise. **OK**
6. **magic_angle** — `tan(arccos(1/√3) − π/4) = (√2 − 1)²`. True: `cos θ = 1/√3` and `sin θ = √2/√3`, so
   `tan θ = √2` and the left side is `(√2 − 1)/(√2 + 1) = (√2 − 1)²`. The angle is far from where cos vanishes, so the
   tan convention there plays no part. `arccos(1/√3) ≈ 54.74°` is indeed the "magic angle", and it is the q = 2 walk
   angle (`cos² = 1/3`). The docstring matches. **OK**

## Flags

None blocking.
- (note, 3) The docstring says "inside the bound", but only the cosine formula is stated. The bound is an immediate
  corollary and is not part of the Lean.
- (note, 5/6) These are closed real-number identities with no hypotheses, so they are trivial in content. The
  "gap = 2 tan(θ − π/4)" (q = 3) and "gap = tan(θ − π/4)" (q = 2) forms are special-case coincidences, not
  corollaries of a general law. That is fine as stated, but a downstream reader should not generalise them.
- (note, 1) `hq : 0 < q` allows `q < 1`, where the statement is still true. This is harmless.

## Summary

6/6 statements are true as stated and were proved in scratch against Mathlib 0df444a with no sorry. None is vacuous.
The hypotheses are correctly placed: `q > 1` where injectivity needs it, `θ ∈ [0, π/2]` where the sign of
`sin θ cos θ` needs it. The coercions in tree_on_line are correct. The docstrings match the Lean, apart from one
loose phrase ("inside the bound") in tree_on_line. All six tagged OK.


## 2. Comparison with the intent (orchestrator, 2026-10-29)

The intent (plan `dag/plans/2026-10-29_walk_angle.md` §1) is the six identities as listed; the auditor reads all six as exactly that, true, non-vacuous, every hypothesis needed (q > 1 in `tree_eq_two_sqrt_iff`, θ ∈ [0, π/2] in `gap_eq_angle`). Its notes are right: the `tree_on_line` docstring says "inside the bound" where the Lean states the cosine formula (the bound follows since |cos| ≤ 1); `gap_three` and `magic_angle` are the q = 3 and q = 2 instances, numerical, with `gap_eq_angle` as the general law. Docstrings are frozen as written. No statement changed after the read-back.
