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


## 3. Second read-back: the three mechanism statements (@ 80edec2), the auditor's report verbatim

A fresh Claude Opus agent that saw only `Thm_RH_WalkAngle_tree_im`, `_tree_real_iff`, `_re_eq_half_of_real_of_lt` and Mathlib; it proved all three in scratch.

# Gate A blind read-back: replan/walk-angle @ 80edec2 (three added statements)

Files read (via `git show`, nothing else): Theorems/Thm_RH_WalkAngle_tree_im.lean,
Theorems/Thm_RH_WalkAngle_tree_real_iff.lean, Theorems/Thm_RH_WalkAngle_re_eq_half_of_real_of_lt.lean.
All three were proved in scratch with `lean_run_code` (Mathlib imports only, no `Architect`, no `@[blueprint]`), no sorry,
about 60 lines in total. Lean meaning: for real `q > 0`, `(q : ℂ) ^ s = exp (Real.log q * s)`, so
`q^s = q^σ (cos(t log q) + i sin(t log q))` with `σ = s.re`, `t = s.im`; `‖·‖` is the complex modulus; `q ^ s.re` is `Real.rpow`.

## Statements

### 1. `RH.WalkAngle.tree_im` — OK
- Math: for `q > 0`, `Im(q^s + q^(1-s)) = (q^σ − q^(1−σ)) · sin(t log q)`. A direct computation, since `q^(1−s)` has angle `−t log q`.
- True as stated: yes, proved in scratch.
- Hypotheses: `q = 1`: both sides are 0. `q ∈ (0,1)`: still true (`log q < 0` changes nothing). `q = 0`: also true by accident
  (`0^s` is 0 or 1, real, and `Real.log 0 = 0`). `q < 0`: fails (e.g. `q = −1, s = 1/2`: the LHS is `Im(2i) = 2`, the RHS is 0), so some
  sign condition is needed. `0 < q` is the natural one. Using `q ≥ 0` would be enough, but there is no reason to weaken it.
- Not vacuous. It is an elementary identity, and as a building block it is meant to be one.
- The docstring matches the Lean exactly.

### 2. `RH.WalkAngle.tree_real_iff` — OK (minor docstring imprecision, see F1)
- Math: for `q > 1`, `q^s + q^(1−s)` is real iff `σ = 1/2` or `sin(t log q) = 0`. This follows from 1 and the injectivity of `σ ↦ q^σ`.
- True as stated: yes, proved in scratch for every `q > 0`.
- Hypotheses: `q ∈ (0,1)` is true (rpow is still injective in the exponent). At `q = 1` both sides are always true (`log 1 = 0`).
  So `1 < q` is stronger than needed and `0 < q` is enough. This is harmless.
- Not vacuous: both directions have content when `q > 1`.
- Docstring: the first sentence matches the Lean. Two problems with the gloss:
  - "the real axis, up to the period `2π i / log q`" is off by a factor of 2. `sin(t log q) = 0` iff `t ∈ (π / log q)ℤ`, which is half of
    the period `2πi/log q`. On the odd lines, λ is real and negative.
  - "A self-adjoint operator has real eigenvalues, so its spectral parameters lie on the line or on the real axis" is motivation.
    The Lean says nothing about operators. It only says when one complex number is real.

### 3. `RH.WalkAngle.re_eq_half_of_real_of_lt` — FLAG (docstring overreach, F2; the statement itself is fine)
- Math: for `q > 1`, if `λ = q^s + q^(1−s)` is real and `|λ| < 2√q`, then `σ = 1/2`. The proof uses 2. If `sin(t log q) = 0`, then
  `λ = ±(q^σ + q^(1−σ))`, so `|λ| = q^σ + q^(1−σ) ≥ 2√(q^σ q^(1−σ)) = 2√q` by AM–GM, which contradicts `hlt`.
- True as stated: yes, proved in scratch.
- Hypotheses:
  - `q = 1`: `λ = 2` and `2 < 2` is false, so the statement is vacuously true there.
  - `q ∈ (0,1)`: true (same AM–GM argument).
  - `1 < q` could be `0 < q`.
  - The strict `<` is stronger than needed. Off the line AM–GM is strict (`|λ| > 2√q`), so the closed band
    `‖λ‖ ≤ 2√q` also works for every `q > 0, q ≠ 1`. This was proved in scratch.
  - With `≤`, `q = 1` is a genuine counterexample: `‖2‖ ≤ 2` holds for every `s`. So `q ≠ 1` would then be needed.
  - Both hypotheses `hreal` and `hlt` are needed. Dropping `hreal` fails for complex λ off the line with a small modulus. Dropping `hlt`
    fails for `s = 0`, where `λ = 1 + q` is real.
- Not vacuous: on the line, `λ = 2√q cos(t log q)`, which is real with `|λ| < 2√q` whenever `sin(t log q) ≠ 0`. The content is elementary:
  trigonometry plus AM–GM about a single complex number.
- Docstring:
  - "Off the line a real eigenvalue has `|λ| ≥ 2√q`" is correct, and in fact the inequality is strict.
  - "(an eigenvalue of a self-adjoint operator)" and "Self-adjoint plus no Siegel-type zero gives the line" overreach. See F2.

## Flags

- **F1 (Thm 2, docstring, minor).** "up to the period `2π i / log q`" should read "up to `π i / log q`", because
  `sin(t log q) = 0` iff `t ∈ πℤ / log q`. On the odd translates, λ is negative real. The self-adjoint sentence is motivation only;
  there is no operator in the Lean.
- **F2 (Thm 3, docstring overreach).**
  - The Lean has no operator, no self-adjointness, no zeta or L-function, no zeros, and nothing Siegel. Its hypotheses are only
    "this one number `q^s + q^(1−s)` has imaginary part 0" and "its modulus is `< 2√q`".
  - The "Siegel-type zero" case the docstring names is just `sin(Im s · log q) = 0`: the lines `Im s ∈ (π/log q)ℤ` at any σ, not
    literally real `s`.
  - The phrase "Self-adjoint plus no Siegel-type zero gives the line" makes it sound as if an RH-type mechanism has been
    formalised. What is formalised is the elementary Ihara/Ramanujan-graph fact about one parameter. Any transfer to ζ is not in
    this statement.
  - Suggested gloss: "If `q^s + q^(1−s)` is real and of modulus `< 2√q`, then `Re s = 1/2`. (Motivation: if λ is the eigenvalue of a
    self-adjoint operator and lies inside the Ramanujan band, then its parameter is on the line.)"
- **Note (not a flag).** All three statements are true for every `0 < q` (for Thm 3, `q = 1` holds only vacuously). Thm 3 also holds
  with `≤` when `q ≠ 1`. The chosen hypotheses are stronger than needed, which is harmless.

## Summary
All three statements are true as written and were each proved in scratch (Mathlib, no sorry). None is vacuous.
- Thm 1 (`tree_im`): OK.
- Thm 2 (`tree_real_iff`): OK. Minor docstring slip: the half-period should be `πi/log q`, not `2πi/log q`.
- Thm 3 (`re_eq_half_of_real_of_lt`): FLAG for the docstring only. The "self-adjoint operator" and "Siegel-type zero" language is
  interpretation that the Lean does not contain. Mathematically it is trigonometry plus AM–GM on a single complex number.
- Hypotheses: `1 < q` could be `0 < q` in all three, and Thm 3 could use the closed band when `q ≠ 1`.


## 4. Comparison (orchestrator, 2026-10-29)

All three read as intended (plan §3) and are true, non-vacuous. The flags are docstring-only and correct: the period is πi/log q, not 2πi/log q (the docstring of `tree_real_iff` overstates it by a factor 2); the docstring of `re_eq_half_of_real_of_lt` glosses the Lean (one complex number, trigonometry and AM–GM) in operator / Siegel-zero language that is motivation, not content: the "Siegel-type" case of the Lean is Im s ∈ (π/log q)ℤ, not a real zero. The hypotheses could be weakened (0 < q in place of 1 < q where noted); they are frozen as written. Docstrings are frozen; no statement changed after the read-back.
