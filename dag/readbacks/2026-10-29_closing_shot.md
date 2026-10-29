# Blind read-back — `replan/closing-shot`, 8 statements (2026-10-29)

Auditor: a fresh Claude Opus agent that saw only the eight stubs, the `heckePoly` bundle and the open leaf (read with `git show replan/closing-shot:<path>` @ e474408) plus Mathlib through lean-lsp. No plan, registry, receipts, notes or commit messages. Nothing written in the repository. Report verbatim in §1; comparison in §2.

## 1. The auditor's report, verbatim

# Gate A blind read-back: replan/closing-shot @ e474408

Files read (via `git show replan/closing-shot:<path>` only): the eight `Theorems/Thm_RH_Shot_*.lean` stubs,
`Definitions/Def_RH_PhotonRenorm_HeckePoly.lean`, `Theorems/Thm_RH_zeta_ne_zero_of_half_lt_re.lean`.
Scratch Lean checks were run through lean-lsp `run_code` (nothing written to the repo).

Definition used: `heckePoly a p s = 1 - a * p^(-s) + p * (p^(-s))^2` (complex cpow, `p : ℕ` cast to ℂ).

## Statements

### 1. `RH.Shot.riemannZeta_re_neg_im_zero_of_real` - OK
Math: for real 0 < σ < 1, ζ(σ) is real and ζ(σ) < 0.
True: yes. Mathlib's `riemannZeta` agrees with the classical analytic continuation on ℂ \ {1}; it is
real on real arguments (`riemannZeta_conj` exists in Mathlib, `Mathlib/NumberTheory/Harmonic/ZetaAsymp.lean`), and
ζ(σ) = η(σ)/(1 - 2^{1-σ}) with η(σ) > 0 (alternating series) and 1 - 2^{1-σ} < 0 on (0,1). Both hypotheses
are needed for the "< 0" part (ζ(0) = -1/2 is also negative, but ζ(σ) > 0 for σ > 1 and has trivial zeros on the
negative axis). Not vacuous, not trivial (needs the η-route or an integral representation in Lean).
Docstring matches the Lean.

### 2. `RH.Shot.riemannZeta_ne_zero_of_real` - OK
Math: ζ(σ) ≠ 0 for real σ ∈ (0,1). True (immediate from 1). Not vacuous. Docstring "no exceptional (real) zero
of ζ in (0,1)" matches.

### 3. `RH.Shot.mul_one_sub_im_eq_zero_iff` - OK (trivial)
Math: Im(s(1-s)) = Im s · (1 - 2 Re s), so it is 0 iff Re s = 1/2 or Im s = 0. True; proved in scratch in a
few lines (`Complex.mul_im`, `ring`, `mul_eq_zero`). Elementary algebra. The docstring's "self-adjoint eigenvalue"
wording is interpretation only; the Lean is pure algebra.

### 4. `RH.Shot.zeta_ne_zero_of_selfAdjoint_of_noRealZero` - FLAG (see F1, F2)
Math: if (hsa) every zero s of ζ with Re s > 1/2 has Im(s(1-s)) = 0, and (hreal) ζ has no zero on the real
segment (1/2, 1), then ζ(s) ≠ 0 for Re s > 1/2. True as stated, and easy: by 3, hsa plus Re s > 1/2 forces
Im s = 0; real s ∈ (1/2,1) is excluded by hreal, real s ≥ 1 by Mathlib `riemannZeta_ne_zero_of_one_le_re`.
`hreal` is redundant (it follows from statement 2). Docstring matches the Lean except for the label "self-adjointness".

### 5. `RH.Shot.zeta_ne_zero_of_selfAdjoint` - FLAG (see F1)
Math: hsa ⇒ ζ(s) ≠ 0 for Re s > 1/2. True as stated (4 + 2).
Conclusion vs. the open leaf: the conclusion `(s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0` is character-for-
character the statement of `RH.zeta_ne_zero_of_half_lt_re` (same `1 / 2 : ℝ`, same `s.re`, same `≠ 0`). It
matches exactly, but only under the extra hypothesis `hsa`; it closes the leaf only if `hsa` is proved.

**What `hsa` asserts, precisely.** `∀ s, ζ s = 0 → 1/2 < Re s → Im(s(1-s)) = 0`. By 3, and since Re s > 1/2
rules out Re s = 1/2, this is exactly: *every zero of ζ with Re s > 1/2 is real.* No operator, Hilbert space or
adjoint appears anywhere; "self-adjoint" is only a name in the docstring.

**Strength.** `hsa` is equivalent to the open leaf (hence to RH), unconditionally modulo statement 2:
- leaf ⇒ hsa: vacuous (no zeros with Re s > 1/2).
- hsa ⇒ leaf: this theorem.
I proved in scratch (compiles, no sorry):
`(∀ σ:ℝ, 1/2<σ → σ<1 → ζ σ ≠ 0) → ((hsa) ↔ (∀ s, 1/2 < s.re → ζ s ≠ 0))`.
So `hsa` is satisfiable iff RH is true; it is neither weaker nor stronger than RH. Statement 5 is
"RH-in-disguise ⇒ RH": true, but it does not reduce the open problem at all; the whole difficulty moves into
`hsa`.

### 6. `RH.Shot.heckePoly_eq_zero_iff` - OK
Math: for p > 0, 1 - a p^{-s} + p p^{-2s} = 0 ⇔ p^s + p^{1-s} = a (multiply by p^s ≠ 0; p·p^{-s} = p^{1-s}).
True; proved in scratch against a copy of the definition (`Complex.cpow_neg`, `Complex.cpow_add` with p ≠ 0,
`field_simp`). `hp : 0 < p` is needed (for p = 0, `0^(-s)` conventions break the equivalence in general).
Docstring matches; "the pencil is the walk" is a label.

### 7. `RH.Shot.heckePoly_zero_re_eq_half` - OK
Math: p > 1, a real, a² < 4p, heckePoly a p s = 0 ⇒ Re s = 1/2. True: x = p^{-s} is a root of
p x² - a x + 1 with negative discriminant, so the roots are a non-real conjugate pair with product 1/p, hence
|x|² = 1/p; |p^{-s}| = p^{-Re s}, and p > 1 gives Re s = 1/2. Both hypotheses needed (a² ≥ 4p gives real
roots off the line; p = 1 is excluded since then the band says nothing about Re s). Not proved in scratch
(standard argument). Docstring matches. This is the local (Ramanujan-type) statement for one Euler factor; it
says nothing about ζ.

### 8. `RH.Shot.photon_outside_band` - OK (trivial)
Math: 4p ≤ (p+1)², i.e. (p-1)² ≥ 0. True for every real p; proved in scratch by `nlinarith`. Docstring
("p + 1 is never strictly inside the band a² < 4p") matches. No connection to ζ in the Lean.

### Definition `RH.PhotonRenorm.heckePoly` / `photonPoly` - OK
Plain definitions, generated, no `sorry`; `photonPoly p = heckePoly (p+1) p`, the local factor of the
Eisenstein series at p (1 - p^{-s})(1 - p^{1-s}).

### Reference: `RH.zeta_ne_zero_of_half_lt_re` (root's open leaf)
`(s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0`, open, docstring correct.

## Flags

- **F1 (5, 4): `hsa` is equivalent to RH.** `hsa` says "every zero of ζ with Re s > 1/2 is real"; together with
  statement 2 (provable) it is equivalent to the open leaf, both directions checked in scratch Lean. The closing
  theorem is therefore true but circular as a route: discharging `hsa` is exactly as hard as the leaf. The name
  and docstrings ("self-adjointness", "the shot: the root's leaf from self-adjointness alone", "self-adjoint
  eigenvalue") suggest an operator-theoretic input that is not in the Lean. Gate A should record that this
  node does not lower the open problem; a statement that actually encodes self-adjointness would have to name an
  operator and its spectrum, and proving it would still be RH-hard.
- **F2 (4): `hreal` is redundant** (implied by statement 2, and by 1). Harmless, but the two-input version adds
  no content over 5.
- **F3 (6, 7, 8): disconnected from ζ.** These are correct local Euler-factor facts (and 8 is trivial algebra).
  None of them, as stated, feeds `hsa` or the leaf; no statement in this batch links `heckePoly` to `riemannZeta`.
  Fine as a record, not a step toward the root.
- Minor: 3 and 8 are trivial (a few tactics each).

## Summary

All eight statements are true as stated; none is vacuous in the sense of an unsatisfiable hypothesis. 1, 2, 6, 7
are substantive and correct (1 holds for Mathlib's `riemannZeta`); 3 and 8 are trivial. The closing theorem's
conclusion matches `RH.zeta_ne_zero_of_half_lt_re` exactly, but its hypothesis `hsa` ("every zero with
Re s > 1/2 is real") is equivalent to that very leaf, so `zeta_ne_zero_of_selfAdjoint` is a correct
reformulation of RH, not a reduction of it. Verdicts: 1 OK, 2 OK, 3 OK, 4 FLAG (F1, F2), 5 FLAG (F1), 6 OK, 7 OK,
8 OK; definition OK.


## 2. Comparison with the intent (orchestrator, 2026-10-29)

The auditor is right and its main flag stands: `hsa` as written (`(s*(1-s)).im = 0` for zeros right of the line) contains no operator; given no real zeros it says "every zero right of the line is real", which is equivalent to the leaf (it proved both directions). The plan says hsa is RH-strength; the docstrings of statements 4 and 5 call it "self-adjointness", which is the motivation (a self-adjoint operator has real eigenvalues), not what the Lean asserts. What the batch proves unconditionally is statement 2 (no real zero of ζ in (0,1)) and the local pencil facts 6–8; statements 4–5 reduce the leaf to "no non-real zero right of the line", a restatement, not a reduction. Follow-up (Tom: "we have so much for HSA"): restate the input with an actual operator — a self-adjoint operator whose eigenvalues include ρ(1 − ρ) for every zero right of the line — so the realness is derived from `IsSelfAdjoint`, matching the repository's `HilbertPolya.Tower` and Brandt operators. No statement changed after the read-back.
