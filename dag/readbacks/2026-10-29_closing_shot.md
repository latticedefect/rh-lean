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


## 3. Second read-back: the three operator statements (@ 215bf86), the auditor's report verbatim

# Gate A blind read-back: replan/closing-shot @ 215bf86 (three operator statements)

Read: the three `Theorems/Thm_RH_Shot_*.lean` files, `Definitions/Def_RH_HilbertPolya_Tower.lean`, and the open leaf
`Theorems/Thm_RH_zeta_ne_zero_of_half_lt_re.lean`. Scratch checks were run with lean-lsp `run_code` at the project's pin
(0df444a). Nothing was written to the repository.

## Statements

### 1. `RH.Shot.eigenvalue_im_eq_zero` (OK)
- **Mathematics:** E is a complex Hilbert space and A : E → E is a bounded self-adjoint operator. If A v = μ v with
  v ≠ 0, then Im μ = 0.
- **True as stated?** Yes. This is the standard fact. A scratch proof compiled: ⟪v,Av⟫ = ⟪Av,v⟫ by the adjoint,
  which gives μ‖v‖² = conj(μ)‖v‖², and cancelling the nonzero ⟪v,v⟫ gives Im μ = 0.
- **Hypotheses:** all are needed (hA, hv). Not vacuous.
- **Docstring vs Lean:** they match.

### 2. `RH.Shot.zeta_ne_zero_of_hilbertPolya` (FLAG)
- **Mathematics:** A is a bounded self-adjoint operator on a Hilbert space E. Suppose that for every zero s of ζ with
  Re s > 1/2 there is a nonzero v with A v = s(1−s) v (`hspec`). Then ζ(s) ≠ 0 for all Re s > 1/2.
- **True as stated?** Yes, and it can be proved without RH, as follows.
  - By statement 1, s(1−s) is real.
  - Im(s(1−s)) = Im s · (1 − 2 Re s). This identity was checked in scratch.
  - With Re s > 1/2, s(1−s) real forces Im s = 0, so s is a real number σ > 1/2.
  - Real zeros with σ ≥ 1 are excluded by Mathlib (`riemannZeta_ne_zero_of_one_le_re`).
  - Real zeros with σ ∈ (1/2, 1) need the classical fact that ζ(σ) < 0 there, for example via the η function. I could
    not find this fact in Mathlib at 0df444a (searched by loogle and leansearch). It is a true lemma, but the proof
    needs it as an input that does not yet exist.
- **Hypotheses:** hA is used. It is the only way to exclude non-real eigenvalues.
- **Is `hspec` satisfiable?**
  - If RH (the leaf) is true, `hspec` is vacuous. Any (E, A) satisfies it, for example A = 0 on ℂ. Checked in scratch
    by deriving `hspec` for A = 0 directly from the leaf.
  - If RH is false, an off-line zero ρ with Re ρ > 1/2 is non-real (a real ρ would have to be a real zero, which is
    excluded above). So ρ(1−ρ) is non-real, and no self-adjoint A can have it as an eigenvalue. `hspec` is then
    unsatisfiable for every (E, A).
- **Relation to the leaf:** "∃ E A, IsSelfAdjoint A ∧ hspec" is **equivalent to the leaf**.
  - leaf ⇒ the pair: take A = 0.
  - The pair ⇒ leaf: this is the theorem itself.
  - For the concrete choice A = 0 on ℂ, `hspec` ⇔ leaf follows directly. Checked in scratch: with A = 0, an
    eigenvalue s(1−s) = 0 forces s ∈ {0, 1}, and ζ(1) ≠ 0 is in Mathlib.
  - On the trivial space E = 0, `hspec` says literally "no zeros right of the line", which is the leaf verbatim.
  - So `hspec` is the leaf rephrased. It is not a weaker, independent input. It quantifies over exactly the set the
    leaf says is empty.
- **Other notes:**
  - A is bounded (`E →L[ℂ] E`), so all its eigenvalues have size at most ‖A‖. A genuine Hilbert–Pólya operator is
    unbounded. This does not matter here only because `hspec` is vacuous under RH.
  - The eigenvalue convention is s(1−s), not the classical γ with ρ = 1/2 + iγ. Both are fine as stated.
- **Docstring vs Lean:** the literal content matches. The title "Hilbert–Pólya" suggests a spectral realisation of all
  the zeros, but the hypothesis only concerns zeros right of the line, which RH says do not exist.
- **FLAG:** the statement is true, but closing it does not advance the leaf. Any use of it to discharge the leaf must
  supply `hspec`, and `hspec` is equivalent to the leaf.

### 3. `RH.Shot.zeta_ne_zero_of_tower` (FLAG)
- **Definition `RH.HilbertPolya.Tower E`:** any sequence `A : ℕ → (E →L[ℂ] E)` of bounded operators, each self-adjoint.
  - Nothing in the Lean ties it to Brandt matrices, Eichler, levels, or ζ.
  - `Tower.evolution` is exp(i t A_k) as a unitary. It is a correct construction but is not used by statement 3.
- **Mathematics:** the same as statement 2, except each zero s with Re s > 1/2 only needs to be an eigenvalue
  s(1−s) of *some* level operator A_k.
- **True as stated?** Yes. The argument is the same: apply statement 1 to `Tw.A k` with `Tw.selfAdjoint k`, then use the
  same real-zero-free input on (1/2, 1).
- **Does it really use the tower's self-adjointness?** Yes. `Tw.selfAdjoint k` is the only content of the tower that is
  used, and it is essential for ruling out non-real eigenvalues. Nothing else about the tower is used: not `evolution`,
  any arithmetic structure, or any relation between levels.
- **Is `hspec` satisfiable?**
  - Under RH: yes, vacuously. The tower of zero operators on ℂ satisfies it; this compiled in scratch against the real
    `Def_RH_HilbertPolya_Tower`.
  - If RH is false: no tower satisfies it, for the same reason as statement 2.
  - So "∃ Tw, hspec" is **equivalent to the leaf**.
- **Docstring vs Lean:** the docstring says "on the repository's tower", but `Tw` is an arbitrary universally
  quantified family of self-adjoint operators, not a specific tower. The definition's docstring ("The Brandt tower …
  (Eichler)") likewise describes nothing that the Lean enforces.
- **FLAG (a):** this is the same circularity as statement 2. `hspec` is the leaf in disguise.
- **FLAG (b):** "the repository's tower" overstates the content. No concrete tower is fixed, so this statement is
  statement 2 for a countable family of operators.

## Flags
1. **`zeta_ne_zero_of_hilbertPolya`: `hspec` ⇔ leaf.**
   - Under RH it is vacuous and is satisfied by A = 0. Without RH it is unsatisfiable by any self-adjoint A.
   - Proving the theorem closes nothing. Discharging the leaf through it requires constructing (E, A, hspec), which
     is exactly as hard as the leaf.
   - It is not strictly weaker than the leaf and adds no information.
2. **`zeta_ne_zero_of_tower`: the same equivalence.** The tower contributes only "each A_k is self-adjoint". This
   self-adjointness is genuinely used (to make eigenvalues real), but it cannot help, because the eigen-hypothesis is
   only about zeros the leaf already denies.
3. **`zeta_ne_zero_of_tower` docstring overclaim.** "The repository's tower" and "Brandt/Eichler" have no Lean content.
   `Tower` is any ℕ-indexed family of self-adjoint bounded operators.
4. **A proof dependency for statements 2 and 3 (a note, not a defect of the statement).**
   - Both proofs must exclude real zeros of ζ on (1/2, 1). Self-adjointness gives no contradiction there, because
     s(1−s) ∈ (0, 1/4) is real.
   - I found no such lemma in Mathlib at 0df444a. Only Re ≥ 1 non-vanishing and ζ(1) ≠ 0 are present.
   - A solution will need it, for example via the η function and an alternating-series bound.

## Summary
- `eigenvalue_im_eq_zero`: OK. True and standard; a scratch proof compiles.
- `zeta_ne_zero_of_hilbertPolya`: FLAG. True, but the hypothesis `hspec` is equivalent to the open leaf. It is vacuous
  under RH (A = 0 works) and unsatisfiable without RH. A "closing shot" through it is circular.
- `zeta_ne_zero_of_tower`: FLAG. It uses the tower's self-adjointness genuinely but only, with the same circular
  `hspec`. The docstring's "repository's tower" names nothing specific.
- Neither closing statement reduces the leaf to anything weaker. Each relocates the leaf into a hypothesis.


## 4. Comparison (orchestrator, 2026-10-29)

Right again: `hspec` is the leaf in operator clothing (vacuous under RH, with A = 0; unsatisfiable if RH fails), as any input that implies the leaf and is implied by it must be. What the operator form adds is that self-adjointness is genuinely used; `Tower` is any sequence of self-adjoint operators (the docstring's "the repository's tower" names the structure, not a Brandt construction). The real-zero lemma the auditor could not find in Mathlib is statement 2 of this batch. No statement changed after the read-back.
