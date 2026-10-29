# Blind read-back — `replan/golden-closure`, 1 bundle and 6 statements (2026-10-29)

Auditor: a fresh Claude Opus agent that saw only `Def_RH_Golden_Chi5`, the six stubs and the existing leaf
`Thm_RH_zeta_ne_zero_of_half_lt_re`, all read with `git show replan/golden-closure:<path>` (@ 984198a), plus Mathlib
through lean-lsp (it evaluated `chi5` on 0..4 and proved the five closed statements in scratch). No plan, registry,
ledger, receipts, notes or commit messages. Nothing written in the repository. Its report is reproduced verbatim in §1;
the orchestrator's comparison in §2.

## 1. The auditor's report, verbatim

# Gate A blind read-back: replan/golden-closure @ 984198a

Read only the 8 listed files (via `git show`). Meanings checked with `lean_run_code` at the project's Mathlib
(definitions re-typed verbatim into scratch snippets; nothing written to the repo).

## Definitions

`Definitions/Def_RH_Golden_Chi5.lean` (namespace `RH.Golden`)

- `instance fact_prime_five : Fact (Nat.Prime 5)`: 5 is prime; supplies the `Field (ZMod 5)` instance that
  `quadraticChar` needs. **OK** (see note N1: it is a global, not scoped, instance).
- `chi5 : DirichletCharacter ℂ 5 := (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)`: the Legendre
  symbol mod 5, `a ↦ (a/5) ∈ {0, ±1} ⊂ ℤ`, cast into ℂ. Checked in Lean: `quadraticChar (ZMod 5)` takes the values
  0, 1, −1, −1, 1 on 0, 1, 2, 3, 4 (by `simp [quadraticChar_apply, quadraticCharFun]; decide`), and
  `chi5 a = ((quadraticChar (ZMod 5) a : ℤ) : ℂ)` holds by `rfl`. So it is exactly the quadratic character mod 5
  (primitive, conductor 5, the character of ℚ(√5)). **OK**
- `GoldenRH : Prop := ∀ s : ℂ, 1 / 2 < s.re → riemannZeta s * LFunction chi5 s ≠ 0`: for every complex s with
  Re s > 1/2 (the `1 / 2` is real division, = 0.5, since `s.re : ℝ`), ζ(s)·L(s, χ₅) ≠ 0. **OK**
  Meaningfulness: on Re s ≥ 1 it is unconditionally true (Mathlib: `riemannZeta_ne_zero_of_one_le_re` covers s = 1,
  where Mathlib's junk value `riemannZeta 1 = (γ − log 4π)/2` is nonzero; `LFunction_ne_zero_of_one_le_re` with
  χ₅ ≠ 1 covers L, incl. s = 1). On 1/2 < Re s < 1 it is RH ∧ GRH(χ₅) in that strip, which is open. Not vacuous
  (the hypothesis set is nonempty and the claim is not definitionally trivial), not trivially false (the trivial
  zeros of ζ and L(χ₅) lie in Re s ≤ 0; L(χ₅) is entire, no pole issue). Docstring identification with the Dedekind
  zeta of ℚ(√5) is right away from s = 1 (see N2).

## Statements

1. `RH.Golden.chi5_two : chi5 (2 : ZMod 5) = -1`. χ₅(2) = −1 (2 is a non-residue mod 5). True; proved in scratch.
   **OK**
2. `RH.Golden.chi5_ne_one : chi5 ≠ 1`. χ₅ is not the trivial character mod 5. True; proved in scratch from (1) and
   `MulChar.one_apply` at the unit 2. **OK**
3. `RH.Golden.golden_ne_zero_of_one_le_re (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s * LFunction chi5 s ≠ 0`.
   ζ(s)L(s,χ₅) ≠ 0 on the closed half-plane Re s ≥ 1, s = 1 included (Mathlib value). True; proved in scratch as
   `mul_ne_zero (riemannZeta_ne_zero_of_one_le_re hs) (LFunction_ne_zero_of_one_le_re chi5 (Or.inl chi5_ne_one) hs)`.
   **OK**
4. `RH.Golden.zeta_ne_zero_of_goldenRH (h : GoldenRH) (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0`.
   GoldenRH ⇒ ζ(s) ≠ 0 for Re s > 1/2. After `h`, the binders and conclusion are token-for-token those of the leaf
   `RH.zeta_ne_zero_of_half_lt_re (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0` (same real `1 / 2`, same
   `riemannZeta`, no opens or notation that could change elaboration). True; proved in scratch as
   `left_ne_zero_of_mul (h s hs)`. **OK**
5. `RH.Golden.goldenRH_iff : GoldenRH ↔ (∀ s, 1/2 < s.re → riemannZeta s ≠ 0) ∧ (∀ s, 1/2 < s.re → LFunction chi5 s ≠ 0)`.
   GoldenRH is equivalent to (leaf) ∧ (L(χ₅) zero-free on Re > 1/2). True (ℂ has no zero divisors); proved in
   scratch by `mul_ne_zero` / `left_ne_zero_of_mul` / `right_ne_zero_of_mul`. Its left conjunct is exactly the leaf's
   statement. **OK**
6. `RH.Golden.goldenRH : GoldenRH` (`by sorry`, open). ζ·L(χ₅) has no zero with Re s > 1/2, i.e. RH for ζ plus
   GRH for χ₅ (by 5), both on the half-plane. It implies the leaf (by 4); the converse would need GRH(χ₅), which
   does not follow from the leaf by any known argument. It is not equivalent to anything simpler than the conjunction
   in (5). **OK** with wording flag F1.

Comparison: `Theorems/Thm_RH_zeta_ne_zero_of_half_lt_re.lean` is the unchanged open leaf; nothing in this bundle
restates or weakens it. The only route from the bundle to the leaf is (4) ∘ (6), so closing the leaf this way
requires proving the strictly-more-informative `goldenRH`.

## Flags

- **F1 (wording, docstring of `goldenRH`).** "strictly stronger than `RH.zeta_ne_zero_of_half_lt_re`" is an
  informal claim: formally `goldenRH → leaf` is all that holds; strict strength is not a theorem (if GRH(χ₅) is
  true, both are true and hence equivalent). Suggest "implies the leaf; adds GRH for χ₅ on Re s > 1/2". No effect on
  the Lean statement.
- N1 (note, not blocking). `fact_prime_five` is a global instance (declared inside `namespace RH.Golden`, which does
  not scope it), so every downstream importer gets `Fact (Nat.Prime 5)`. Harmless: it is a `Prop`, so it is proof
  irrelevant and cannot create instance diamonds; `#synth` found no competing Mathlib instance under these imports.
  `scoped instance` or `local instance` would be tidier, but would need `open RH.Golden` in each statement file.
- N2 (note). The docstring of `GoldenRH` calls ζ·L(χ₅) "the Dedekind zeta function of ℚ(√5)". Right for s ≠ 1; at
  s = 1 the true ζ_K has a pole while the Mathlib product is a finite nonzero junk value. Since GoldenRH asserts
  non-vanishing and the junk value is nonzero (by 3), this does not affect truth or meaning.
- No coercion issues: `1 / 2` is ℝ-division in all four places it appears (`s.re : ℝ`); `chi5 (2 : ZMod 5)` is
  the explicit residue 2; the `Int.castRingHom ℂ` composition gives the intended {0, ±1} ⊂ ℂ values.

## Summary

1 definition bundle (3 declarations) + 6 statements read: all 9 **OK**. 5 of the 6 statements (chi5_two,
chi5_ne_one, golden_ne_zero_of_one_le_re, zeta_ne_zero_of_goldenRH, goldenRH_iff) are true and were proved
in scratch from current Mathlib; `goldenRH` is the open target, equivalent to (leaf) ∧ GRH(χ₅) on Re s > 1/2,
and implies the leaf, whose statement the bridge's conclusion matches exactly. `chi5` is the quadratic
character mod 5 (values 0, 1, −1, −1, 1 checked). `GoldenRH` is meaningful under Mathlib's `riemannZeta 1`
convention. Flags: 1 wording (F1, docstring "strictly stronger"); 2 non-blocking notes (N1 global instance,
N2 Dedekind-zeta docstring at s = 1).


## 2. Comparison with the intent (orchestrator, 2026-10-29)

The intent (plan `dag/plans/2026-10-29_golden_closure.md` §1): χ₅ the character of ℚ(√5); `GoldenRH` the half-plane
statement for ζ·L(χ₅); the unconditional edge Re s ≥ 1; the bridge to the root's leaf; the exact equivalence; the open
target. The auditor reads all nine declarations as exactly that, confirms χ₅'s values (0, 1, −1, −1, 1), that the bridge's
conclusion matches the leaf token for token, and that `GoldenRH` is not vacuous. Its flag F1 is right: "strictly
stronger" in the `goldenRH` docstring is informal (only the implication is a theorem; strictness would need a zero of
L(χ₅) off the line with ζ zero-free, which nobody can exhibit); N2 is right: ζ·L(χ₅) is Mathlib's continued product,
which differs from the Dedekind zeta function only at its pole s = 1. Both are docstring wording; statements are frozen
as written and docstrings are not edited after Gate A. No statement changed after the read-back.
