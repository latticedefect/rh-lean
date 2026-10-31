/-!
# Holes analysed and NOT filled (comment-only; nothing here compiles or claims a proof)

Each entry: statement source, verdict, reason.  No Lean proof was found or is claimed.

## Certificate.nearBlock_nonneg (Certificate.lean:83) -- FALSE per the source's own docstring
`0 ≤ nearBlock x g` for every window.  The docstring records "REFUTED AS STATED": receipt 165, at L = 12 the
fired witness has nearBlock = -4.81 < 0 (the far band pays the difference).  The refutation is numerical (a
digamma integral); not reproduced in Lean.  Also: if true it gives `StabilityHypothesis` via
`stability_of_nearBlock`, i.e. it would be RH-strength.

## PaymentFG.sign_ineq (PaymentFG.lean:123) -- FALSE (non-constructively), per the source's obstruction note
Worst case T = all n with 2 ≤ n ≤ e^L; the inequality reduces to psi(x) - x <= (1+gamma) sqrt(x) (1+o(1)) for all x,
which Littlewood's Omega_+ (sqrt(x) log log log x) refutes.  Checked numerically here with exact Lambda(n),
L = 1..17: RHS - LHS of the statement stays positive (3.3 at L=1 up to 4267 at L=17), so no small counterexample;
a counterexample would need astronomically large x.  Not provable in Lean (it is false) and not refutable in Lean at the
pin (Littlewood's theorem is not in Mathlib).

## PaymentTeeth.anchor_data / EnvelopeDecomposition.envelope_anchor -- FAILED (certified numerics)
`c <= marginT (log n0)` with n0 = 22026, c = 3/10: marginT is pole + digamma arch integral of cosTransform(mirrorMode)^2
- tooth comb, with mirrorMode built from ContDiffBump.  The source itself says: "certified numerics, not proof
engineering".  No elementary route; not attempted beyond reading (the window has no closed-form Fourier transform).

## EnvelopeDecomposition.envelope_tooth_step (:484) -- FAILED / likely false at large n
The step marginT(log n) <= marginT(log (n+1)) for ALL n >= 1 contains the same prime-sum comparison as sign_ineq
(source: "same wall as smooth_growth_domination"); the explicit-PNT-error wall.  Not attempted in Lean.

## ExplicitFormula.explicit_formula_windows_weighted (ExplicitFormula.lean:28) -- NOT A REAL HOLE
SORRY_CENSUS_2026-08-31.md: "byte-identical to the PROVED Assembly.explicit_formula_windows_weighted, cycle
Assembly -> PoleTerms -> ExplicitFormula verified; structurally dead".  The proof exists in the thesis
(RiemannHypothesis/Assembly.lean, 1727 lines, 15 modules on its term); reproducing it here is an extraction job
(unit-sized), not a tactic grind.  Not attempted.

## DeBruijnBudget.deBruijn_budget_poly / _prod (:485/:508) -- FAILED (research-level)
de Bruijn 1950 Theorems 26/27 (Lee-Yang for trigonometric integrals).  The source's own comment: the proof needs a
degree-uniform initial strip (de Bruijn's Lemma 3, "whose proof the paper itself omits"), the least-strip argument,
and Hurwitz for the infinite product.  Not attempted.

## OnoSaad / HeckeOperator sorry defs
hurwitzClassNumber: constructed (Hurwitz.lean).  eichlerSelbergTrace, heckeOperator, cuspDim, brandtMatrix: need Hecke
operators on S2(Gamma0(p)) (not in Mathlib at the pin); defining them by the very formula the axioms assert would make
the axioms trivial.  Not constructible honestly.
-/
