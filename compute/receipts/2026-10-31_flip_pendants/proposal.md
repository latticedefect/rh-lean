# flip_pendants — proposal (before any computation; 2026-10-31)

Tom, 2026-10-31: "go but try it in lean if you can", after `ricci_flip` (every vertex the flow sheds is a fixed point of
the Frobenius flip; 44 of 46 are pendants). One lookup before this file: Sage's `hilbert_class_polynomial` for
D = −3, −4, −7, −8, −12, −16 (x, x − 1728, x + 3375, x − 8000, x − 54000, x − 287496) and −15
(x² + 191025x − 121287375); standard, not experiment data.

## The lemma being tested (proof sketch; not in Mathlib, so not in Lean)
In the supersingular 2-isogeny graph (T₂ of `SupersingularModule(p)`), let v be a pendant (at most one distinct
neighbour). Either v has a loop (a degree-2 endomorphism, non-scalar, trace t with t² < 8: discriminant −4, −7, −8), or
two distinct 2-isogenies to the same neighbour w compose to a non-scalar degree-4 endomorphism φ̂₁∘φ₂ (trace t with
t² < 16: discriminant −16, −15, −12, −7). By Deuring lifting v is the reduction of a CM curve with CM by an order
containing it; superorders add −3, −4. All of −3, −4, −7, −8, −12, −16 have class number 1 (j ∈ ℤ ⇒ j ∈ F_p ⇒
fixed by Frobenius). −15 has class number 2, j ∈ ℚ(√5): its reductions are F_p-rational when (5/p) = 1 and are a
Frobenius-swapped pair when (5/p) = −1 (unless they coincide mod p).
The integer part (the trace enumeration t² < 4·deg and the discriminants) is in Lean
(intake/raw/plans_2026-10-31/ricci/PendantDisc.lean).

## Predictions, all primes 11 ≤ p ≤ 3600
- L1: every pendant j is a root mod p of H_D for some D ∈ {−3, −4, −7, −8, −12, −15, −16}.
- L2: every pendant that is not Frobenius-fixed is a root of H_{−15} mod p and (5/p) = −1.
POSITIVE: L1 and L2 hold at every prime. NEGATIVE: any pendant outside L1 (the sketch is wrong). MIXED: L1 holds, L2 fails.
Recorded: pendant counts by D, the number of non-fixed pendants (golden-field exceptions) and their primes; the two
non-pendant shed vertices of `ricci_flip` (j = 101 at 251, j = 72 at 499) typed by D (no prediction for them).
Sage 10.9, cap 60 min.
