# Next: mixed trace parity, then both-order scalar integrality

V127 completes the standalone norm-three residue/frame route. Do not re-prove
that classification, the frame identities, the norm-three obstruction, the
conditional norm-two axis classification or the exact profile/congruence bridges.
Full scalar integrality (P), full signed sum (T), literal calibration and RH
remain open.

## First bounded target: the mixed modulo-two trace identity

Use the original integer `latticeProduct`, `latticeN/Q/C/E`, and
`coefficientBasis` from the frozen V127 residue bundle. For every original
integer coefficient pair c,d with c nonzero modulo 2, N(c) even and N(d) odd,
prove in each order:

    [∀ j, 2 divides Q,C,E of d⋆(c⋆basis_j)] ⇒ product(c,d)_0 ≡ d_1 (mod 2),
    [∀ j, 2 divides Q,C,E of c⋆(d⋆basis_j)] ⇒ product(c,d)_0 ≡ d_1 (mod 2).

These are literal nested products; no associativity or unit quotient is assumed.
The output coefficient zero is twice the physical octavian scalar coordinate.
The V126 `input-tests/mixed_mod2.py/json` gives exact external guidance: 120
passing nonzero-c pairs per order. JSON is not a Lean premise. Reuse V127's
proved cast/basis-certificate strategy, adapted to modulo 2. Test a small
kernel block first; keep default limits and ordinary kernel decisions.

Two small actual-object suppliers are also needed:

- N(c)=2 excludes the all-even coefficient vector: c=2u would give 2=4N(u).
- Prove the original scalar row, using physical_latticeProduct and octB:
  `2 * scalar(physicalVec(latticeVec(latticeProduct c d))) = product(c,d)_0`.
  This is octavian scalar coordinate zero, not an embedding real part.

Then assemble **forward-order P**. At norms 2 and 3, V127
`mixed_all_lattice_integral_iff` gives the mixed modulo-2 premise, and
`mixed_two_three_integral_outer_even` gives 2|d_1. The new trace identity makes
product(c,d)_0 even and therefore the physical scalar part an integer.
Preserve all actual lattice inputs; eight basis tests are used only after the
proved all-input premise supplies them. Record forward-order P distinctly
until the reverse order is also proved.

## Reverse order: two remaining restrictions

1. Kernel-prove the standalone norm-two restriction: N(c) even and all eight
   basis-output Q,C,E even imply c_0,...,c_6 even (equivalently c mod2 is 0 or e7).
   V126 `structure/residue2.json` contains short Boolean polynomial certificates.
   V127 `norm_two_signed_axis_of_even` then gives exactly a signed `frameAxisCoeff j`
   at norm two. Its seven-even premise is not already discharged.
2. For each of the eight actual `frameAxisCoeff j`, prove that N(d) divisible
   by 3 and the transported Q,C,E tests on `axis⋆(d⋆basis_l)` force at least five
   coordinates of `integerFrame d` divisible by 3. V126 `structure/transport3.json`
   guides these eight predicates; do not assume they equal the standalone one.
   Handle negative axes by the actual quadratic sign invariance. Apply V127
   `norm_three_even_of_five_frame_dvd_three`, then the mixed trace identity.

These paths can use fresh workers with distinct ownership. Reuse the V127
actual product and normalization interfaces; introduce no new shell cache or
large source-path scan. The dyadic condition alone admits odd trace, and the
failed constant-multiplier quadratic shortcut remains only a failed search.

## After both orders of P

Exclude outside-domain profile matches, reindex the complete signed finite
source using V125's proved pairing, handle finite integer-scalar domains and
match V114's literal normalization. This is target T; pair cancellation alone
does not prove it. It constrains the fixed source family and does not establish
an original-weight signed estimate or exclude other sources/growing carriers.

All completed claims require intended-object Lean proofs, fresh source-matched
builds, named transitive axiom audits and independent review. Preserve the
minimal dependency graph, exact next action and job state at useful boundaries.
The uniform actual-height transfer, independent signed bound with all prime
powers/original weights/taper, and exact moving-height RH implication remain
separate open obligations.
