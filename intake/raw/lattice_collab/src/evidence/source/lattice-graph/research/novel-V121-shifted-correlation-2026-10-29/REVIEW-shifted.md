# Independent review of the shifted-character expansion

Reviewer: root. Author: `/root/desert_norm_transfer`.
Reviewed `ShiftedCharacters.lean` at
`5ad0a2cd1110703a9c9ea31bffe23f068adafa769ffea370bd1d2f8550f2e2ee`
and `ShiftedCorrelation.lean` at
`4c5f9ecefc5341a520e86abb6e9e7b6dc3cedf7a0f4cdfffc78d8dcc7600eac0`.

The shift is exactly coordinatewise addition of one modulo d, including
wraparound. `lamN_shiftColors` derives its effect on the actual integer's
prime factorization, rather than postulating an effect on arbitrary arrays.
Multiplicativity uses nonzero integers, supplied by the positive finite cut.
The character sum contributes d^|D| and keeps the product valuation condition
inside D. The admissibility of both factors supplies divisibility outside D.
Thus the retained product has every valuation divisible by d.

The weighted expansion is a bilinear product of two literal finite sums,
with one common arbitrary weight function f. It is not an absolute square,
an average over height, or a product of separate averages. There are two
distinct original integer cuts. The shifted color first belongs to b, as
it must. `admissible_color_swap` uses the actual swap bijection of the finite
pair set and symmetry of f(a)f(b) to move it to a. It does not equate the
two colors termwise, and would not justify this step for arbitrary unequal
factor weights.

The complex-power endpoint unfolds the existing V120 `partialRootMember`
and retains its exponent s/d. The definitions and statements include empty
D, N=0 and d=1. The lack of a primality assumption on D is sound here because
factorization at a nonprime is zero; this is not a kernel-decomposition claim
that would require primes.

No semantic issue found. These are intermediate exact identities, not a
bound or RH conclusion. The final consumer must still prove perfect-power
regrouping, normalization and finite outer support. Release compilation and
transitive axiom evidence are provided by the central audit.
