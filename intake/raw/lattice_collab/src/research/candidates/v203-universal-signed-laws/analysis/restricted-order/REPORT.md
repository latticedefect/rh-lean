# Restricted insertion-order test

Exact external arithmetic plus a paper sphere-moment argument; no Lean claim.
In orthonormal sphere coordinates let F=(xi0²+xi4²)². This is invariant under
the actual unitI map. For A_b=L_b H L_b⁻¹, the two coordinate-plane overlap
matrix has entries (0,alpha;-alpha,0), where alpha² is the square of
2*(b0²+b4²)/N(b)-1. The complete physical shell check verifies this directly.
Gaussian Wick pairings and the eight-dimensional sphere normalization give
integral F(y)F(A_b y)=(alpha⁴+4 alpha²+1)/210.

Both actual shell2 and shell3 have average alpha²=2/5; their alpha⁴ averages
are 1/4 and 11/42. Hence integral F K F=1/17640>0. These are complete exact
normalized sums, with original membership, norms and distinctness checked.
This excludes K<=0 on all unitI-invariant functions. F is not the actual clock;
no such exclusion on its restricted one-parameter family follows.

Reproduce with python3 -B on check.py. RESULT.json pins sources/cache/code.
The sphere-moment interpretation is paper mathematics; no statistical premise
or newly formalized theorem is asserted. This diagnostic guides discovery and
is not an input to the selected universal shell-ratio Lean corollary.
