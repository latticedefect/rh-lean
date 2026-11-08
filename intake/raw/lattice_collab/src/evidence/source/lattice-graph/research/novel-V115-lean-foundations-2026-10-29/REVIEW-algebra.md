# Independent review of the real coordinate algebra

Root review, 2026-10-29. The reviewer did not author ClockAlgebra.lean.

The three coordinate operations are connected to the imported original
definitions: star_int_eq, fieldMul_int_eq and normSq_int_eq are literal
equalities with Generations.starZ, fieldZ and normZ. The ring-homomorphism
lemmas then transport those operations to the real coordinates used by
the analytic model. This is more than comparing numerical output from
two implementations.

The positive quadratic form has weights (1,2,3,6,1,2,3,6). Its composition
identity is proved as a universal polynomial identity. The inverse of
normalized left multiplication is obtained by octavian conjugation;
the proofs preserve the parentheses of every product. No associative
rearrangement of a three-factor octavian expression is used.

The distinct field conjugation fixes the first four coordinates and
negates the last four. Its product with the original field multiplication
has coordinates (normSq, cm2, cm3, cm6, 0, 0, 0, 0). The fieldNormPoly
formula is proved equal to the product of the four squared complex
embedding moduli at the four choices of signs of sqrt(2), sqrt(3).
This supplies both the intended coordinate norm and its nonnegativity.
It does not assert an unproved identification with an abstract number
field or its algebraic norm API.

Degree-eight homogeneity gives the radial phase factor exp(-it log a)
under positive scaling a. The phase lemma requires the field polynomial
to be nonzero, and the subsequent almost-everywhere theorems discharge
that hypothesis for the actual sphere and rotated endpoints. Lean's
total log at zero is therefore only a measurable extension on a null set
in the physical return theorem.

For two physical inputs with octavian norm n, the unnormalized nested
product is n times the composition of the two normalized rotations.
Consequently the clock's radial factor is exp(-it log n). In particular
it is not the factor obtained by using the stored integer vectors as
physical vectors; PhysicalLifts proves and uses the factor 1/12.

The return and collision applications require only the stated coordinate
operations and sphere measure. The algebra does not imply the uniform
oscillatory estimate, a classification of all collisions, exact shell
counts, or signed cancellation. Those claims remain separate obligations.
