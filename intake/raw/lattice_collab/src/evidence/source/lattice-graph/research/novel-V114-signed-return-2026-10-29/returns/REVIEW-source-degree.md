# Independent review of the first actual source degree

2026-10-29. Reviewed `../source/SOURCE_DEGREE32.md`, both exact shell replay
programs and their saved data, and the Jacobi/norm certificates. This is an
independent review of the paper reduction, not a formalization of that
reduction in Lean. I did not repeat the already independently replayed full
path enumerations; I inspected their integer scaling and algorithms and
independently recomputed the small rational constants below.

The projection coefficient is correct. For beta(1,3) probability measure,
Rodrigues integration yields squared norm 3/(2n+3) and logarithmic moment
3(-1)^(n+1)/(n(n+3)). Multiplication by −1/8 gives the displayed coefficient.
At n=16 it is 35/2432, and multiplication by binom(34,16) gives
2029964475/64. Independent exact rational summation of the saved polynomial
verified all 16 vanishing lower moments, square norm 3/35, and log moment
−3/304. The boundary orders in the Rodrigues integration suffice even
against log u. The invariant Jacobi line and spherical Laplace formula
identify the resulting degree32 projection.

The harmonic argument is sound conditional on the cited V110 universal
low-degree commutator theorem: T_n vanishes for every n<16, including all
powers omitted from the diagnostic modular replay. A rank-two projector
has Delta ||Pv||^(2n)=4n²||Pv||^(2n−2), so T16 has zero Euclidean trace.
Applying the commutator to the Jacobi projection kills every lower power;
thus W32=(2029964475/64)T16 on the sphere. Finite diagnostic zeros alone
would not suffice, and the paper correctly does not use them that way.

The raw-to-unit denominator is 17280^16. The final integer vector is scaled
by12, its physical octavian norm is30, and a field squared modulus is four
times its corresponding spherical plane projection. Therefore
U_j=|sigma_j(v_integer)|²/(144*30*4), with denominator17280. The two shell
probability factors contribute 2160*6720 once. Both replay implementations
preserve every path and use the same ordering sign. Their fixed-width
integer operations stay well below signed64 overflow: coordinate products
are bounded by the recorded norm, and every field square is reduced modulo
its stated modulus before the next squaring. The second replay uses actual
split embeddings and does not import the first calculation.

CRT gives residue −7583787553 modulo65539162721. Its least absolute
representative has absolute value7583787553, a rigorous lower bound for
any integer with those residues. The harmonic dimension5085465 and the
probability-sphere evaluation bound |h(y0)|²≤d32||h||² give the stated
strict norm lower bound. This is a tiny nonzero certificate, not a useful
uniform bound for signed prime sums.

The first Laguerre term is also correctly normalized. All lower powers
cancel, so the n16 polynomial is T16(G)/16!. With Gaussian coordinate
variance1/2, ||G||² has Gamma(4,1) law; hence its squared radial factor is
(4)_32. Dividing by64*16² and by beta² gives
(4)_16²/(4)_32=19/79606450. The angular degree32 mass and the Gaussian
Laguerre term are different decompositions, and the stated fraction
correctly relates them.

For the sector conclusion, C commutes with the finite group G and vanishes
on H32^G, hence P_G C Pi32(phi)=0. Clock-stabilizer invariance here means
H_fin, the stabilizer inside that finite group/projective group. It must
not be read as invariance under the generally infinite H_all of
`WORD_STATE.md`; no commutation with that larger group was proved.
This notation clarification was sent to the author. Subject to it,
all reviewed claims pass at their explicitly stated paper/certificate scope.
