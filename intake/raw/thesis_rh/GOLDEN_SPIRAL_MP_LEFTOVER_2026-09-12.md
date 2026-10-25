# Golden conjugation, the Myers–Perry leftover sector, and the reciprocal coefficients

12 September 2026. Tom Blackburn's proposed connection; derivation and exact
computational checks prepared with AI assistance.

**Result.** The proposed fractions have a precise angular-momentum projector
interpretation in even spacetime dimension. The golden square-root cancellation
is universal in the golden quadratic algebra. At Brandt level 167 the further
identification of its conjugate with the actual Hecke-3 restriction holds:
`T3 = -I - T2`. These statements must be kept distinct.
Identifying their projectors, traces, or physical states with one another is a
further step, not a consequence of matching the fractions.

The same calculation exposes the relevant choice for the RH investigation:
equal-weight addition of the two golden Laplacians is exactly scalar, whereas
retaining their separate coordinates preserves a nonconstant spectrum.

## 1. What is left over in Myers–Perry

In the center-of-mass frame the angular-momentum tensor has no time components.
Its spatial part is real antisymmetric and has one two-dimensional block per
independent spin. For even spacetime dimension `d = 2N + 2`, there are `N`
rotation planes and one unpaired spatial direction. Together with time, this
leaves two directions outside those rotation planes. For odd `d = 2N + 1`,
only time is left. This is the decomposition in
[Myers, section 2, equations (4)–(10)](https://arxiv.org/html/1111.1903v1).

Use the rest-frame linear angular-momentum endomorphism, with time extended
by zero. In the equal nonzero spin case write

\[
\mathsf A=\operatorname{diag}(aJ,\ldots,aJ,0_r),\qquad
J=\begin{pmatrix}0&1\\-1&0\end{pmatrix},\quad a\ne0,
\]

where `r = 2` in even dimension and `r = 1` in odd dimension. Then

\[
\boxed{P_{\rm left}=I+\mathsf A^2/a^2
       =\operatorname{diag}(0_{2N},I_r).}
\]

Thus `P_left^2=P_left`, `A P_left=0`, and its rank and trace are `r`.
This projector is a polynomial in the endomorphism, so conjugating the
endomorphism conjugates the projector. The derivation is not dependent on a
particular displayed basis.

For even dimension the normalized matrix trace is therefore

\[
\boxed{\frac{\operatorname{tr}P_{\rm left}}d
      =\frac2d=\frac1{N+1}.}
\]

| Spacetime dimension | Rotation planes | Leftover rank | Normalized trace |
|---:|---:|---:|---:|
| 4 | 1 | 2 | 1/2 |
| 8 | 3 | 2 | 1/4 |
| 16 | 7 | 2 | 1/8 |
| 24 | 11 | 2 | 1/12 |
| 32 | 15 | 2 | 1/16 |

This sharpens the arithmetic assignment in Chapter 4 at lines 7735–7758 and
receipt `04_substrate/sage/15_elser_sloane_rotation_brandt_spectrum.sage`.
The normalized trace is an exact dimension fraction. Interpreting it as a
probability uses a specified positive state, for example the tracial state
`I/d` on an auxiliary Euclidean Hilbert space. It does not follow that it is
an entropy coefficient, a coupling, or a Pólya variance coefficient. In
particular, a Lorentzian metric is not itself a positive probability state.

The two leftover directions here are time and the unpaired Cartesian spatial
direction, not two extra radial coordinates. This is an asymptotic/rest-frame
angular-momentum decomposition, not a product decomposition of the curved
black-hole metric. It does not select the thesis's `[111]` direction.

For unequal nonzero spins, the kernel projector still has rank `r`, although
the displayed degree-two polynomial must be replaced by the zero-eigenspace
projector of `-A^2`. Vanishing spin parameters enlarge the kernel. In odd
dimension the normalized trace is `1/d`, so the even-dimensional sequence
does not continue unchanged.

There is also an exact involution
`R_left = 2 P_left - I`, with a two-dimensional positive eigenspace in even
dimension. This identifies an involution associated with the decomposition;
it does not establish a physical time-reversal law.

## 2. Where the golden square root cancels

**Clarification after Tom's correction.** Receipt 334 defines golden primes
arithmetically as primes inert in `Q(sqrt(5))` (odd primes `p=2,3 mod 5`).
The eight-level matrix test below instead selected levels carrying the exact
T2 factor `x^2+x-1`; it includes split-prime controls. It is not a census of
all inert golden primes. Neither the universal golden conjugation nor its
square-root cancellation is special to level 167.

Here is the all-prime mechanism. If `x^2-x-1` is irreducible over `F_p`, its
two roots in `F_(p^2)` are `phi` and `1-phi`. Frobenius preserves the
polynomial, but cannot fix `phi`, since the fixed field is `F_p`. Therefore

\[
\boxed{\phi^p=1-\phi=-\phi^{-1},\qquad \phi^{p+1}=-1.}
\]

This is an all-inert-prime proof, not an extrapolation from the eight levels.
It includes `p=2` via irreducibility without dividing by 2. The ramified
prime 5 is excluded. Receipt 318 already uses this Frobenius mechanism.
It does not assert that the separate operator `T3` equals Frobenius.

The golden roots of `x^2+x-1` are

\[
a=\frac{-1+\sqrt5}{2},\qquad b=\frac{-1-\sqrt5}{2}.
\]

Galois conjugation exchanges them. Exactly,

\[
a+b=-1,\qquad ab=-1,\qquad a^2+b^2=3.
\]

In every represented golden algebra `Q[B]` with `B^2+B=I`, conjugation
sends `B` to `-I-B`; applying it twice returns `B`. Thus the companion
operator `B_conj=-I-B` exists on every such block, and
`(3I-B)+(4I-B_conj)=8I` holds there universally. What varies with the
level is whether the actual `T3` realizes that companion. Likewise the
fixed-q=2 orbit-trace coefficient is `1/8` for every two-dimensional copy
of `x^2+x-1`, exactly as `GoldenOrbitFamily.orbitTraceCosSq_eq_eighth`
states. The inert-prime criterion alone is not an assertion that every
Brandt module contains that particular T2 factor.

The irrational parts cancel in the trace. They do not justify replacing the
trace of a square by the square of a trace:

\[
\boxed{(a+b)^2=(a^2+b^2)+2ab=3-2=1.}
\]

That cross term is precisely what distinguishes the orbit-trace coefficient
`(a+b)^2/(4q)` from the sum of the two individual squared Satake cosines
`(a^2+b^2)/(4q)`.

The cancellation also persists along golden powers. Put
`p_m=a^m+b^m`. The quadratic relation gives

\[
p_0=2,\quad p_1=-1,\quad p_{m+2}=p_m-p_{m+1},\quad
p_m=(-1)^m L_m,
\]

where `L_0=2`, `L_1=1`, and `L_{m+2}=L_{m+1}+L_m` are the Lucas numbers.
In particular, since `a=phi^{-1}` and `b=-phi`,

\[
\varphi^{2m}+\varphi^{-2m}=L_{2m}.
\]

This is a precise reciprocal-growth/golden-spiral cancellation. It is the
existing Vieta/Lucas mechanism, not a derivation of spacetime evolution.
The reusable formal algebra is
`ClassicalRH/WickFunctionalEquation.lean:53` and the indexed phase interface
is `RHClose/GoldenEighth.lean`. Only the named algebraic declarations are used;
older narrative claims about a global RH proof are not inputs.

## 3. An actual operator realization at level 167

Restrict the genuine Brandt matrices to `ker(B2^2+B2-I)` using one common
rational basis. The exact matrices in the new receipt are

\[
B=T_2|_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\qquad
C=T_3|_g=\begin{pmatrix}-1&1\\1&0\end{pmatrix}=-I-B.
\]

This verifies the Galois swap already described in Chapter 5 §5.3.6b and
receipts 06b and 29. Since `B^2+B=I`, their centered parts obey

\[
H_2=\frac{2B+I}{\sqrt5},\quad H_3=\frac{2C+I}{\sqrt5}=-H_2,
\qquad H_2^2=H_3^2=I.
\]

Consequently both traces are `-1`, and their orbit-trace coefficients are

\[
c_2=\frac18,\qquad c_3=\frac1{12}.
\]

This is stronger than coincident fractions: the two operators are exactly
Galois-conjugate on the same sector. It is not an assertion that the
Atkin–Lehner matrix performs that conjugation; at level 167 its restriction
to this sector is the central operator `-I`.

There is an immediate consequence for energies. With the unweighted good-prime
Laplacians `L2=3I-B`, `L3=4I-C`,

\[
\boxed{L_2+L_3=8I,\qquad L_2L_3=14I-B.}
\]

Equal-weight summation on the same vector cancels the entire golden
anisotropy. With arbitrary weights,

\[
w_2L_2+w_3L_3=(3w_2+5w_3)I+(w_3-w_2)B.
\]

The trial reciprocal weights give
`L2/8+L3/12=(19I-B)/24`, which is not scalar. Those trial weights are not
the existing literal von Mangoldt weights `log(q)/sqrt(q)`.

Retaining the blocks separately gives

\[
\operatorname{spec}(L_2\oplus L_3)
=\left\{\frac{7\pm\sqrt5}{2},\frac{9\pm\sqrt5}{2}\right\}.
\]

Let `S(u,v)=(v,u)`. Then `S^2=I` and, for `D=L2 direct_sum L3`,
`S(D-4I)S=-(D-4I)`. This is an exact spectral symmetry around 4 on the
doubled carrier. It explains why retaining separate coordinates can preserve
variation that is lost on the diagonal `(v,v)`. Sol's existing
`GOLDEN_TOOTH_RESOLVED_CARRIER_2026-09-12.md` already develops that broader
architecture; this two-block identity is a concrete local example.

## 4. Controls: the trace, dimension, and Euler factor are different objects

At level 167 the same sector gives the following exact values:

| Hecke prime q | Orbit trace | trace²/(4q) | 2/coefficient |
|---:|---:|---:|---:|
| 2 | -1 | 1/8 | 16 |
| 3 | -1 | 1/12 | 24 |
| 5 | -2 | 1/5 | 10 |
| 7 | -5 | 25/28 | 56/25 |

Thus equating the MP fraction `2/d` with the actual orbit-trace coefficient
gives `d=8q/trace²`, not universally `d=8q`. The latter requires trace²=1.
In particular, the q=5 and q=7 data reject a naive continuation of the
dimension/prime identification. They do not reject a separately constructed
map involving other operators or normalizations.

Nor is `trace²/(4q)` always a squared real angle across levels. At level 199,
the q=3 block is `2I`, so its orbit-trace quotient is `4/3`, although each
individual eigenvalue gives `1/3`. Calling the quotient a phase requires
checking its range and retaining its orbit-trace meaning.

For a two-dimensional block with trace `t` and determinant `s`, the actual
product of local factors over its two eigenvalues is

\[
\boxed{\det(I-uB_q+qu^2I)
 =1-tu+(2q+s)u^2-qtu^3+q^2u^4.}
\]

For the golden q=2 and q=3 blocks this becomes, respectively,
`1+u+3u²+2u³+4u⁴` and `1+u+5u²+3u³+9u⁴`.
Replacing the block by its trace would instead give the auxiliary quadratic
`1+u+qu²`; it discards the determinant and cross terms. A Riemann connection
must retain the true factors. The new receipt checks them exactly.

The identification of the conjugate with the actual q=3 operator varies
with the Brandt level. On the full T2-golden
kernel, `T3=-I-T2` holds at 167 but not at the other tested levels
23, 67, 107, 191, 199, 251, 383. The q=3 trace quotients for their
two-dimensional kernels are respectively `0, 1/12, 3/4, 1/3, 4/3, 3/4`
when 167 and the four-dimensional kernel at 251 are omitted. The full
four-dimensional kernel at 251 is tested as a matrix; its aggregate trace
is deliberately not presented as a single two-dimensional orbit trace.

## 5. What this supplies for the ongoing derivation

There are now two explicit objects to compare: the MP kernel projector
`P_left` and the golden involutions/projectors from `H2` and `H3`.
The rank-two MP projector alone cannot generate the golden dynamics.
Indeed `A P_left=0` implies, for every polynomial f,

\[
P_{\rm left}f(\mathsf A)P_{\rm left}=f(0)P_{\rm left}.
\]

Any functional calculus of the angular-momentum operator alone is scalar
on that sector. An identification with a nonconstant golden operator
therefore needs another operator, such as an independently derived geometric
coupling or Dirac action. Equal ranks or normalized traces do not supply it.

The existing theta bridge is also relevant and should not be reconstructed:
`RHClose/ThetaBridge.lean` identifies the sphere-packing theta function with
the Pólya-side Jacobi theta, and its last section records the 8/16/24
theta/weight relations. It does not identify Hecke prime q with dimension d.

The constructive next target is an explicit map preserving the chosen
inner product and the separate operators, followed by their polarized energy
comparison. A scalar trace match is a useful necessary datum for that map,
but cannot replace its action on vectors or the two all-window RH limits.

## Verification

[Sage source](sage/golden_two_three_dimension_chase_2026_09_12.sage) and
[receipt](sage/_out/golden_two_three_dimension_chase_2026_09_12.json) use exact
rational matrices and polynomials, with source SHA-256. **371 checks passed.** The checks cover
eight listed Brandt levels, eight good Hecke primes per level, the block
identities, twelve golden power traces, and even/odd angular-momentum
projectors. The MP projector tests use unit nonzero spins; the arbitrary
equal-spin formula follows by the displayed scaling calculation.

These are exact finite checks and explicit hand derivations, not new Lean
certificates or an all-level theorem. Canonical chapter files and Sol's
active Lean files are unchanged.
