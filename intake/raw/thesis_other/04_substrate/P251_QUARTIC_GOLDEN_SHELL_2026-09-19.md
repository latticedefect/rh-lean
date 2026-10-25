# The P=251 quartic golden shell and the fivefold obstruction

19 September 2026. This follows Tom Blackburn's golden-prime shell
construction. The finite checks and analysis here were developed with AI
assistance. They identify an exact local algebra and its scope; they do
not prove an all-level packet supplier or the Riemann hypothesis.

## Result

At outer golden level \(P=251\), the \(q=2\) golden factor
\(x^2+x-1\) occurs twice, so the golden space \(E\) is four-dimensional
over \(\mathbb Q\). The restriction \(A=T_3|_E\) has irreducible
characteristic polynomial

\[
f_3(x)=x^4+2x^3-2x^2-3x+1.
\]

Consequently \(\mathbb Q[A]\) is a totally real quartic field of
discriminant 725, and \(E\) is one-dimensional over that field. The
golden operator itself is

\[
T_2|_E=I-A-A^2.
\]

Every one of the 69 prime-power Hecke teeth \(n=q^e\le251\), as well
as the identity, restricts to a **unique rational polynomial of degree
less than four in \(A\)**. The 70 actual level-251 Brandt matrices
commute pairwise: 2,415 exact full-matrix commutators were checked. All
restricted operators preserve the positive reciprocal-Eichler metric.
The [new Sage source](sage/218_p251_quartic_shell_all_teeth.sage) and
[machine receipt](sage/_out/218_p251_quartic_shell_all_teeth.json)
record **437 passing checks**, exact restricted matrices, and the four
polynomial coefficients for every tooth.

## 1. The intrinsic shell is quartic

The first operators already show how the field works:

| Index | Action on \(E\) |
|---:|---|
| 1 | \(I\) |
| 2 | \(I-A-A^2\) |
| 3 | \(A\) |
| 5 | \(-3I-2A+2A^2+A^3\) |
| 7 | \(-I+A-A^2-A^3\) |
| 251 | \(-I\), the Fricke endpoint |

The rational commutant of \(A\) inside \(M_4(\mathbb Q)\) has dimension
four, exactly the dimension of \(\mathbb Q[A]\). The receipt verifies
this by a 16-variable commutator matrix. Since all restricted teeth
commute with \(A\), they lie in that field. This gives a common
**four-dimensional** shell without choosing a pairing of eigenlines.
The \(q=2\) operator generates its quadratic subfield
\(\mathbb Q(\sqrt5)\), explaining why the same golden quadratic
appears twice even though \(q=3\) resolves a degree-four spectrum.

The existing [real-packet receipt 354](../16_riemann_hypothesis/sage/354_p251_real_golden_packet_split.sage)
passes 73 checks and constructs two metric-normalized real two-plane
packets, using the sorted \(T_3\) eigenlines. Its JSON receipt is
[saved here](../16_riemann_hypothesis/sage/_out/354_p251_real_golden_packet_split.json).
Within each of the two \(T_2\) eigenvalues, \(T_3\) has two distinct real
eigenlines. A two-plane packet pairs one line from each \(T_2\) branch;
there are two possible pairings. Each is stable under every prime-power
tooth because each tooth is a polynomial in \(A=T_3|_E\). The 354
receipt checked six selected teeth directly; receipt 218 supplies the
missing finite all-tooth commutation check. Positive metric
orthogonality makes both pairings legitimate as real packets. The
arithmetic data here do not select one as canonical.

The field itself explains the unresolved place exchange. Its normal
closure has Galois group of order eight; the quartic field has only
two automorphisms, and both fix its quadratic
\(\mathbb Q(\sqrt5)\) subfield. Thus the golden conjugation exchanging
\(\varphi^{-1}\) and \(-\varphi\) is not an automorphism of this chosen
quartic field. Pairing the real lines across those places needs extra
data. This is the multiplicity issue retained in the current
[`GoldenPrimeWaveFamily`](../16_riemann_hypothesis/lean_rh_final/RHClose/InvoluteQToP.lean)
interface, not a failure of the finite Hecke operators to commute.

## 2. A precise limit on the fivefold E8 clock

The icosian mirror construction supplies a nontrivial order-five E8
automorphism \(R_5\) that commutes with the quadratic golden scalar
operator. At \(P=251\), suppose an action of this clock **preserves the
four-dimensional packet \(E\)** and **commutes with its full quartic
Hecke shell**. The operator \(A=T_3|_E\) has four distinct real
eigenlines. Commutation preserves each line, and a real scalar of
order dividing five can only be \(1\). Therefore

\[
\boxed{R_5|_E=I.}
\]

This is an exact conditional obstruction to a **nontrivial internal
fivefold clock on the single quartic packet while preserving and
commuting with every tooth**. It does not preclude a fivefold action
that moves among distinct packet embeddings in a larger carrier, nor
one that fails to commute with a physical interaction. Neither such
construction is supplied by the current finite data. The certificate
checks that the quartic field has signature \((4,0)\), discriminant
725, and exactly two roots of unity. If an induced clock action is
rational in the Brandt basis, the same conclusion follows from its
membership in \(\mathbb Q[A]\); the real-eigenline argument also covers
a real packet embedding without a rationality assumption.

## 3. What Hecke commutation is already proved

Mathematically, Hecke operators form a commutative algebra. In the Lean
project, [`HeckeTower.commute`](../16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean)
is a **field required of an abstract tower**. The imported FLT theorem
`QuaternionAlgebra.IsOrder.commute_classSetHeckeMatrix_of_subset_primeHeckeSet_of_coprime`
is kernel-checked for suitable coprime class-set Hecke matrices. The
current [proof-path audit](../16_riemann_hypothesis/lean_rh_final/RHClose/PROOF-PATH.md)
records the missing identification of those class-set matrices with
this repository's concrete Brandt shell matrices. Thus the abstract
law is available to a tower *once that interface is supplied*; it is
not yet a Lean certificate for all \(P=251\) Brandt entries.

Receipt 218 is a separate **finite concrete certificate**: it checks
commutation of all 70 actual Brandt matrices in its stated support,
not just their four-dimensional restrictions. It also checks every
restricted operator's metric self-adjointness and its expression in
\(\mathbb Q[A]\). This supplies the all-69 finite step needed to
extend receipt 354's real-packet invariance. It does not establish
commutation for every index at every outer golden prime.

## 4. Prior art and novelty boundary

The quartic field itself is already catalogued as
[LMFDB 4.4.725.1](https://www.lmfdb.org/NumberField/4.4.725.1), with
discriminant 725, four real embeddings, a \(D_4\) normal closure, and
intermediate \(\mathbb Q(\sqrt5)\). An exact Sage isomorphism check
matches the polynomial above to the database's normalized polynomial
\(x^4-x^3-3x^2+x+1\). Hecke commutativity and the
centralizer argument used above are standard algebraic facts. The
fivefold obstruction follows formally once the four simple real
\(T_3\)-eigenlines and the clock hypotheses are in place.

The contribution of this note is the **explicit, exact P=251
specialization**: the complete finite 70-tooth Brandt commutation
certificate, the common quartic polynomial action on the golden packet,
the two possible real pairings, and the resulting conditional clock
obstruction in this construction. A limited prior-art search has not
established whether this exact combination has appeared elsewhere; no
literature-first claim or global RH conclusion is made here.

## Reproduce

From the repository root:

```sh
DOT_SAGE=/private/tmp/e8_h4_sage sage -python thesis_final/04_substrate/sage/218_p251_quartic_shell_all_teeth.sage
```

The receipt includes hashes of the existing 354 source, the complete
finite \(P,Q\) shell sweep, and the governing Lean proof-path source.
