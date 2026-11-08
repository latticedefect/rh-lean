# V109 associator continuation: a decisive descent obstruction

Date: 2026-10-29. Status: **proved on paper / exact rational counterexamples**.
This is a negative result about the proposed invariant, not a novelty claim or
an implication for RH.

## Question and kill criterion

For nonzero octavian lifts of rational prime norms, put

\[
 L=(x\star y)\star z,\qquad R=x\star(y\star z),\qquad
 A=L\star R^{-1}.
\]

Does this element, or its norm-and-trace conjugacy data, depend only on the
three rational prime norms? Does it at least descend to the three projective
null-point classes of V107? Restricting all inputs to field-energy-free lifts
is included in both questions.

**Kill:** two triples with the same proposed data but different traces. This
criterion is met even with all inputs energy-free and the same three V107
classes. Stop this direct descent route; no broad triple sweep is needed.

## Conventions and an elementary identity

The rational basis is
\((1,\sqrt2,\sqrt3,\sqrt6,i,i\sqrt2,i\sqrt3,i\sqrt6)\), with the V103
octonion multiplication table. Its quadratic norm is
\(N(x)=\sum_d |d|x_d^2\).

Two different involutions must be kept separate:

- Field conjugation \(c_K\) negates just the four coordinates containing \(i\).
- Octonion conjugation \(c_O\) negates all seven nonconstant coordinates.

Energy-free means \(x\,c_K(x)=N(x)\) using **field** multiplication.
The inverse in \(A\) is \(R^{-1}=c_O(R)/N(R)\), using **octonion** multiplication.
In particular \(A\) belongs to the norm-one rational octonion loop; it need not
be an integral octavian unit.

Let \(P=N(x)N(y)N(z)\) and \(D=L-R\). Composition and polarization give

\[
 \boxed{N(A)=1,\qquad
 \operatorname{Re}A=1-\frac{N(D)}{2P},\qquad
 \operatorname{tr}A=2-\frac{N(D)}P.}
\]

Indeed, \(N(L)=N(R)=P\),
\(\operatorname{Re}(L\star c_O(R))=\langle L,R\rangle\), and
\(N(L-R)=2P-2\langle L,R\rangle\). The two-generated subalgebra of \(L,R\)
is associative, so \(A\star R=L\). Every nonzero real rescaling of any one
input cancels from \(A\). The additive associator is alternating, so the
trace is symmetric under permutation of the three inputs. These observations
already distinguish a geometric associativity defect from a scalar sign.

The element satisfies \(A^2-\operatorname{tr}(A)A+1=0\). Its trace is invariant
under octonion automorphisms and under conjugations \(a\mapsto u a u^{-1}\)
(the latter expression is unambiguous by two-generated associativity).
Different traces therefore cannot be repaired merely by passing to these
conjugacy orbits.

## Counterexamples with energy-free lifts of norms 2, 3, 5

First fix

\[
 x=\sqrt2,\qquad y=1+i\sqrt2,\qquad z_0=1+2i.
\]

All three are energy-free, with norms \((2,3,5)\). They lie in the same
quaternion subalgebra \(\langle1,\sqrt2,i,i\sqrt2\rangle\), so \(A=1\).
Keeping \(x,y\), replace \(z_0\) by \(z_1=\sqrt2+i\sqrt3\), also energy-free
of norm 5. Exact multiplication gives

\[
 L-R=4\sqrt3,\quad N(L-R)=48,\quad
 A=\frac15-\frac4{15}\sqrt3+\frac25 i\sqrt2-\frac4{15}i\sqrt6.
\]

Hence \(\operatorname{Re}A=1/5\), not 1. Norms alone do not determine the
element or its trace, even on the energy-free subset.

The stronger class-preserving example keeps \(y,z_0\) fixed and replaces
\(x\) by

\[
 x'=\frac{2\sqrt3+i\sqrt6}{3}.
\]

It is in the octavian order \(O\), has \(N(x')=2\), and
\(x'c_K(x')=(12+6)/9=2\). Moreover \(x'-x\in2O\): in the V103 row basis
\(PB/12\), the coordinates of \((x'-x)/2\) are

\[
 (0,-2,2,11,-1,-45,-28,-26)\in\mathbb Z^8.
\]

Thus \(x,x'\) have the same nonzero vector in \(O/2O\), not merely the same
projective line. Their common normalized null-point coordinates are
\((0,0,0,0,0,0,0,1)\). The other two lifts and classes are unchanged.
Nevertheless, for \((x',y,z_0)\),

\[
 \begin{aligned}
 L&=-2\sqrt6+i\sqrt6,\\
 R&=\frac23\sqrt6+\frac83i\sqrt3+i\sqrt6,\\
 L-R&=-\frac83\sqrt6-\frac83 i\sqrt3,\qquad N(L-R)=64,\\
 A&=-\frac1{15}+\frac4{15}\sqrt2-\frac8{15}i+\frac8{15}i\sqrt2.
 \end{aligned}
\]

The real part changes from 1 to \(-1/15\), and the trace from 2 to
\(-2/15\). Even the sign of this trace changes within the same three classes.
These are exact equalities, not a tolerance-based numerical observation.

## Reproduction and bounds

Run from `lattice-graph`:

```sh
python3 research/novel-V109-continuation-2026-10-29/associator_exact.py
```

The script uses Python's standard-library `Fraction`, checks its multiplication
table against the V103 source, verifies order membership through exact matrix
inversion, and verifies the stated norms, field-energy-free conditions,
associators, trace identity, quadratic relation, and six orderings of the two
hand-chosen triples. It writes `associator_results.json`, including source
hashes and full coordinates.

The only search is the single fiber of the fixed norm-2 null point inside the
48 cached energy-free norm-2 lifts. That fiber has 8 entries and real parts
\(\{-1/15,1\}\) for the fixed \(y,z_0\). This bounded fiber check tests the
stated class-descent claim; it is not a sweep over primes or parameters.
Completeness of the cached shell is unnecessary for the counterexample.

## Novelty gate and scope

The multiplicative associator is prior art: Sangwine's
[Octonion associators (2015), Theorem 1](https://arxiv.org/abs/1509.07718)
uses a right correction \(L^{-1}R\); ours is the left correction in the
reverse direction. Alternativity and the additive associator are standard;
see [Baez, The Octonions, §1.1](https://math.ucr.edu/home/baez/octonions/node2.html).
The homogeneous \((\mathbb Z/2)^3\) cocycle is also prior art, in
[Albuquerque–Majid (1998)](https://arxiv.org/abs/math/9802116), already used in
V102. This continuation records a project-specific obstruction, not a newly
discovered associator.

The local corpus was searched read-only with `research_search` for
`octonion associator`. It retrieved Fano/associator assertions but no evidence
establishing this descent. A representative definition is source 4333,
bytes [7210,7712), SHA-256
`fe2bd4618a48f5815d391ec5552b881d592d5337bd9741f816b89d240382503c`.
Core graph checksum:
`3d6dee6c3c03f40f592580a73db55a80119b2abe371ff95f24d8700a9337f9e2`;
semantic checksum:
`c6ca5a9afe8751d0b5aea48d901c386f94d3093a625f6918553b9f3b3e739490`.
Retrieval is provenance, not mathematical certification.

**Refuted:** direct descent of this loop associator, its trace, or its
trace-preserving conjugacy class to rational prime norms or the V107
projective null-point classes, even for energy-free lifts.

**Not established:** impossibility of every arithmetic three-prime invariant.
A different quotient, specified lift selection, local conditions, or new
arithmetic data would be a genuinely different question requiring its own
definition and invariance proof. In particular this calculation makes no
claim about a general Rédei symbol, which comes with separate arithmetic
hypotheses. No new analytic constraint on prime clocks or RH follows.
