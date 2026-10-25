# Section 7 — projection, triality and the Lorentzian extension

**2026-09-08.** This pass revises only section 7 of the letter. It compares the
whole previous section with original §§5b, 6 and 6b, then follows the relevant
canonical Chapter 4 and Chapter 8 passages and their receipts. The thesis
chapters and original letter are not edited in this pass.

## Restored explanation

- The commuting-pair fold, its two quartics, their Coxeter traces and exponent sets.
- The explicit Weyl-group map from one folded four-plane to the thesis projection
  plane. This is stronger than the original prose's obsolete “conjugacy not checked.”
- The Lucas trace identity and the split/inert interpretation of the prime exponents.
- The change from Euclidean to Lorentzian Coxeter geometry, not merely the numerical
  proximity of the golden and Salem units.
- The Albert algebra, the actual triality construction and the stabilizer/tangent-space
  explanation behind Boyle's generation proposal.
- The null Weyl vector and the icosian base-change distinction, with a return to the
  concrete first-rung geometric and representation questions.

## Targeted checks rerun

The mathematical blocks before the PSLQ block of
[04_coxeter_fold_e8_h4_e10.sage](04_coxeter_fold_e8_h4_e10.sage) were executed through
Sage's preparser in Python mode, with a temporary DOT_SAGE. Additional assertions
checked the reported identities and the existing reflection witness directly;
the bounded word search and PSLQ were not rerun.

Passed:

1. Thirty-five commuting perfect matchings, exactly one satisfying the tested
   H4 Coxeter relations.
2. Folded Coxeter polynomial Phi_30 and its two quartic factors.
3. The reflection witness is orthogonal with determinant minus one and maps
   the q-minus kernel to the thesis projection matrix's row space.
4. The irreducible degree-ten Lehmer polynomial and its palindromic reduction.
5. Golden signed Lucas identities for powers one through eight.
6. Both exponent sums equal sixty; the prime exponents have the asserted
   quadratic splitting signs.
7. Triality dimension counts: 2 + 28 + 3 times 16 = 78, and
   28 + 28 + 3 times 64 = 248.

The existing witness is the ordered product of reflections in these roots:

~~~
(1,0,0,0,0,1,0,0)
(0,0,0,0,0,1,1,0)
(0,0,0,0,0,-1,1,0)
~~~

Notebook [136](136_icosian_basechange_167.sage) was read in full and checked
against its [saved 81-check output](_out/136_icosian_basechange_167.txt).
Its algebra-isomorphism, distinct-order and changed-valency results are retained;
those 81 assertions were not rerun during this editorial pass.

## Corrections and scope

- Uniqueness concerns the specified commuting-pair fold, not every H4 embedding.
- Plane conjugacy does not identify acceptance windows, dynamics or particle states.
- The degree-ten Salem unit cannot equal the cube root of the golden ratio:
  that cube root has degree at most six. A failed bounded PSLQ search is not a
  proof of algebraic independence; both numbers are algebraic.
- The E6 triality decomposition includes the two one-dimensional abelian terms.
  The abbreviated original expression without them has dimension 76, not 78.
- Colour-axis permutation, the centre of SU(3), and outer Spin(8) triality are
  distinct operations. Their relation requires a representation and bracket map.
- Ordinary rotation operators are associative even when they do not commute.
  The original frame-dragging argument does not establish octonionic
  non-associativity.
- A failed order-one test does not establish membership in the classified
  Pati–Salam spectral geometries without the other hypotheses.
- The full branching staircase, root-count identifications and speculative
  cascade interpretations remain available in the original; they were not
  copied into the letter as already established physical mechanisms.

## Primary-source checks

- [Boyle–Mygdalas, spacetime quasicrystals](https://arxiv.org/html/2601.07769v1):
  four invariant Lorentzian splittings in §IV.4.2 and the conditional volume
  seesaw in §V.1.3.
- [Farnsworth–Boyle](https://arxiv.org/abs/1303.1782):
  the octonionic spectral-action example and its fermion representation.
- [Boyle, Jordan algebra and triality](https://arxiv.org/html/2006.16265v2#S4):
  equations (18)–(19), including both abelian directions and the
  stabilizer/tangent-space interpretation.
- [Chamseddine–Connes–van Suijlekom](https://arxiv.org/abs/1304.8050):
  the classification context for relaxing the first-order condition.

These checks are local to the section. They do not constitute a new microscopic
derivation, a complete audit of the cited chapters, or a rerun of the whole thesis.
