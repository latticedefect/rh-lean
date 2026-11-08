# Next bounded target: semilinear coverage of actual profile symmetries

Start only after the V149 release passes independent review. Restore one
nonauthor coordinator and reuse the source-matched recovery checkpoint.

V149 now supplies the exact linked quadratic signs for every rational
physical isometry preserving the entire actual profile. Formalize the next
recovered paper step: every such rational map T has the form

    T(y)=fieldMul(a,galoisMap(e,d,k,y)),
    fieldMul(a,fieldConj(a))=1,

for a rational eight-coordinate multiplier a and three fixed Boolean signs
e,d,k, with equality on every real input after coefficient extension. Use the
original ClockAlgebra field product and conjugation, physical q and PB basis;
the third Galois sign k concerns the imaginary coordinate block. It is
different from the already linked cm6 sign e*d.

The exact eight coordinate sign maps are in V146 `NegativeCore.galoisMap`.
Read V114 `collisions/COLLISIONS.md` §§1–2 and V133
`discovery/DISCOVERY.md` §1, then search later Lean files for suppliers before
writing the bounded task. Do not assume a field identification or semilinear
representation as a premise. One candidate proof is to polarize V149's
quadratic identities, derive the action on the two real generators, and
classify the remaining two-dimensional norm-preserving action. Any missing
commutation, irreducibility or coordinate-field supplier must be proved.

After semilinear classification, separately specialize the actual collision
operator T=(L_j L_i/n) A_b with literal factor order, n=q(i)=q(j)>0 and the
original q-normalization. Reuse V133–V148 admission/factorization laws only
where their hypotheses are supplied. Do not repeat their proofs or run a new
lattice mesh, coefficient fit or shell scan by default.

Arbitrary-outer coverage, original-lattice/prescribed-shell intersections,
full signed-source multiplicities and original weights remain separate.
Uniform transfer, the independent signed every-height bound and the exact
growing-height RH implication remain open. This document launches no job.
