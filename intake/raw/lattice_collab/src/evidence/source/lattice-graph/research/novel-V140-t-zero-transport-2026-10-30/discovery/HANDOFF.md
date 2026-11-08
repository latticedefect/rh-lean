# V140 discovery handoff: exact Lean targets

Status: `paper_argument` plus replayed `exact_external`; independent review
pending. `DISCOVERY.md` is the proof record, `CERTIFICATE.json` the exact
symbolic and four-case evidence. No successor or background process is live.

1. **Primitive input parity theorem, all real X,Y.** Define
   P0=(A/3)e3+(C−2A/3)e6 and Q0=B e0+D e7 for coprime integer pairs
   (A,C),(B,D). Prove membership of XP0+YQ0 in the original octB/12 lattice
   iff either X,Y are integers, or both are half-odd integers and
   A≡D,C≡B modulo 2. Reuse root's literal four-coordinate slice. Prove
   the identical theorem with D replaced by −D for the output direction.

2. **Rational unit parity theorem.** Set F=2A²−4AC+3C² and G=B²+6D².
   Under N≠0,d>0,gcd(N,d)=1,Fd²=GN², prove N,d odd and the exact dichotomy:
   (C,B even and A,D odd) or (C,B,A odd and D even). Thus glue iff F even.
   Prove F,G>0; F/G have 2-adic order 0 or 1 by elementary modulo4, with
   the odd case resolved modulo8. No exhaustive parameter enumeration is
   necessary. The half-lcm must not be assumed integral or minimal.

3. **Complete signed primitive pair-return mesh.** For c real, c²FG=1,
   r=N/d=cF, and nonzero i, use the separate complete t0 plane theorem:
   `(∀v, q(i)⁻¹ • star j (star i v) = c • star P0 (star Q0 v))` iff
   `∃X Y, i=XP0+YQ0 ∧ j=(Y/r)P0+(rX)octConj(Q0)`.
   Add original-lattice membership of both vectors and conclude exactly
   the two meshes (12),(13) in DISCOVERY, with unique signed m,n. The
   unglued mesh is `(X,Y)=(dm,Nn)`; the glued one is
   `(X,Y)=(d(m+n)/2,N(m−n)/2)`. The output has a plus sign and conjugated
   Q0; copying the s0 negative-swap formula would be wrong.

4. **Norm/minimum endpoint.** Reuse V139's arithmetic argument from
   coprime square balance to F=hN²,G=hd²,C0=lcm(F,G)=Fd². Prove
   H=C0 if F odd, H=C0/2 if F even is a positive odd integer, and both
   norms are H(m²+n²). Prove the positive minimum is attained, bounds
   every nonzero original-lattice return, and is intrinsic to the operator.
   Joint original-coordinate primitivity iff gcd(m,n)=1 and the index
   d|N| are optional separate paper refinements, not prerequisites.

5. **Full rational actual admission.** Discharge the primitive hypotheses
   from arbitrary rational rank-one t0 factors by
   alpha=gcd_Q(3p0,2p0+p1), beta=gcd_Q(q0,q1), P0=P/alpha,Q0=Q/beta,
   r=(s alpha beta/2)F. Rational content and the full V138 kernel-unit
   factorization must be conclusions, not omitted premises. Cover all four
   pivots, zero labels and negative rational rescaling. Outer u,w can be
   half-integral; no integer-only replacement is authorized.

The determinant obstruction (3) is only for rational linear similarities
of the entire four-coordinate carriers. It does not eliminate other
transports. It need not delay the constructive t0 arithmetic endpoint.

Useful exact regression: b=e0+(e1+e5)/2, a=(e1+e5)/2, P0=e3,Q0=e7,
F=G=6,N=d=1. Its exact minimum is 3 at i=(e3+e7)/2,j=(e3−e7)/2;
the saved norm6 pair is valid but not minimal. All-four-pivot regression
has (A,C,B,D)=(-3,2,12,-5), (F,G,N,d)=(54,294,3,7), H=1323.

Replay commands, from project root:

```
python3 -B lattice-graph/research/novel-V140-t-zero-transport-2026-10-30/discovery/certify.py --check
python3 -B lattice-graph/research/novel-V140-t-zero-transport-2026-10-30/discovery/check_manifest.py
```

All current claims retain separate evidence levels. The three RH duties,
full profile converse and complete original-weight coverage remain open.
