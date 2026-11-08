# V136: orientation controls exact lattice return

The new law determines how denominator cancellation is distributed between
opposite circle orientations in the full four-coordinate family. It is an
identity on the original half-integral coordinate basis, not a fitted pattern.

Write the balanced outer factor as
`b=(s,A/2,0,0,t,B−A/2,0,0)` with integer coordinates and
`2(s²+t²)=A²+(2B−A)²`. For every primitive signed circle
`P²+Q²=D²`, `gcd(P,Q)=1`, define

    K±=(P±Q)A ∓ 2QB,   H±=±QA+(P∓Q)B,
    c±=gcd(K±,H±),     g=gcd(A,B),
    N0=A²−2AB+2B².

The universal conservation identities are

    gcd(c+,c−)=g,
    c+·c−=gcd(D²g²,N0).

They include every integer A,B, nonprimitive pairs, zero coordinates and the
all-zero pair. No balance premise is needed for these two identities. For
primitive coordinates, the contents are coprime and each divides D². Thus no
denominator prime is allocated to both opposite orientations; the joint
content is fixed by the norm and denominator. Different primes may select
different orientations. Circle labels are distinct from external history signs.

The actual return content is `G=gcd(Ds,Dt,K,H)`, retaining the unrotated
coordinate constraints. `FullReturn.lean` proves both literal V135 factors lie
in the original physical lattice iff `(λ/D)G` and `(μ/D)G` are integers, for
all real parameters and D nonzero. For G nonzero this is exactly
`λ,μ∈(D/G)ℤ`. Balance makes G=0 equivalent to the all-zero outer factor, so
nonzero actual factors supply the mesh premise. The exact norm on the mesh is
`(s²+t²)(D/G)²(m²+n²)`. Existing V135 theorems supply the ordered operator,
profile and equal output norm at their stated hypotheses.

For every natural divisor p of D and every exponent e, the new Lean theorem
also proves

    p^e | G  iff  p^e | Ds, Dt, H, D²B.

This is the exact saturation condition, including all prime powers. No term
is dropped, and half-integral parity remains in the A,B basis. Generic
single-congruence and conjugate-intersection laws retain their explicit
coprimality hypotheses; the primitive-circle supplier discharges those
hypotheses at denominator primes.

## Evidence boundary

The author build is clean: pinned offline Lean 4.28.0, default limits, four
modules, 32 public + 23 generated mathematical constants, 29 named upstream suppliers,
84 distinct transitive axiom audits, only propext/Classical.choice/Quot.sound.
Independent [review](review/REVIEW.md) passes: four fresh objects match, all 64
reviewed inputs are unchanged, and complete named audits agree. The
[release validation](VALIDATION.json) preserves all 7,261 prior research Lean
sources and adds four proof/audit modules; all 53 separate Prime language
paths are unchanged. Recheck with `python3 verify.py --check-only`.

The [discovery report](discovery/DISCOVERY.md) additionally derives valuation,
normalized branch-selection, minimum-norm and ratio formulas. Those displayed
formulations remain paper arguments unless named above as Lean endpoints.
The 15 fixed exact checks retain their separate exact_external status; they do
not establish universal claims or minimum bounds. No parameter or shell scan
was used. The algebraic proof uses no calculation results as premises.

This does not classify every profile collision or exceptional component,
reindex the full signed source, or estimate complete-shell weighted sums.
Uniform actual-height transfer, an independent original-weight signed bound,
and the exact growing-height implication to RH remain separate open obligations.

[Next bounded task](NEXT_TARGET.md): the noncircular conjugated component's
original-lattice return mechanism, after checking its exact saved scope.
