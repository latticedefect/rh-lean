# V135 — exact primitive lattice return

**Status: proved in Lean, independently reviewed and source-matched.**
This result supplies original-lattice arithmetic for one represented V134
family. No RH obligation is closed.

## Mechanism: parameter exchange

Keep the actual products, weighted norm q and original physical lattice L.
For b=(s,u,0,0,t,w,0,0), s²+t²=2(u²+w²), let a=x+yh with x²+y²=1,
A_b=L_b L_h L_bar(b)/q(b), and B=M_a A_b. Put v=ux−wy and z=uy+wx.
The exact forced-output law is

    i=(λt, μv, 0,0, λs, μz, 0,0),
    B(bar(i))=(μt, λv, 0,0, −μs, λz, 0,0)=j.

The numerator identity holds over every commutative ring; normalized statements
require a nonzero real b. These parameters exhaust the represented plane.
Every nonzero i gives L_j L_i/q(i)=B, q(j)=q(i), and the direct full-profile
identity for every real input. The outer-norm denominator cancels by the
actual multiplication identity, before any arithmetic approximation.

## Exact primitive return law

Specialize to integer s,u,t with gcd(s,t)=1 and s²+t²=2u², and an integer
circle label (P,Q,D) satisfying

    D>0,  P²+Q²=D²,  gcd(P,Q)=1;  x=P/D, y=Q/D, w=0.

All signs and axis endpoints in this domain are retained. Let

    g=gcd(D,u),  M=D/g.

For arbitrary real λ,μ, the exact law is

    i∈L and j∈L  iff  λ=M m and μ=M n for some m,n∈Z.

The proof uses the original coefficient basis, including its half-integral
quaternion slice. It derives the needed gcd(2P,P+Q)=1 from the primitive
circle equation. Bézout then forces parameter integrality and proves exact
cancellation with g. There is no fixed outer-norm hypothesis, sampled rank,
common-dilation shortcut or supplied arithmetic conjecture.

The formal norm formula is

    q(i)=q(j)=2 (uM)² (m²+n²).

Thus this family has no returned pair on any odd original shell. The Lean
endpoint uses membership in the actual `shell n` and its physical norm;
it does not confuse this index with the separate field-norm integer J.
This restricts one family of collisions, not all exceptional collisions or
the complete signed shell sum.

## Scope and next problem

The [discovery argument](discovery/DISCOVERY.md) separately derives the
nonprimitive outer-content reduction, lcm/valuation form, plane-lattice index,
joint primitivity and a general four-coordinate content criterion. These
remain paper arguments; their finite exact certificates are separate evidence.
The Lean norm statement above uses uM literally.

The four-coordinate boundary matters. For the same actual balanced factor
b=(0,1/2,0,0,5,7/2,0,0), the circle labels (3,4,5) and (3,−4,5) have
exact represented lattice witnesses of norms 1 and 625. Their proposed minimality
uses the paper content law. The norm-one witness alone rules out extending the
three-coordinate odd-shell exclusion to the whole balanced component.

The next task is an orientation-sensitive arithmetic law for that broader
component, beyond restating its coordinate integrality. See [NEXT_TARGET](NEXT_TARGET.md).
Retain every branch, both external history signs, literal order, original
factor norms, multiplicities, prime powers, weights, height and cutoff.
The full-profile converse, complete exceptional coverage, signed bound,
uniform transfer and exact RH implication remain open.

## Evidence

Sources: [Swap](formalization/Swap.lean), [LatticeSlice](formalization/LatticeSlice.lean),
[Arithmetic](formalization/Arithmetic.lean). Both fresh pinned offline Lean 4.28 builds passed at default limits; all five
compiled objects match. Named transitive audits cover 27 public, 8 private,
17 generated and 25 upstream declarations: 77 distinct names, using only
`propext`, `Classical.choice` and `Quot.sound`. All 63 reviewed inputs stayed
unchanged; fourteen reused source/object pairs match preserved releases.

See the [independent review](review/REVIEW.md) and [frozen validation](VALIDATION.json).
All 7,256 prior research Lean sources and 53 separately tracked Prime paths
remain unchanged. Calculations guide the argument; they are not proof premises.
