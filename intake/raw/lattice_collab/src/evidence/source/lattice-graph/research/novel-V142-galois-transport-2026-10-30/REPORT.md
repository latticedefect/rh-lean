# V142: exact balanced Galois transport

This report states the exact scope. The [release validation](VALIDATION.json)
and [independent review](review/REVIEW.md) record its checked status.

The remaining noncircular branch τ_H c_K is exactly the c_K branch after
rotating the outer data and the field multiplier:

    b=(s,u,0,0,t,w,0,0), Rb=(-t,u,0,0,s,w,0,0), h=e4,
    B_(τ_H c_K)(b,a)=B_c_K(Rb,h·a),  when s²+t²=2(u²+w²).

Here the multiplication h·a is field multiplication; the represented ordered
product remains j⋆(i⋆v). The identity holds for arbitrary multipliers, not only
for a constructed kernel. It has an explicit inverse. The outer physical norm,
original octB/12 outer membership and full field-unit condition are preserved.
Every real represented ordered pair (i,j) is the same pair on both sides.
Thus its original lattice, coefficients, both signs and both norms are retained.

For rational generic s*t≠0, the actual scalar-adjoint and field-unit hypotheses
derive x,y,g with g≠0 and h·a=fullMultiplier(u,w,x,y), and integers S,B,C,D:

    -t=gS, s=gB, 3Uy=gC, U(2x+y)=gD, U=u²+w²,
    p(2S)+qB+rC+v(2D)=1,
    H=S²+B²=(C−D)²+2D²>0.

Every nonzero real represented original-lattice pair is exactly V141's
full square mesh at rotated outer data, with integer signed labels m,n and
parameters (m/g,n/g). Both physical norms equal H(m²+n²), and H is the
positive attained intrinsic minimum. These are consequences of the existing
V141 law through exact operator equality. The outer need not itself be a
lattice vector; original outer membership is preserved when imposed.

The unnormalized universal identity also retains imbalance rather than dropping
it: with Δ=s²+t²−2U, A_b=outer(b), and M_h=field multiplication by h,

    τ_H c_K A_b + Δ M_h c_K(I+L_h) = M_h c_K A_(Rb).

This is a polynomial identity over every commutative ring. The normalized
transport and field-unit equivalence hold over fields; original lattice and
return/minimum statements use the original real physical model. The explicit
new complete rational arithmetic theorem is generic. All-balanced transport
includes boundaries but no new boundary arithmetic packaging is claimed.

Sources: [GaloisTransport](formalization/GaloisTransport.lean),
[GaloisReturn](formalization/GaloisReturn.lean). The exact symbolic
[discovery](discovery/DISCOVERY.md) and certificate remain distinguished from
Lean. Additional multiplier-lattice automorphism and direct kernel/plane table
calculations in discovery are external unless explicitly included in these Lean
sources. V134's norm72 witness remains a regression, not a new minimum theorem.

This closes the selected balanced generic noncircular component coverage step.
It does not prove the full-profile converse, all Galois component coverage,
the original-weighted signed bound, uniform height transfer or the exact RH
implication. The [next target](NEXT_TARGET.md) is actual arbitrary-multiplier
circular kernel coverage; its constructed four-coordinate lattice law already
exists in V135/V136 and must be reused.
