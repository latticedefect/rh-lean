# The chiral Fricke exchange before projection

12 September 2026. Tom Blackburn's clarification: the proposed Fricke exchange is
chiral. This calculation retains the full three-pair configuration from the existing
[Fricke–Fano construction](FRICKE_TWO_FANO_HEXAGON_2026-09-12.md).

**Result.** Its eight-coordinate exchange reverses orientation and has an explicit
Clifford lift exchanging the two spinor chirality spaces. The rank-two map into the
Brandt golden sector discards one odd direction and does not retain this orientation
information. This proves a chiral lift for that specified geometric construction;
the existing parity intertwiner does not yet identify it with a physical Kerr spinor.

## 1. Retain all three pairs

The eight coordinate labels are the elements of F₂³. Fix 0 and P, and exchange
(a,a+P), (b,b+P), (a+b,a+b+P), where a,b,P are independent. Let U₈ be the resulting
permutation matrix. It is the same matrix already used to exchange the two labelled
Fano structures and two Construction-A E8 lattice realizations.

For each pair define the orthonormal difference vector
nᵢ=(eₐᵢ−eₐᵢ₊ₚ)/√2. Its coordinate swap is the reflection
rᵢ=I−2nᵢnᵢᵀ. The three normals are orthogonal, so

\[
U_8=r_1r_2r_3,
\qquad U_8^2=I,
\qquad \det U_8=(-1)^3=-1.
\]

The even space has dimension five (two fixed coordinates and three pair sums);
the odd space has dimension three (the three pair differences). This is orientation
reversal in the specified eight-dimensional coordinate space. It does not assert
that the unoriented E8 lattice is intrinsically chiral: E8 itself admits reflections.
The oriented configuration and its spinor states are the relevant carriers.

## 2. Why the hexagon image hides it

The existing planar map Q₈ sends the three pairs to ±u₁, ±u₂, ±u₃, with
u₁+u₂+u₃=0. Therefore Q₈U₈=−Q₈. On its rank-two image the operation is −I₂,
whose determinant is +1. The missing odd direction is

\[
k=(e_a-e_{a+P})+(e_b-e_{b+P})+(e_{a+b}-e_{a+b+P}),
\qquad U_8k=-k,
\qquad Q_8k=0.
\]

The determinant of the induced map on the odd quotient is
(−1)³/(−1)=+1. Thus the quotient removes exactly the orientation sign in question.
This killed odd balanced combination is not the Ward state: the latter is a
nonzero even state in the Brandt representation.

For the actual level-167 matrix W=B₁₆₇(167), in the chapter's Uₚ convention,
W=(4 6)(7 8), with zero-based indices. If Vg=[e₄−e₆ | e₇−e₈] and F=VgQ₈,

\[
WF=FU_8,\qquad \operatorname{rank}F=2,\qquad W|_{V_g}=-I_2.
\]

The two operators are linked by this exact parity quotient, not by an invertible
change of basis. Indeed det W=+1 while det U₈=−1. Neither determinant can be
transferred across the rank-two map. The weight-two analytic Fricke eigenvalue
has the opposite sign to Uₚ on corresponding cuspidal newforms; see the
[LMFDB Fricke convention](https://www.lmfdb.org/knowledge/show/cmf.fricke).

## 3. The full exchange swaps spinor chirality

Use the Euclidean Clifford convention c(v)c(w)+c(w)c(v)=2⟨v,w⟩I and an irreducible
16-dimensional complex representation in dimension eight. Let Γ* be its chirality
operator, with Γ*²=I and Γ*c(v)=−c(v)Γ*. Define

\[
\widehat U=c(n_1)c(n_2)c(n_3).
\]

There are three odd factors, so

\[
\boxed{\widehat U\Gamma_*=-\Gamma_*\widehat U.}
\]

Consequently Γ*ψ=±ψ implies Γ*(Ûψ)=∓Ûψ: the exchange takes S⁺ to S⁻ and vice
versa. Each space has complex dimension eight. With the twisted adjoint appropriate
to an odd Pin element,

\[
-\widehat Uc(v)\widehat U^{-1}=c(U_8v).
\]

This is the Clifford lift of the actual coordinate exchange, not merely another
operator satisfying a similar square. The three orthogonal unit factors also give
Û²=(−1)³I=−I. Thus two exchanges return vectors but give a minus sign on spinors;
four return the spinor. A complex rephasing iÛ squares to +I but changes the chosen
lift. This algebra alone does not identify an exchange cycle with physical rotation
or determine a time period.

For completeness, the twisted-adjoint identity follows directly from
−c(n)c(v)c(n)=c(v)−2⟨n,v⟩c(n) for a unit n: this is the Clifford relation
with c(n)²=I. Composing it for the three orthogonal normals gives precisely
the three coordinate reflections defining U₈.

The accompanying exact calculation constructs all eight 16-by-16 Clifford matrices,
verifies their relations and the twisted adjoint on every coordinate, and checks
Û†Γ*Û=−Γ*. The algebra uses the square/polarization relation also supplied by the
vendored Mathlib `LinearAlgebra/CliffordAlgebra/Basic.lean` (`ι_sq_scalar` and
`ι_mul_ι_add_swap`); no new Lean certificate or proof-status claim is made here.
The existing `ClassicalRH/Confluence/FrickeDressing.lean` concerns lattice duality
and remains distinct from this chosen coordinate lift.

## 4. What a chiral bulk coupling must do

For a normalized internal spinor let χ=⟨ψ,Γ*ψ⟩. The exchange sends χ to −χ.
A candidate real bulk variable β_ch with the same odd transformation permits

\[
V_{\rm bulk}=-g\beta_{\rm ch}\chi,
\qquad (\beta_{\rm ch},\chi)\mapsto(-\beta_{\rm ch},-\chi).
\]

The combined term is invariant. At fixed gβ_ch>0 it favors χ=+1 over χ=−1 by energy
2gβ_ch. This is a conditional branch-selection mechanism, not a derived microscopic
coupling. Its β_ch, g and spinor representation must be obtained from the existing
cell/bulk action. A selected branch does not by itself produce repetitive exchange,
a transition rate, radiation or a time arrow.

The rank-two scalar intertwiner alone does not supply a spinor map. The
subsequent calculations below do supply a restricted spinor map and match the
existing phase coupling. Chapter 4 also already supplies bulk-bias and neighbour
energy models; these need to be compared on their specified carriers, not
constructed afresh. The separate Connes grading-transport construction must
not replace this exchange. See the [question/source audit](FRICKE_QUESTION_SOURCE_AUDIT_2026-09-12.md).

[Sage calculation](sage/fricke_chiral_lift_2026_09_12.sage) ·
[exact receipt](sage/_out/fricke_chiral_lift_2026_09_12.json).

**Continuation (same date).** The
[Dirac-action matching calculation](FRICKE_DIRAC_CELL_ACTION_2026-09-12.md)
now gives an explicit restriction of this lift to Chapter 10's four-component
Clifford representation and a conditional pseudoscalar generator of the exact
exchange, with 37 further exact checks. It retains the distinction between
this spinor restriction and the arithmetic field map. The subsequent
[phase match](FRICKE_EXISTING_PHASE_MATCH_2026-09-12.md) supplies the active
arithmetic map to \(WQ\) and the channel coefficients \(m_p=a\lambda\),
\(h=-\omega\). The [chemical-action match](FRICKE_CHEMICAL_ACTION_MATCH_2026-09-12.md)
fixes the moving-frame coefficient \(h=\hbar\dot\alpha\). These results do
not by themselves identify the chosen spinor sector with the existing shell
state or equate its phase rate with a Kerr angular velocity.
