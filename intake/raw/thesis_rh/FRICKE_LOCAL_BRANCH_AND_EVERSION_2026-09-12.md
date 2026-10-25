# Fricke branch geometry and the proposed eversion correspondence

Date: 2026-09-12

Status: exact local calculations, consequences of the existing level-167
quotient-curve result, a Lean-verified Fricke-equivariant projection of the
signed-height cell coordinate, and a separate Lean-verified octonionic
$S^6\subset\mathbb R^7$ eversion. The time-labelled configuration path now has
an exact Lean-verified Fricke-equivariant modular parameter. Descent to
unlabelled immersed configurations is not established, and no RH closure is
claimed.

## 1. Fricke in a coordinate centred at its fixed point

On the upper half-plane let

\[
w_N(\tau)=-\frac1{N\tau},\qquad a=\frac{i}{\sqrt N},\qquad
v(\tau)=\frac{\tau-a}{\tau+a}.
\]

Here \(a^2=-1/N\), so \(w_N(\tau)=a^2/\tau\). Direct substitution gives

\[
v(w_N\tau)
=\frac{a^2-a\tau}{a^2+a\tau}
=-v(\tau).
\tag{1}
\]

The coordinate maps the upper half-plane to the unit disk, with \(a\) sent
to zero. At level 167 it is an ordinary local coordinate on the modular
curve near the class of \(a\), since there is no elliptic stabilizer there.
This is a local coordinate, not a global coordinate on \(X_0(167)\).

On the imaginary-axis family \(\tau=i e^u/\sqrt N\),

\[
v=\frac{e^u-1}{e^u+1}=\tanh(u/2),\qquad w_N:u\mapsto-u.
\tag{2}
\]

The existing `GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md` uses
\(p_+=1/(1+e^{-u})\), \(p_-=e^{-u}/(1+e^{-u})\). Therefore, on this
parametrized axis,

\[
p_+=\frac{1+v}{2},\quad p_-=\frac{1-v}{2},\quad
4p_+p_-=1-v^2.
\tag{3}
\]

These are exact coordinate identities. Assigning a particular physical
shell to this modular parameter still requires justification. In particular,
the substitution \(u=\log(P/n)\) alone does not establish a Hecke
correspondence or identify a complex elliptic curve with a supersingular
Brandt vertex. The algebra holds without any golden-field assumption.

## 2. The quotient and its actual continuation

Locally the quotient by Fricke is

\[
q=v^2,\qquad v\longleftrightarrow-v.
\tag{4}
\]

Indeed an invariant convergent power series in \(v\) contains only even
powers and is thus a convergent power series in \(q\). On the real slice,
the two signed values of \(v\) have the same quotient coordinate.

This matches the parity pattern of the letter's signed-height construction:
\(6\mathcal V(s)=-2s\) and
\(\ell_c^2(s)-\ell_c^2(0)=4s^2/3\). If one makes the proposed local
identification \(s=v\), the two quotient maps agree up to the factor
\(4/3\). The identification is an ansatz; the similarity of quotient maps
does not derive a metric, a time evolution, or an immersion of a sphere.

### 2.1 The finite-cell projection is now explicit

For the open signed-height range \(|s|<1\), define

\[
p_N(s)=\frac{i}{\sqrt N}\frac{1+s}{1-s}.
\tag{4a}
\]

This is not merely a parity comparison. Direct calculation gives

\[
v(p_N(s))=s,
\qquad
w_N(p_N(s))=p_N(-s),
\qquad
q(p_N(s))=s^2.
\tag{4b}
\]

Receipt 186 (`../04_substrate/sage/186_tetrahedral_sheet_black_mirror_parity.sage:49-103`)
independently supplies the geometric family \(C_s\): reflection
in the fixed triangular face sends \(C_s\) to \(C_{-s}\), reverses its
oriented volume, and preserves its Gram data. Consequently the composite
finite-cell diagram really commutes:

\[
p_N(\operatorname{reflection}(C_s))
=p_N(C_{-s})
=w_N(p_N(C_s)).
\tag{4c}
\]

`lean_rh_final/RHClose/GoldenFrickeScaleReflection.lean:74-221` verifies the
Cayley inverse (`:94-118`), Fricke sign reversal (`:120-150`), quotient
square (`:176-184`), identity \(p_N(\tanh(u/2))=i e^u/\sqrt N\)
(`:152-174`), and the resulting equivariant projection (`:186-221`).
All printed declarations use only the standard three axioms and no `sorryAx`.
The Lean configuration type is the signed parameter interval; the vertex
reflection and volume/Gram identities remain the exact Sage certificate in
`../04_substrate/sage/186_tetrahedral_sheet_black_mirror_parity.sage`.

The endpoints \(s=-1,1\) map to the two cusps \(0,\infty\) only after passing
to the compactified modular curve, so the present complex-valued Lean theorem
uses the open interval. The sheet \(s=0\) maps to the Fricke fixed point.

This closes the local finite-cell commuting square requested of a map \(p\).
The literal $S^6$ regular homotopy has now been constructed separately in
Lean; what remains is to extend this finite-cell $p$ to the complete
configuration family and prove that it intertwines the eversion with Fricke.

There is an explicit complex continuation which exchanges the sheets.
For \(0<r<1\), set

\[
q(\theta)=r^2 e^{i\theta},\qquad
v(\theta)=r e^{i\theta/2},\qquad 0\le\theta\le2\pi.
\tag{5}
\]

The quotient returns to its starting point, while the lifted point goes
from \(r\) to \(-r\): exactly the local Fricke exchange. The corresponding
upper-half-plane path is

\[
\tau(\theta)=\frac{i}{\sqrt N}\frac{1+v(\theta)}{1-v(\theta)}.
\tag{6}
\]

This is the monodromy of a simple branched double cover. Its parametrization
does not make \(\theta\) physical time. It avoids the branch point rather
than forcing a real signed coordinate through zero.

The metric distinction is explicit. The upper-half-plane metric becomes

\[
\frac{|d\tau|^2}{(\operatorname{Im}\tau)^2}
=\frac{4|dv|^2}{(1-|v|^2)^2},
\tag{7}
\]

which is nondegenerate at \(v=0\). Pulling back a smooth Euclidean quotient
metric instead gives \(|dq|^2=4|v|^2|dv|^2\), which degenerates there.
These are different metrics. A zero in a projected quantity cannot by
itself be identified with collapse of the full geometry.

## 3. Consequence for the actual level-167 golden differentials

The existing source `fresh_derivation/700_moonshine/`
`THEOREM_golden_factor_geometric_origin.md` identifies

\[
X=X_0(167),\quad g(X)=14,\quad
Y=X/\langle w_{167}\rangle,\quad g(Y)=2,
\]

with 22 fixed points. It identifies the two-dimensional Fricke-even space
of holomorphic differentials with the golden Hecke sector. These arithmetic
inputs are reused from the existing source; its Sage calculation was not
rerun for this note.

At any fixed point of a nontrivial holomorphic involution on a complex
curve there is a local coordinate with \(w(v)=-v\). For completeness, the
derivative at the fixed point must be \(-1\): a finite-order holomorphic
germ with derivative 1 is the identity, as comparison of its first
nonidentity power-series term under iteration shows. If \(z\) is any
initial coordinate, \(v=(z-z\circ w)/2\) then has nonzero derivative and
satisfies the claimed transformation exactly.

Write a holomorphic differential as \(\omega=A(v)\,dv\). Its pullback is

\[
w^*\omega=-A(-v)\,dv.
\]

Consequently

\[
\begin{array}{ll}
w^*\omega=+\omega &\Longrightarrow A(-v)=-A(v),\\
w^*\omega=-\omega &\Longrightarrow A(-v)= A(v).
\end{array}
\tag{8}
\]

Every Fricke-even differential therefore vanishes at every fixed point.
More precisely it has the form

\[
\omega=v B(v^2)\,dv=\tfrac12 B(q)\,dq.
\tag{9}
\]

Its vanishing order there is odd and at least one. Fricke-odd differentials
are not forced to vanish there. The coefficient parity is opposite to the
differential's Fricke parity because \(dv\) itself changes sign.

Thus each nonzero golden differential has at least the 22 fixed-point zeros.
For a differential \(\eta\) on the genus-2 quotient,

\[
\operatorname{div}(\pi^*\eta)
=\pi^*\operatorname{div}(\eta)+R,\qquad
\deg R=22,
\]

and hence

\[
\deg\operatorname{div}(\pi^*\eta)
=2(2\cdot2-2)+22=26=2\cdot14-2.
\tag{10}
\]

After removing the forced ramification divisor, the residual zero divisor
has degree four, with multiplicity. Its support need not be disjoint from
the ramification points. These are zeros of holomorphic differentials on
a modular curve, not zeros of the Riemann zeta function.

## 4. What this establishes for the proposed mechanism

The exact object now exhibited is a branched-cover sheet exchange, with an
explicit complex path and a forced vanishing law for the actual golden
differentials. It is standard complex-curve geometry applied to the existing
arithmetic input, not a new sphere-eversion theorem.

The geometric existence half is now theorem-grade. In the pinned upstream copy
at `external/sphere_eversion_s6_2026_09_12/`, the new files
`SphereEversion/Global/SphereOfRotation.lean`,
`OctonionicCrossProduct.lean`, and `OctonionicSphereEversion.lean` prove a
smooth family of immersions $f_t:S^6\to\mathbb R^7$ with $f_0(x)=x$ and
$f_1(x)=-x$. The construction uses the explicit seven-dimensional
octonionic cross product and the upstream relative h-principle. Full derivation
and compiler audit: `S6_OCTONIONIC_EVERSION_LEAN_2026-09-13.md`.

The time-labelled family is now a Fricke-equivariant sphere-eversion model in
a precise Lean sense. In
`external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/`
`FrickeParameterizedEversion.lean`, a configuration is the certified pair
$(t,f_t)$. Reflection sends it to $(1-t,f_{1-t})$, is involutive, and the
Cayley projection satisfies $p_N(1-t)=w_N(p_N(t))$. The theorem
`exists_frickeEversion` packages this commuting square with the actual smooth
octonionic eversion. The midpoint maps to the self-dual scale $i/\sqrt N$.

The precise limitation is descent: after forgetting the time label, the
projection is well-defined only if equal immersed maps at two times have equal
modular parameters. The h-principle does not prove that the path is injective
in the space of immersed maps. Thus the labelled correspondence is a theorem;
an intrinsic function of the unlabelled immersed image remains conditional.
The genus-14 curve and its genus-2 quotient are not spheres.

For RH, neither (3), (9), nor (10) establishes the all-window energy and
covariance identities. In particular, vanishing at finitely many modular
points cannot be substituted for the required global Pólya form estimate.

Sources:

- [Elkies, Fricke and Atkin-Lehner involutions](https://people.math.harvard.edu/~elkies/M263.12/index.html), November 26 lecture.
- [Stacks Project, Riemann-Hurwitz](https://stacks.math.columbia.edu/tag/0C1B).
- `../notes/Turok Correspondance/8_letter_to_send.md`, signed-height and level-167 quotient-curve sections.
- `../../fresh_derivation/700_moonshine/THEOREM_golden_factor_geometric_origin.md`.
- `GOLDEN_HORIZON_MIRROR_BOOST_2026-09-12.md` (the existing orientation-share formulas).
