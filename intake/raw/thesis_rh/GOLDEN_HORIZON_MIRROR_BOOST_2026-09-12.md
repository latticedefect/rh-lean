# Golden horizon mirror, Weyl boost, and complete cross-prime square

Date: 2026-09-12

## The new identity

Let

\[
k(u)=\frac{e^{-u/2}}{1-e^{-2u}},\qquad u>0.
\]

The endpoint reflection is not even.  It obeys the exact detailed-balance
law

\[
\boxed{k(-u)=-e^{-u}k(u).}
\]

Therefore the two positive orientations of one lower shell are

\[
w_+(u)=k(u),\qquad w_-(u)=-k(-u)=e^{-u}k(u).
\]

Normalize them without changing the shell's total diagonal magnitude:

\[
p_+(u)=\frac{w_+}{w_++w_-}=\frac1{1+e^{-u}},\qquad
p_-(u)=\frac{w_-}{w_++w_-}=\frac{e^{-u}}{1+e^{-u}}.
\]

Then

\[
\boxed{p_++p_-=1},\qquad
\boxed{p_+-p_-=\tanh(u/2)},\qquad
\boxed{4p_+p_-=\operatorname{sech}^2(u/2)}.
\]

This is the missing algebraic match between the horizon-relative Pólya
kernel and the unequal golden embeddings.  The boost and its complementary
square are forced by reflection; they are not fitted parameters.

The normalized amplitudes are

\[
a_+(u)=\frac{e^{u/4}}{\sqrt{2\cosh(u/2)}},\qquad
a_-(u)=\frac{e^{-u/4}}{\sqrt{2\cosh(u/2)}}.
\]

They satisfy $a_+^2=p_+$ and $a_-^2=p_-$.  These are exactly the positive and
negative half-ratio Weyl branches already isolated in
`RHClose/GoldenWeylPhotonSpinor.lean`; the horizon kernel supplies their
previously missing canonical normalization.

At the literal lower-shell coordinate $u_{P,n}=\log(P/n)$ these simplify
again:

\[
\boxed{p_+(u_{P,n})=\frac{P}{P+n}},\qquad
\boxed{p_-(u_{P,n})=\frac{n}{P+n}}.
\]

Thus the orientation split is the endpoint/shell mass ratio itself.  In
particular $p_+>1/2$ for every $n<P$; the forward orientation does not vanish
uniformly as the level grows.  This does not by itself contradict or evade
the earlier `ProfileEdgeVariance` obstruction, which concerns coefficients
in a vertex-profile eigenmode expansion rather than these shell-orientation
shares.  It does show that the present construction is a different object
and should be tested through its complete cross-prime norm.

For arbitrary real $x,y,r$, the complete two-orientation Born square is

\[
\boxed{
p_+(x+ry)^2+p_-(x-ry)^2
=\bigl(x+\tanh(u/2)ry\bigr)^2
 +\operatorname{sech}^2(u/2)(ry)^2.}
\]

After the golden orbit trace $\operatorname{Tr}^2/(4q)=1/8$ is extracted,
this becomes

\[
\frac18 C_u^2+\frac78 C_u^2+
\operatorname{sech}^2(u/2)(ry)^2,
\qquad C_u=x+\tanh(u/2)ry,
\]

with a manifestly nonnegative remainder.

## Sum all `Q^e < P` first, then square

For $u_{P,n}=\log(P/n)$ and an arbitrary base coefficient $c_n$, define the
two complete Hecke waves

\[
F_{P,+}=\sum_{1\le n<P}a_+(u_{P,n})c_nT_n\psi,
\qquad
F_{P,-}=\sum_{1\le n<P}a_-(u_{P,n})c_nT_n\psi.
\]

The sum is formed before the norm.  Consequently every $n\ne m$ cross-prime
term remains in $\|F_{P,+}\|^2$, $\|F_{P,-}\|^2$, and the coherent/mirror
combinations below.  The orientation split does not alter any individual
tooth's diagonal magnitude:

\[
(a_+c_n)^2+(a_-c_n)^2=c_n^2.
\]

Set $C_P=F_{P,+}+F_{P,-}$ and $M_P=F_{P,+}-F_{P,-}$.  The complete
parallelogram identity gives

\[
\|F_{P,+}\|^2+\|F_{P,-}\|^2
=\frac12\|C_P\|^2+\frac12\|M_P\|^2
=\frac18\|C_P\|^2+
 \left(\frac38\|C_P\|^2+\frac12\|M_P\|^2\right).
\]

If the seed is odd under the ramified endpoint, commutation
$T_PT_n=T_nT_P$ makes the whole coherent wave odd:

\[
T_PC_P=-C_P,
\qquad
\langle C_P,T_PC_P\rangle=-\|C_P\|^2.
\]

Thus the exact endpoint-interference form is

\[
\boxed{
\|F_{P,+}\|^2+\|F_{P,-}\|^2
=-\frac18\langle C_P,T_PC_P\rangle
 +\frac38\|C_P\|^2+\frac12\|M_P\|^2.}
\]

This is the literal version of the proposed mechanism: all lower
prime-power teeth walk up to the level, their two horizon orientations form
one complete squared wave, and the terminal involution exposes the golden
photon fraction while leaving a nonnegative remainder.

## Lean verification

The module is
`lean_rh_final/RHClose/GoldenHorizonMirrorBoost.lean`.

- Lines 37-103 prove positivity and
  `candidateKernel_neg_eq`, the exact reflected-kernel law.
- Lines 150-236 define the normalized shares and prove their logistic, Weyl,
  `tanh`, and `sech^2` forms.
- Lines 238-261 prove that the normalized Weyl amplitudes square to those
  shares.
- Lines 263-299 reduce the shares at $u=\log(P/n)$ to $P/(P+n)$ and
  $n/(P+n)$ and prove the forward share is greater than `1/2`.
- `horizonMirror_square_decomposition` and
  `horizonMirror_square_eq_goldenPhoton_add_remainder` prove the pointwise
  Born identities immediately afterward.
- `horizonCoefficient_diagonal_conservation` proves that the two orientations
  preserve each lower tooth's diagonal magnitude.
- `forwardCompleteHorizonWave` and `reflectedCompleteHorizonWave` are literal
  sums over `Finset.Ico 1 P`; `weightedNormSquare_add_sub` is applied only
  after those sums are complete.
- `completeHorizonHeckeWaves_eq_goldenPhoton_add_remainder` proves the full
  cross-prime golden split.
- `completeHorizonCoherentWave_odd` and
  `completeHorizonHeckeWaves_eq_neg_goldenEndpointInterference` prove the
  terminal-involution form.

The module compiles.  Every selected declaration printed at the bottom has
only `propext`, `Classical.choice`, and `Quot.sound`; none has `sorryAx`.

## Exact status

This is a genuine additional bridge, but it is not RH.  It now joins four
previously separate pieces without an abstract adapter:

1. the horizon-relative Pólya kernel;
2. the two Weyl half-ratio branches;
3. the complete all-`Q^e<P` Hecke wave;
4. the terminal golden endpoint interference and its `1/8` normalization.

Two identifications are still not proved:

\[
\|F_{P,+}\|^2+\|F_{P,-}\|^2
\stackrel{?}=\mathcal T_{P,\chi}(f),
\qquad
\|C_P\|^2\stackrel{?}=\operatorname{Var}_{P,\chi}(f).
\]

The first equality requires a concrete choice of $c_n$ and the actual
window-valued Hecke teeth whose full cross terms reproduce the finite
prime-plus-radial energy, not merely its diagonal.  The second requires the
throat pair $e^{\pm t/2}$ to join the now-normalized ratio pair
$e^{\pm u/4}$ in the four-component Weyl spinor and to prove the finite
covariance identity for every window.  Those are now the focused geometric
and analytic obligations.  Merely observing that `1/8` can be extracted from
the parallelogram identity would be circularly weak; the required content is
the two displayed identifications.

The next exact algebraic layer is now formalized in
`GOLDEN_INVOLUTION_TOWER_WEYL_2026-09-12.md`. It combines the two endpoint
shares with the throat mirror, proves the complete normalized four-channel
Weyl vector, and states precisely how the already-known Chapter 4 `(3,4,5)`
mode-count triple can enter: as the orthogonal sector architecture, not as a
globally fixed `9/25` versus `16/25` photon-energy split.
