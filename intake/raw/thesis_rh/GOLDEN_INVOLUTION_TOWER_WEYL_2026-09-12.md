# Golden involution tower and the known Pythagorean triple

Date: 2026-09-12

Status: exact finite real algebra is Lean-verified; the Kerr/Hecke realization
and the global form equalities remain open. This note does not prove RH.

## The existing brick

Chapter 4 already contains the FCC/Kerr mode-count triple

\[
3^2+4^2=5^2.
\]

The integer theorem is present as `Framework.Substrate.pythagoras_345` in
`lean/Framework/Substrate/FCCFromPythagoras.lean:63-65` and as
`Framework.Substrate.Ch4.pythagorean_345` in
`lean/Framework/Substrate/Ch4/FCCPythagoras.lean:25-26`. The associated
normalized squared shares are

\[
\frac{3^2}{5^2}=\frac9{25},\qquad
\frac{4^2}{5^2}=\frac{16}{25}.
\]

Chapter 4 identifies the legs as the three out-of-plane FCC modes and the
doubled in-plane count four (`04_substrate/chapter.md:6822-6848`). It also
states the current boundary explicitly: deriving that microscopic mode count
from the Kerr metric is still open (`:6849-6851`).

## What the endpoint mirror supplies

The reflected horizon kernel supplies the canonical ratio-channel shares

\[
p_+(u)=\frac{e^{u/2}}{2\cosh(u/2)},\qquad
p_-(u)=\frac{e^{-u/2}}{2\cosh(u/2)}.
\]

This is derived from the actual Pólya kernel in
`RHClose/GoldenHorizonMirrorBoost.lean:37-236`. The closed functions and their
probability normalization are reexported without the heavy Born-wave import in
`RHClose/GoldenHorizonWeylShares.lean:23-45`; this is dependency separation,
not a second mathematical derivation.

The throat reflection gives the analogous conditional shares

\[
q_+(t)=\frac{e^t}{2\cosh t},\qquad
q_-(t)=\frac{e^{-t}}{2\cosh t}.
\]

The two outer sector masses are forced by the already-derived midpoint
variance density:

\[
s_T(t,u)=\frac{\cosh t}{\cosh t+\cosh(u/2)},\qquad
s_R(t,u)=\frac{\cosh(u/2)}{\cosh t+\cosh(u/2)}.
\]

Thus the four probabilities are the nested involution products

\[
\begin{aligned}
\pi_{++}&=s_Tq_+=\frac{e^t}{2[\cosh t+\cosh(u/2)]},\\
\pi_{+-}&=s_Rp_-=\frac{e^{-u/2}}{2[\cosh t+\cosh(u/2)]},\\
\pi_{-+}&=s_Rp_+=\frac{e^{u/2}}{2[\cosh t+\cosh(u/2)]},\\
\pi_{--}&=s_Tq_-=\frac{e^{-t}}{2[\cosh t+\cosh(u/2)]}.
\end{aligned}
\]

Lean proves positivity and \(\sum\pi=1\), and proves that their positive square
roots are exactly the normalized Weyl amplitudes

\[
\frac{(e^{t/2},e^{-u/4},e^{u/4},e^{-t/2})}
{\sqrt{2[\cosh t+\cosh(u/2)]}}.
\]

See `RHClose/GoldenInvolutionTowerWeyl.lean:277-422`.

## The exact Pythagorean connection

The outer Weyl split is itself pointwise Pythagorean. Define

\[
A_T(t)=\sqrt{\cosh t},\qquad
A_R(u)=\sqrt{\cosh(u/2)}.
\]

Then

\[
\boxed{A_T(t)^2+A_R(u)^2=\cosh t+\cosh(u/2).}
\]

This is `weylSectorMass_pythagorean` at
`GoldenInvolutionTowerWeyl.lean:102-114`. Together with
`GoldenWeylPhotonSpinor.normalized_fourChannel_midpoint_cosh`, it proves that
the complete four-channel photon has exactly the variance density

\[
|\Delta_uf(t)|^2[\cosh t+\cosh(u/2)]
\]

with no fitted normalization.

The fixed \(3{:}4\) mode-count ratio must not be substituted for these dynamic
energy shares at every point. Lean proves the precise compatibility loci:

\[
s_T=\frac{16}{25}
\Longleftrightarrow
9\cosh t=16\cosh(u/2),
\]

if the four-leg is assigned to the throat sector, and

\[
s_T=\frac9{25}
\Longleftrightarrow
16\cosh t=9\cosh(u/2)
\]

for the opposite assignment. These are
`throatSectorShare_eq_fccFourLeg_iff` and
`throatSectorShare_eq_fccThreeLeg_iff` at
`GoldenInvolutionTowerWeyl.lean:116-146`.

The calibration restriction does not prevent the fixed triangle from serving
as the global reference frame. Put

\[
x(t,u)=\sqrt{s_R(t,u)},\qquad y(t,u)=\sqrt{s_T(t,u)}.
\]

Then \(x^2+y^2=1\). Define

\[
c(t,u)=\frac{3x+4y}{5},\qquad
s(t,u)=\frac{3y-4x}{5},\qquad
R(t,u)=\begin{pmatrix}c&-s\\s&c\end{pmatrix}.
\]

Lean proves

\[
c^2+s^2=1,
\qquad
\boxed{R(t,u)\binom{3/5}{4/5}=\binom{x(t,u)}{y(t,u)}.}
\]

Thus the fixed `(3,4,5)` direction is transported to the dynamic Weyl
sector-amplitude direction by an explicit `SO(2)` rotation. No scalar is fit:
the two entries of the target vector determine `c` and `s`. These are
`fccRotation_maps_345_to_weylSectors`, `fccWeylRotation_unit`, and
`fccWeylRotation_preserves_norm` at
`GoldenInvolutionTowerWeyl.lean:148-239`. The last theorem proves that this
rotation preserves the norm of every two-sector vector, not just the reference
direction.

The same statement is now lifted from one vector to an arbitrary finite
complete wave. If the entries `a(i)` and `b(i)` already contain their full
coherent `Q^e <= P` sums, Lean rotates them pointwise and proves

\[
\sum_i w_i\bigl((Ra)_i^2+(Rb)_i^2\bigr)
=\sum_i w_i\bigl(a_i^2+b_i^2\bigr).
\]

This is `rotateCompleteWave_weightedNorm` at
`GoldenInvolutionTowerWeyl.lean:241-275`. It is an exact equality for arbitrary
real weights; therefore the rotation itself cannot delete or flatten any
cross-prime interference term already present in the assembled waves.

The statement uses the candidate convention three-leg = ratio/out-of-plane
and four-leg = throat/doubled-in-plane. Lean proves the rotation conditional on
that ordering; deriving that physical assignment and this particular rotation
from the Kerr packing is still open.

So the known triple supplies the orthogonal reference architecture and its
\(3\)-versus-\(4\) multiplicities. The variance calculation supplies the
point-dependent target energies \((\cosh(u/2),\cosh t)\), and the explicit
rotation connects them without the former one-scalar-per-level flattening.

## Exact Pólya variance normalization

`RHClose/GoldenWeylVarianceDensity.lean` now closes the previously verbal
pointwise identification.  With `x=t-u/2`, `y=t+u/2`, and
`rho_phi(w)=4*cosh(w/2)*phi(w)`, Lean proves

\[
\frac{\rho_\phi(x)\rho_\phi(y)}8
=\phi(x)\phi(y)[\cosh t+\cosh(u/2)].
\]

For the literal midpoint jump base
`sqrt(phi(x)*phi(y))*(f(y)-f(x))`, the four normalized Weyl squares therefore
sum exactly to

\[
\frac18\rho_\phi(x)\rho_\phi(y)[f(y)-f(x)]^2.
\]

The relevant declarations are at
`GoldenWeylVarianceDensity.lean:36-129`.  Specializing `phi=Phi` is the actual
Pólya density and gives the same base formula used by
`InvolutedBornWave.midpointJump`.

`RHClose/GoldenPairVariance.lean` then proves that the full ordered-pair
squared jump is `2*Var` and that its single orientation `x<y` is exactly
`Var` (`:24-171`).  Hence the four Weyl channels over one orientation carry
exactly `Var/8`; neither the scale nor the orientation factor is an open
choice.  Packaging the determinant-one midpoint change of variables
`(t,u) -> (x,y)` as a Lean theorem remains bookkeeping, while realizing this
continuum carrier by the same finite Kerr/Hecke wave remains the RH-strength
problem.

## Lean verification

The following selected checks ran serially with two threads and a 4096 MiB
cap:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/GoldenHorizonWeylShares.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/GoldenWeylPhotonSpinor.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/GoldenInvolutionTowerWeyl.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/GoldenWeylVarianceDensity.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/GoldenPairVariance.lean
```

All printed declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`; none reports `sorryAx`. The two lightweight dependencies were
given explicit `.olean`/`.ilean` outputs before checking the composed tower,
as required by the local resource instructions.

## Exact remaining theorem

The pointwise photon/variance identity is now algebraically closed. The
RH-strength step is not that identity again; it is the construction of a
packing lift which realizes it on the complete arithmetic wave:

\[
\mathcal I_PK_{P,n}=T_n(P)\mathcal I_P
\quad(1\le n\le P),
\]

and, for every admissible window,

\[
\|F_{P,+}\|^2+\|F_{P,-}\|^2=\mathcal T_{P,\chi}(f),
\qquad
\|F_{P,+}+F_{P,-}\|^2=\operatorname{Var}_{P,\chi}(f).
\]

The first equality must include the full prime-plus-radial form and all
cross-prime terms. The second must realize the four Weyl components above as
the actual in-plane/out-of-plane packing modes, not merely as a chosen copy of
\(\mathbb R^4\). Chapter 4's unresolved Kerr-metric derivation is exactly the
geometric supplier needed for that last identification.

The closest current RH consumer is
`InvoluteQToP.GoldenPrimeWaveResidualMatch`
(`RHClose/InvoluteQToP.lean:731-749`): it asks for the complete golden-level
Gram minus the already-proved Pólya cutoff residual to tend to zero. The
existing `rh_of_golden_prime_wave_residualMatch` turns precisely that statement
into RH (`:816-827`). The alternative linear-energy consumer is
`GoldenPrimeWaveDirichletMatch` at `:653-700`.

The rotation proved here does not yet inhabit either consumer. It provides the
forced pointwise two-sector isometry, but not the level-indexed Hecke vectors,
coefficients, or the vanishing graph-to-analytic discrepancy. Also,
`RiemannHypothesis/FourLegs.lean` uses "four legs" for the four terms of an
Eichler--Selberg limit assembly; those are not these four photon channels.

The full stitched ledger, including the exact packing, interference, analytic
limit, and RH-consumer line references, is
`GOLDEN_RH_END_TO_END_STITCH_2026-09-12.md`.
