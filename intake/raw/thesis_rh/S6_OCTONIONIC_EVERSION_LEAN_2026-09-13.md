# Lean construction of the octonionic six-sphere eversion

Date: 2026-09-13

Status: theorem-grade existence of a smooth regular homotopy from the inclusion
of $S^6\subset\mathbb R^7$ to the antipodal immersion. The construction is
Lean-verified in a vendored copy of the sphere-eversion project pinned to commit
`5b63797f94521b1d61586060455754d9740b109e` and Lean 4.28.0. It does not prove
that the resulting corrugated immersion family preserves the Fricke projection,
and it does not close the RH transport limit.

## 1. Exact upstream base

The upstream source was copied to
`external/sphere_eversion_s6_2026_09_12/` and checked out at the user-supplied
commit `5b63797f94521b1d61586060455754d9740b109e`. That commit is the upstream
Lean 4.28.0 bump, so it matches RHClose's compiler rather than requiring a
4.28/4.33 bridge.

In the pinned source:

- `SphereEversion/Global/Immersion.lean:82-94` proves openness and ampleness of
  the immersion relation whenever the source model has strictly smaller
  dimension than the target model;
- `:113-118` supplies the relative parametric h-principle;
- `:149-247` contains the original dimension-three rotation and endpoint-collar
  formal eversion;
- `:304-338` applies the h-principle and extracts the actual $S^2$ family.

The only dimension-specific ingredient in that final construction is the
smooth rotation family. For $S^6\subset\mathbb R^7$, the strict inequality
required by the generic theorem is exactly $6<7$.

## 2. Dimension-generic repair

`external/sphere_eversion_s6_2026_09_12/SphereEversion/Global/`
`SphereOfRotation.lean:25-32` isolates the required data as
`SphereRotationData n E`:

1. a smooth ambient endomorphism family away from the zero axis;
2. an isometry at every unit axis;
3. the identity at time zero; and
4. negation on the tangent hyperplane at time one.

The file then reconstructs the formal one-jet, reparametrizes it with the
upstream `smoothStep`, proves holonomicity on endpoint collars, and invokes the
relative h-principle. The main result is

```lean
SphereRotationData.sphere_eversion_of_rotation
```

at `SphereOfRotation.lean:150-183`. Its exact $n=6$ specialization is at
`:187-195`. The regression adapter at `:202-221` packages the original
three-dimensional rotation and derives the known $S^2$ eversion through the
new interface.

## 3. Explicit octonionic algebra

`OctonionicCrossProduct.lean:21-30` defines the standard seven-dimensional
cross product on


\[
\operatorname{Im}\mathbb O=\mathbb R^7
\]

from the seven oriented Fano triples. It is not introduced as an axiom. Lean
checks bilinearity (`:68-103`), alternation and skew symmetry (`:105-111`),
orthogonality to both factors (`:113-121`), and the full polynomial Lagrange
identity (`:123-129`):

\[
\|x\times y\|^2
=\|x\|^2\|y\|^2-\langle x,y\rangle^2.
\]

Consequently, for unit $x$ and $y\perp x$, Lean proves

\[
\|x\times y\|=\|y\|
\]

at `:131-140`.

## 4. The octonionic rotation and actual eversion

`OctonionicSphereEversion.lean:24-32` defines the ambient rotation

\[
R_{t,x}=P_x+\cos(\pi t)P_{x^\perp}
       +\sin(\pi t)(x\times-).
\]

Restricted to $x^\perp=T_xS^6$, this is precisely

\[
\Phi_{t,x}=\cos(\pi t)I+\sin(\pi t)J_x,
\qquad J_x(y)=x\times y.
\]

Lean proves smoothness away from $x=0$ (`:34-56`), the two endpoint laws
(`:58-68`), preservation of the radial line (`:70-75`), tangent orthogonality
(`:77-87`), tangent isometry (`:89-106`), and ambient isometry (`:108-121`).
These fields are packaged as `rotationData` at `:123-129`.

The final theorem

```lean
OctonionicSphereEversion.sphere6_eversion
```

at `OctonionicSphereEversion.lean:134-140` states that there exists

\[
f:\mathbb R\to S^6\to\mathbb R^7
\]

which is smooth jointly in time and position, satisfies

\[
f_0(x)=x,\qquad f_1(x)=-x,
\]

and is an immersion at every time. This is the literal geometric existence
statement that was previously missing.

## 5. Verification

The following direct compiler checks pass under Lean 4.28.0:

```text
LEAN_NUM_THREADS=2 lake env lean \
  SphereEversion/Global/SphereOfRotation.lean -j2 -M4096
LEAN_NUM_THREADS=2 lake env lean \
  SphereEversion/Global/OctonionicCrossProduct.lean -j2 -M4096
LEAN_NUM_THREADS=2 lake env lean \
  SphereEversion/Global/OctonionicSphereEversion.lean -j2 -M4096
LEAN_NUM_THREADS=2 lake env lean \
  SphereEversion/Global/FrickeParameterizedEversion.lean -j2 -M4096
```

The aggregate `LEAN_NUM_THREADS=2 lake build SphereEversion` check also passes
all 2911 jobs, including the complex-time/Ricci-fiber module.

The first two verification modules print the axioms of 29 declarations. Every
checked declaration depends only on `propext`, `Classical.choice`, and
`Quot.sound`; none depends on `sorryAx`.

## 6. Fricke-equivariant path construction

`FrickeParameterizedEversion.lean:25-65` equips the open time interval with
the involution $t\mapsto1-t$ and centered coordinate $s(t)=2t-1$, proving

\[
s(1-t)=-s(t).
\]

At `:67-124`, the Cayley parameter

\[
p_N(t)=\frac{i}{\sqrt N}\frac{1+s(t)}{1-s(t)}
\]

is proved to lie in the upper half-plane and to satisfy

\[
p_N(1-t)=w_N(p_N(t)).
\]

The midpoint is fixed and maps to $i/\sqrt N$. The endpoints are excluded
from this affine chart because they map to the two cusps.

This is then attached to the actual geometric family, rather than retained as
a detached scalar. `PathConfiguration f` at `:126-151` consists of a pair
$(t,f_t)$ with an equality proof tying the immersion to its time. Its
reflection is $(t,f_t)\mapsto(1-t,f_{1-t})$ and is Lean-proved involutive.
The commuting square is `configurationProjection_equivariant` at `:153-164`.

Finally, `FrickeEversion` and `exists_frickeEversion` at `:166-192` package:

1. the smooth octonionic $S^6$ eversion;
2. immersion at every time;
3. the configuration involution;
4. its involutivity; and
5. exact Fricke equivariance of the modular parameter.

The additional verification file checks 23 declarations. Together with the
previous two audits, 52 declarations have only `propext`, `Classical.choice`,
and `Quot.sound`, with no `sorryAx`.

## 7. Exact remaining boundary

The Fricke-equivariant map is now exact on the **time-labelled configuration
path**. It is not yet proved intrinsic to an immersed map after forgetting its
time label. Such a descent requires

\[
f_t=f_u\quad\Longrightarrow\quad p_N(t)=p_N(u).
\]

`ProjectionDescends` at `FrickeParameterizedEversion.lean:194-204` records
this exact condition, and Lean proves it follows from injectivity of the
eversion as a path in the space of immersed maps. The upstream h-principle
does not supply that time-injectivity theorem, so an unlabelled-configuration
claim would still be an overstatement.

Even a Fricke-equivariant eversion would still not establish
`GoldenPrimeWaveResidualMatch`. The cofinal all-level Hecke/Kerr realization
and the two all-window energy/covariance limits remain the RH-strength analytic
obligation.

## 8. Complex time and Ricci-fiber descent

`ComplexTimeRicciFiber.lean` replaces the real time label by the geometric
nonzero fiber state

\[
\rho(z)=e^z\in\mathbb C^\times,
\qquad
\|\rho(z)\|=e^{\operatorname{Re}z}.
\]

Thus $\operatorname{Re}z$ is logarithmic Ricci scale, while
$\operatorname{Im}z$ is the periodic fiber phase. Fiber reflection is
$\rho\mapsto\rho^{-1}$ and Lean proves it is involutive and reciprocates the
scale. Defining

\[
\tau_N(z)=\frac{i}{\sqrt N}e^z
\]

gives the exact theorem

\[
\tau_N(-z)=w_N(\tau_N(z)).
\]

This formulation resolves the representative ambiguity: if $e^z=e^w$, then
$\tau_N(z)=\tau_N(w)$. In particular Lean proves the $2\pi i$ periodicity and
`complexTimeProjection_descends` without choosing a logarithm.

For descent all the way to the **bare unlabelled immersion**, the module now
defines `RicciFiberClock`. It asks for a fiber-scale observable of the immersed
map which is strictly collapsing along the path. Lean then proves
`timeInjective_of_ricciFiberClock` and, consequently,
`projectionDescends_of_ricciFiberClock`. Therefore Ricci flow closes the old
`ProjectionDescends` obligation exactly once its strictly collapsing fiber
scale is proved to be an observable of the actual h-principle immersion.

The new axiom audit checks 21 declarations. Combined with the preceding 52,
73 declarations use only `propext`, `Classical.choice`, and `Quot.sound`, with
no `sorryAx`. What is not yet supplied is a constructed `RicciFiberClock` for
the particular `sphere6_eversion` family; the complex fiber quotient itself is
unconditional.
