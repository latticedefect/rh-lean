# Experiment OB-03 — real-timelike ISCO control

**Date:** 2026-09-09  
**Verdict:** this is an **out-of-scope negative control**, not a test of the thesis's projected
orbit construction. It fails only the ordinary unprojected real-Lorentzian reading of
$r_{\rm ISCO}/a=49$ in the specified symmetric retrograde timelike sector. The orbit at $r/a=49$ is
timelike and circular, but it is unbound and radially unstable. Its tested
non-cyclic transverse modes are locally stable. Other normalisations, other
momentum sectors, and global nonexistence of an eight-dimensional ISCO are
**NOT TESTED**.  In particular, this calculation does not test the thesis's complex-time
construction: it neither complexifies the Myers--Perry action nor specifies an integration
contour and its contour-restricted stability form.

## Relation to the projected and complex-time receipts

The corpus search does find complex time already implemented.  Receipt
`40_orbit_b_split_complex_time.sage` evaluates complex-time partition functions of Brandt
eigenmodes; Receipt 193 checks $t=-i\beta$ for a stationary grand generator; and Receipt 196
applies $W=\operatorname{diag}(1,1,1,i)$ to projected moment tensors.  These are genuine
complex-time calculations. The orbit scaffold, however, is the ordinary four-dimensional BPT
geometry assigned to the cell's $3+1$ projected sector, not a complex timelike orbit of the
unprojected $D=8$ metric. Therefore the present failure is a control on the interpretation and
does not test the projected BPT claim. What remains is the physical derivation of the projected
metric/action from the exact lattice and moment projection.

## Scope and prior checks

This is the bounded follow-up to OB-01 and OB-02. It does not redo those
experiments. OB-01 already supplies the exact four-dimensional BPT control;
OB-02 already rejects $r=16$ in its registered collective null sector and
three normalisations.

The required pre-build corpus search used the mathematical terms
`Myers-Perry`, `Kerr`, `geodesic`, `timelike`, `circular orbit`, `photon orbit`,
`ISCO`, `innermost stable`, `equal spin`, and `Hamilton-Jacobi` across
`SpherePacking/`, its vendored Mathlib, and the sibling `ClassicalRH/`,
`RiemannHypothesis/`, and `PrimeNumberTheoremAnd/` trees. No higher-dimensional
timelike circular-orbit or stability development was found there. The contextual
lattice foundation remains
`SpherePacking/Dim8/E8/Basic.lean` and
`SpherePacking/Dim8/E8/Packing.lean`. The existing project-side arithmetic
scaffold is `lean/Framework/Substrate/KerrOrbitStructure.lean` and
`lean/Framework/Substrate/KerrExtremalityGolden.lean`; neither formalises the
Myers-Perry geodesic equations. The metric calculation below therefore stands
on Myers's published metric rather than fabricating a Lean dependency.

The current original Chapter 4 and the OB-01/02 Sage, text, and JSON receipts in
`/Users/tbids/Projects/New Physics/` were read without editing that checkout.
The older square-generating script
`04_substrate/sage/15_elser_sloane_rotation_brandt_spectrum.sage` assigns the
square, while `07_mass_spectrum/sage/_out/54_myers_perry_orbits.txt` tabulates
it; neither solves a timelike stability problem.

## Metric, sector, and conserved quantities

Use the asymptotically flat even-dimensional Myers-Perry metric of
[@myersperry1986], in the explicit conventions of
[Myers's equations (11)–(13)](https://arxiv.org/html/1111.1903v1), with
$D=8$, $a_1=a_2=a_3=a=1$,

\[
r_h/a=1/\sqrt5,
\qquad
\mu/a^5=\frac{216\sqrt5}{125},
\qquad
\Delta=(r^2+a^2)^3-\mu r.
\]

The radius convention is fixed before evaluation as $x=r/a$. Thus the tested
hypothesis is $x=49$, not $r/r_h=49$ or $r/\mu^{1/5}=49$.

Reverse the source azimuths, $\psi_i=-\phi_i$. Select

\[
\alpha=0,
\qquad
\mu_1^2=\mu_2^2=\mu_3^2=\frac13,
\qquad
d\psi_1=d\psi_2=d\psi_3=d\psi .
\]

This is the fixed set of the unpaired-axis reflection and the permutations of
the three equal-spin planes, so it is a consistent geodesic sector. The
negative-$\Omega_\psi$ branch is retrograde relative to the horizon and is the
higher-dimensional analogue relevant to the four-dimensional $r/M=9$
retrograde square.

The conserved specific quantities are

\[
E=-p_t,
\qquad
p_{\psi_1}=p_{\psi_2}=p_{\psi_3}=L/3,
\qquad
L=\sum_i p_{\psi_i}.
\]

At $\alpha=0$, set $A=r^2+a^2$ and

\[
C(r)=\frac{\mu A}{r\Delta}.
\]

Inverting the $t,\psi_i$ metric block gives the fixed-momentum radial
potential

\[
g_{rr}\dot r^2+U(r;E,L)=0,
\qquad
U=1-E^2+\frac{L^2}{A}
-C(r)\left(E-\frac{aL}{A}\right)^2.
\]

A circular timelike orbit must satisfy $U=U_r=0$ and have negative tangent
norm $N<0$. Radial stability requires $U_{rr}>0$; marginal stability, hence
an ISCO candidate, requires $U_{rr}=0$, with all derivatives taken at fixed
$(E,L)$. Boundness relative to infinity requires $E<1$.

## Transverse criterion

For deviations out of the symmetric fixed set write

\[
\mu_i^2=(1-\alpha^2)y_i,
\qquad
y_1=\frac13+u,
\quad y_2=\frac13+v,
\quad y_3=\frac13-u-v,
\]

and hold $E$ and the three individual $p_{\psi_i}=L/3$ fixed. The angular
effective potential is

\[
U_{\rm ang}=1-E^2+
\sum_{i=1}^3\frac{(L/3)^2}{A(1-\alpha^2)y_i}
-\frac{\mu r}{F\Delta}
\left(E-\frac{aL}{A}\right)^2,
\qquad
F=\frac{r^2+a^2\alpha^2}{A}.
\]

The transverse test is positive semidefiniteness of the Hessian in
$(\alpha,u,v)$. The azimuthal phase coordinates are cyclic Killing directions
and give neutral symmetry modes. At the symmetric point the three non-cyclic
Hessian eigenvalues are

\[
2\left[\frac{L^2}{A}+C\frac{a^2}{r^2}
\left(E-\frac{aL}{A}\right)^2\right],
\qquad
\frac{6L^2}{A},
\qquad
\frac{18L^2}{A}.
\]

## Numerical result

The calculation uses 200-bit Sage reals and tolerance $10^{-40}$. At
$r/a=49$ on the retrograde branch it finds

\[
\begin{aligned}
a\Omega_\psi&=-3.77178175374412293\times10^{-6},\\
E&=1.00000001025212020,\\
L/a&=-0.00905983365667606295,\\
N&=-0.999999952160810412,\\
|U|&<10^{-40},\\
|U_r|&<10^{-40},\\
U_{rr}&=-8.53399406562836294\times10^{-11}.
\end{aligned}
\]

Thus timelikeness and circularity **PASS**, but boundness, radial stability, and
radial marginality **FAIL**. The transverse Hessian eigenvalues are

\[
6.83549201550511801\times10^{-8},\quad
2.05030605878368931\times10^{-7},\quad
6.15091817635106794\times10^{-7},
\]

all positive, so the local transverse test **PASSES**. The inverse-block control
has residual below $10^{-40}$, and the analytic transverse Hessian agrees
with the directly differentiated matrix to the working precision. The exact
four-dimensional BPT marginal-stability polynomial at $r/M=9$ remains the
sign/convention control and **PASSES**.

A registered finite control samples 401 logarithmically spaced retrograde
timelike circular orbits from just outside the OB-02 photon radius
$r/a=1.74709044776679256$ to $r/a=10^4$; every sampled value has
$U_{rr}<0$. This supports, but does not prove, absence of a retrograde ISCO in
that interval. No global nonexistence theorem is claimed.

## Exact ready-to-integrate Chapter 4 block

Replace the current deferred OB-03 subsection with the following block; leave
the original checkout untouched until integration by the parent task.

```markdown
#### Experiment OB-03 — Test of the proposed eight-dimensional ISCO radius {#sec:experiment-ob-03}

**Computational experiment, 2026-09-09 — real-Lorentzian control only; FAIL for
$r_{\rm ISCO}/a=49$ as an ordinary timelike ISCO in the tested sector.** Use the asymptotically flat
even-dimensional Myers–Perry metric [@myersperry1986], explicitly in the
conventions of [Myers's equations (11)–(13)](https://arxiv.org/html/1111.1903v1),
with $D=8$, $a_1=a_2=a_3=a=1$,
$r_h=1/\sqrt5$, and
$\mu=(r_h^2+1)^3/r_h=216\sqrt5/125$. The radius convention is fixed as
$x=r/a$, so the tested square is $x=49$.

Reverse the source azimuths, $\psi_i=-\phi_i$, and choose the symmetric
retrograde timelike sector

\[
\alpha=0,\qquad \mu_i^2=1/3,\qquad
d\psi_1=d\psi_2=d\psi_3,\qquad \Omega_\psi<0.
\]

This is the fixed set of the unpaired-axis reflection and permutations of the
three equal-spin planes, hence a consistent geodesic sector. Fix the conserved
specific energy and individual angular momenta as
$E=-p_t$ and $p_{\psi_i}=L/3$. With
$A=r^2+a^2$, $\Delta=A^3-\mu r$, and
$C=\mu A/(r\Delta)$, inversion of the $t,\psi_i$ metric block gives

\[
g_{rr}\dot r^2+U(r;E,L)=0,\qquad
U=1-E^2+\frac{L^2}{A}
-C\left(E-\frac{aL}{A}\right)^2.
\]

A timelike circular orbit requires $N<0$ and $U=U_r=0$. At fixed
$(E,L)$, radial stability requires $U_{rr}>0$, while marginal stability
requires $U_{rr}=0$. Boundness relative to infinity requires $E<1$.
Transverse stability is tested at fixed $E,p_{\psi_i}$ using the Hessian in
the unpaired direction $\alpha$ and the two independent redistributions of
the direction cosines; the azimuthal phase directions are neutral Killing
modes.

At $r/a=49$, 200-bit Sage arithmetic gives

\[
\begin{aligned}
a\Omega_\psi&=-3.77178175374412293\times10^{-6},&
E&=1.00000001025212020,\\
L/a&=-0.00905983365667606295,&
N&=-0.999999952160810412,\\
|U|&<10^{-40},&
|U_r|&<10^{-40},\\
U_{rr}&=-8.53399406562836294\times10^{-11}.&&
\end{aligned}
\]

The candidate therefore **passes** timelikeness and circularity but **fails**
boundness, radial stability, and the marginal-stability condition. Its three
non-cyclic transverse Hessian eigenvalues are positive,
$6.83549\times10^{-8}$, $2.05031\times10^{-7}$, and
$6.15092\times10^{-7}$, so the tested transverse modes are locally stable.
The proposed orbit fails specifically because it is a radial maximum of $U$,
not an ISCO. *[computation]*.

A finite control found $U_{rr}<0$ at 401 logarithmically spaced retrograde
timelike circular orbits from just outside $r/a=1.74709044776679256$ to
$r/a=10^4$. This is not a proof that no ISCO exists in the full
eight-dimensional geometry. Other radius normalisations, unequal momenta, and
other geodesic sectors are **not tested**. The verdict is therefore exactly:
the real-timelike identification $r_{\rm ISCO}/a=49$ fails in the registered
symmetric retrograde sector; no global nonexistence claim is made, and no complex-time saddle is
tested.

**Reproducibility.** From `thesis_final/`, run
`sage 04_substrate/sage/orbital_bridge_ob03_timelike_isco_2026_09_09.sage`.
The saved receipts are
`04_substrate/sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.txt` and
`04_substrate/sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.json`.
```

## Artifacts

- `thesis_final/04_substrate/sage/orbital_bridge_ob03_timelike_isco_2026_09_09.sage`
- `thesis_final/04_substrate/sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.txt`
- `thesis_final/04_substrate/sage/_out/orbital_bridge_ob03_timelike_isco_2026_09_09.json`
