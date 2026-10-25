Two-Sheeted Universe, Analyticity and the Arrow of Time
Latham Boyle1 and Neil Turok1,2
1Perimeter Institute for Theoretical Physics, Waterloo, Ontario, Canada, N2L 2Y5
2Higgs Centre for Theoretical Physics, University of Edinburgh, Edinburgh, Scotland, EH8 9YL
(Dated: August 2021)
Our universe seems to be radiation dominated at early times, and vacuum energy dominated at
late times. When we consider the maximal analytic extension of this spacetime, its symmetries and
complex analytic properties suggest a picture in which spacetime has two sheets, exchanged by an
isometry which, in turn, picks a preferred (CPT-symmetric) vacuum state for quantum fields on
the spacetime. Previously [1, 2], we showed how this line of thought provides new explanations for
dark matter, the matter-antimatter asymmetry, the absence of primordial vector and tensor perturbations, and the phase of the primordial scalar perturbations; and additional testable predictions.
In this paper, we develop this picture in several respects and, in particular, point out that it also
provides a new explanation for why the thermodynamic arrow of time points away from the bang.
Introduction. Observations reveal that, seconds after the Big Bang, the universe was described by a highly
ordered state: a spatially-flat radiation-dominated FRW
metric (plus tiny gaussian, adiabatic, purely-growingmode scalar perturbations described by a nearly-scaleinvariant power spectrum) [3]. What is this profound clue
trying to tell us? The conventional interpretation is that
the radiation dominated era was preceded by an earlier
hypothetical epoch of accelerated expansion called inflation. However, for every property of the universe that
inflation claims to explain or predict, there are numerous published inflationary models that claim to explain
or predict the opposite. We worry that inflation may not
be a “good explanation” in the sense articulated in Ch. 1
of [4], and hope to find an alternative explanation that
is harder to vary.
In Refs. [1, 2], we began to explore a different approach.
Instead of imagining that the simple radiation-dominated
era we see was preceded by earlier unseen chaos that must
be cleaned up by inflation, we tried to take the observed
simplicity of the early universe at face value and suppose
that it extends all the way back to the bang, to explore
where that line of thought naturally leads. We found that
the maximally-extended spacetime so obtained has a new
reflection isometry around the bang, and that taking this
symmetry seriously yields elegant new explanations and
predictions for several observed properties of the early
universe, for the dark matter, and for the neutrino sector.
In this paper, we go further: in addition to being
radiation-dominated in the past, our universe will be vacuum energy dominated in the future. We start by studying the simplest cosmology of this type – a universe with
just radiation and vacuum energy – paying special attention to the structure (symmetries and complex-analytical
properties) of its maximal analytic extension, which we
regard as key clues. We then add matter, requiring it to
respect this structure. We point out that, in addition to
the features and predictions pointed out in [1, 2], this picture provides other insights, including a new solution to
an old problem: why the thermodynamic arrow of time
FIG. 1: The real solutions a(η). The solid (blue) curve shows
the solution for 3κ < √
4λr (the physically relevant case); and
the dashed (orange) curves show them for 3κ > √
4λr.
points away from the bang [5, 6].
The background spacetime. Consider the general
FRW line element
ds2 = a
2
(η)(−dη2 + γijdxi
dxj
) (1)
where γij is the metric on a maximally-symmetric space
of curvature κ. The Friedmann equation is
a˙
2
a
4
=
ρ
3
−
κ
a
2
(2)
where we have taken ~ = c = 8πG = 1 and a dot denotes
d/dη: ˙a = da/dη.
Since we would like to study the analytic behavior of
the scale factor as a → 0 (where radiation dominates) and
as a → ∞ (where vacuum energy dominates), we start
with the simplest model that has the correct asymptotic
behavior at both extremes – i.e. a universe which only
contains radiation and vacuum energy: ρ = r/a4 + λ,
where r and λ are positive constants.
Now the Friedmann equation reads:
a˙
2 =
1
3
(r − 3κa2 + λa4
). (3)
arXiv:2109.06204v1 [hep-th] 13 Sep 2021
2
FIG. 2: The two-sheeted universe. The conformal time η is
circular: as η increases, we move up the outer (a > 0) sheet
from the a = 0 to a = +∞, then back down the inner (a < 0)
sheet from a = −∞ to a = 0, and so on in a loop. The metric
gµν and tetrad e
a
are meromorphic, with a zero at the bang,
and a pole at dS ∞, and the map exchanging each point on the
outer sheet with its neighbor on the inner sheet sends a → −a
and is an isometry. The conformal metric geµν = a
−2
gµν and
tetrad ˜e
a = a
−1
e
a
are η-independent and non-singular.
Note that in the absence of radiation, the three options
for κ (positive, negative, and zero) just repesented 3 different ways to slice the same de Sitter (“dS”) solution;
but when we include radiation, these three options for κ
represent three physically distinct solutions.
Eq. (3) exhibits an interesting duality: setting a = 1/b,
we find
˙b
2 =
1
3
(rb4 − 3κb2 + λ), (4)
i.e., (3), with a → b and r ↔ λ.
The solution of (3) is
a(η) = α sn(βη, m), (5)
where sn(z, m) is a Jacobi elliptic function [7], m is either
root of the quadratic equation
(1 + m)
2
m
=
(3κ)
2
λr , (6)
and the constants α and β are given by
α =
r
r(1 + m)
3κ
, β =
r κ
(1 + m)
. (7)
The limit (3κ)
2/(λr) → 0 yields the κ = 0 solution.
The choice of roots m, α and β is just a convention:
for definiteness, when (3κ)
2 < 4λr (so m is complex)
we choose the root m in the upper half plane; and when
FIG. 3: The complex solution a(η), in the complex η plane,
for the physically relevant case (3κ)
2 < 4λr (not too curved).
We have marked the zeros with an “x”, and the poles with a
“+” or “−” depending on the sign of the residue. The solid
curves show the contours of |a(η)|; the vertical and horizontal
dotted lines show, respectively, where Re[a(η)] and Im[a(η)]
vanish; and the arrows indicate the direction (phase) of a(η)
in each of the regions enclosed by dotted lines.
(3κ)
2 > 4λr (so m is real) we choose the root m < 1 (and
imagine it to have an infinitessimal positive imaginary
part). Then α and β are fixed by taking √
z to have its
standard branch cut along the negative real axis.
Note that sn(z, m) is meromorphic in both z and m,
and doubly periodic in z: sn(z, m) = sn(z+nω+n
0ω
0
, m),
for n, n0 ∈ Z. The two periods ω and ω
0 point in different
directions in the complex plane (i.e. ω/ω0 ∈/ R) and are
given by ω = 4K and ω
0 = 2iK0
, where K ≡ K(m),
K0 ≡ K(1−m), with K(m) the complete elliptic integral
of the first kind [7]. Thus, we can think of sn(z, m) as
a periodic decoration or tiling of the complex z plane,
whose fundamental parallelogram has edges ω and ω
0
.
Alternatively, we can think of sn(z, m) as a function over
the toroidal Riemann surface formed by identifying the
opposite edges of this fundamental parallelogram. The
zeros of sn(z, m) are at z = 2nK + 2n
0
iK0 and the poles
are at z = 2nK + (2n
0 + 1)iK0
, with n, n0 ∈ Z.
The nature of the solution a(η) depends, first, on the
sign of the spatial curvature κ, and second, on whether
the universe is close to flat, (3κ)
2 < 4λr, or far from flat,
(3κ)
2 > 4λr. In all four cases, as we move along the real
η axis, the solution a(η) is also real, and the universe
described by a > 0 starts at η = 0 and ends at η = η∗,
where η∗ is given in the following table:
κ < 0 κ > 0
(3κ)
2 < 4λr iK0/β (2K−iK0
)/β
(3κ)
2 > 4λr iK0/β 2K/β
3
In the three cases satisfying (3κ) <
√
4λr, a(η) describes a universe that grows from a simple zero at η = 0
(the bang) to a simple pole at η = η∗ (dS asymptopia). In
the fourth case (3κ) >
√
4λr, corresponding to the lower
right-hand corner of the table, a(τ ) describes a universe
that grows from a simple zero at η = 0 (the bang) to a finite maximum size, before recollapsing to another simple
zero at η = η∗ (the crunch), while a(τ −iK0/β) describes
a universe that shrinks from a simple pole at η = 0 (past
dS asymptopia) to a minimum size, before re-expanding
to another simple pole at η = η∗ (future dS asymptopia).
These various solutions are shown in Fig. 1.
In all cases, the universe described by a(η) > 0 extends
from η = 0 to η = η∗, but the maximal analytic extension
of a(η) is periodic, with period 2η∗, and describes a twosheeted universe, with a > 0 on one sheet and a < 0 on
the other, and with a(η) odd under temporal reflection
across either the bang at η = (2n)η∗ or the dS boundary
at η = (2n+1)η∗ (n ∈ Z). We can visualize this as saying
that η is curled into a circle, with η and η+2η∗ identified,
so that the universe forms the two-sheeted cylinder shown
in Fig. 2, with an isometry that swaps adjacent points on
the inner and outer cylinder and sends a → −a.
Imaginary time and thermality. The analytic
structure of a(η) is shown in Fig. 3, for the physically
relevant cases where (3κ)
2 < 4λr (“close-to-flat”). As
evidence we should take this analytic structure seriously,
note the physical time t(η) = R η
0
a(η
0
)dη0
is given by
t =
α
β
m−1/2
ln 
dn(βη, m) − m1/2
cn(βη, m)
dn(0, m) − m1/2cn(0, m)

, (8)
where dn(z, m) and cn(z, m) are also Jacobi elliptic functions [7], and η may be complex. The integral R η
0
a(η
0
)dη0
depends on how the contour from η
0 = 0 to η
0 = η winds
around the poles of a(η
0
). This in turn corresponds to
the fact that the answer (8) depends on ln(z), which is
only defined modulo 2πi, so that t itself is only well defined modulo ∆t = 2πi(α/β)m−1/2 = 2πip
3/λ. But a
system whose time coordinate is only defined modulo an
imaginary shift t → t+ ∆t (or, in other words, whose t is
curled into a circle of circumference ∆t in the imaginary
time direction) corresponds to a system at finite temperature T = i/∆t. In this way, we precisely recover the
well-known expression for the de Sitter temperature
TdS = H/2π (9)
where H =
p
λ/3 is the asymptotic dS Hubble constant
(the reciprocal of the asymptotic dS radius).
Note the generality of this result: TdS is independent
of η, κ, or the radiation density, and determined by the
residue of a(η) at its pole, and hence by λ.
Matter and the arrow of time. Now let us add
matter. For simplicity, we study a massive scalar field ϕ
and leave the details of higher-spin fields to future work.
The equation of motion for ϕ is
− ϕ + ξRϕ + µ
2ϕ = 0 (10)
where the mass µ is a constant. For concreteness, we
consider the conformal coupling ξ = 1/6, which is most
natural [8, 9], but our conclusions apply for any value
of ξ, including minimal coupling ξ = 0. If we define
the η-independent conformal metric ˜gµν = a
−2
gµν and
corresponding field ˜ϕ = aϕ, Eq. (10) becomes
− ˜ϕ˜ +
1
6
R˜ϕ˜ + ˜µ
2ϕ˜ = 0 (11)
where ˜ and R˜ are the wave operator and Ricci scalar of
g˜µν, and ˜µ ≡ aµ is time-dependent: ˜µ = ˜µ(η).
We have seen that the analytically-extended background metric may be interpreted as a two-sheeted cylinder, with a reflection symmetry (through the bang or
through the dS boundary) which swaps adjacent points
on the two sheets (see Fig. 2). We regard this as a clue
to be taken seriously. We thus require that the matter
fields living on this background share its structure. In
particular, ˜ϕ should satisfy
ϕ˜(η, x) = ˜ϕ(η + 2η∗, x) (12)
(i.e. it lives on the cylinder shown in Fig. 2) and
ϕ˜(η, x) = ±ϕ˜(−η, x) (13a)
ϕ˜(η, x) = ±ϕ˜(2η∗ − η, x), (13b)
(i.e. it is even or odd under reflection through either the
bang or dS boundary: we explain how to resolve this
sign ambiguity below). Note that these conditions are
not independent: Eqs. (12) and (13a) imply Eq. (13b).
To see what the symmetries (12, 13) imply, let us examine the solutions of (11). For our purposes, it is sufficent
to solve (11) near the bang and the dS boundary, where
the gravitational backreaction of ϕ can be neglected. [20]
Near the bang, where radiation dominates, we can neglect the vacuum energy and spatial curvature of the metric, so a(η) = (r/3)1/2η, and ˜ϕ is a linear combination of
terms of the form ˜ϕk(η)exp(ik · x), where
ϕ¨˜k + (k
2 +
r
3
η
2µ
2
) ˜ϕk = 0, (14)
with k
2 = k · k, and the general solution is
ϕ˜k = c+Dp(γη) + c−Dp(−γη), (15)
where Dp(z) is the parabolic cylinder function [13], c± are
constants, p ≡ −1
2 + i
p
3/r k
2
2µ
, and γ ≡ e
−iπ/4
(
4r
3
µ
2
)
1/4
.
Near the dS boundary, where vacuum energy dominates, we can neglect the radiation and spatial curvature
of the metric, so a(η) = 1/H(η∗ − η), and ˜ϕ is a linear
combination of terms ˜ϕk(η)exp(ikx), where
ϕ¨˜k + (k
2 +
µ
2
H2(η∗ − η)
2
) ˜ϕk = 0, (16)
4
with the general solution
ϕ˜k = (k(η∗−η))1/2
[c1Jν(k(η∗−η))+c2Yν(k(η∗−η))] (17)
where Jν(z) and Yν(z) are Bessel functions [13], c1 and
c2 are constants, and ν ≡
1
2
(1 − 4m2/H2
)
1/2
.
From these solutions, we see a crucial difference between the behavior at the bang and at the dS boundary.
At the bang, ˜ϕk remains analytic (ϕk = a
−1ϕ˜k remains
meromorphic), and may be analytically continued across
it. For this analytic continuation to be compatible with
the reflection symmetry (13), ˜ϕ must satisfy the following
boundary condition (“b.c.”) at the bang:
ϕ˜(0, x) = ±ϕ˜(0, x), (18a)
ϕ˜˙(0, x) = ∓ϕ˜˙(0, x). (18b)
By contrast, ˜ϕ is not analytic at the dS boundary, and
cannot be analytically extended across it, so it does not
satisfy a corresponding b.c. there.
The fact that basic considerations of symmetry and analyticity force all fields to satisfy a restrictive boundary
condition at one end of spacetime (the bang) but not at
the other end (the dS boundary) is striking. It seems
to suggest a fundamental new explanation for why the
thermodynamic arrow of time (i.e. the direction in which
entropy increases) points away from the bang.
The upper (lower) sign in (18) corresponds to a Neumann (Dirichlet) b.c. for ˜ϕ at the bang. This is closely
related to the b.c. at the boundary of anti de Sitter
(AdS) spacetime [14, 15]: there too, if one conformally
maps the spacetime to a portion of the infinite static
(Einstein) cylinder, one finds a simple reflecting (Neumann or Dirichlet) b.c. for the field ˜ϕ. In fact, the AdS
b.c.s were originally derived [14] by mapping AdS to a
portion of the static Einstein cyclinder, and then noting
that it could be analytically extended to form a twosheeted spacetime, with a natural Z2 symmetry relating
the sheets. Of course, this closely parallels our derivation, but with some noteable differences: in the AdS case,
one analytically continues in the radial direction, and the
resulting b.c.s make the AdS boundary an ordinary mirror (a timelike surface which reflects radially); while in
our case, one analytically continues in the time direction,
and the resulting b.c.s make the bang an exotic mirror
(a spacelike surface which reflects in the time direction).
For a canonical scalar field, it seems most natural to
choose the lower sign in (18) at the bang, so that ˜ϕ and
ϕ = a
−1ϕ˜ satisfy Dirichlet and Neumann boundary conditions, respectively, since in this case ˜ϕ and ϕ both remain finite and analytic at the bang, consistent with the
assumption of small gravitational back reaction.
The ± option in (18) also appears in the b.c.s for higher
spin fields (as in the AdS case [15, 16]). Since a(η) is
odd under η → −η, we can infer right choice for the
tetrad: the conformal tetrad ˜e
a
µ
(with ηabe˜
a
µ
e˜
b
ν = ˜gµν)
satisfies a Neumann b.c. (or, equivalently, the symmetric condition ˜e
a
µ
(η, x) = ˜e
a
µ
(−η, x)) while the physical
tetrad e
a
µ = ae˜
a
µ
(with ηabe
a
µ
e
b
ν = gµν) satisfies a Dirichlet b.c. (or, equivalently, the anti-symmetric condition
e
a
µ
(η, x) = −e
a
µ
(−η, x)). As shown in [1], this condition successsfully explains: (i) the absence of primordial vector perturbations; (ii) the absence of primordial
“decaying-mode” scalar and tensor perturbations (which
synchronizes the scalar perturbations, explaining the observed oscillations in the CMB temperature spectrum
and their phases); and (iii) the fact that bang seems to be
a particularly mild singularity (a “Weyl singularity” – a
non-singular conformal metric times an overall conformal
factor a(η) which momentarily passes through zero).
Remarks. (i) In a forthcoming paper, we present
a mechanism for generating the observed scale-invariant
scalar perturbations in this framework [17].
(ii) In our picture, instead of thinking of the universe
evolving through the bang, we can think of the bang as
a spacelike mirror – a surface of reflection symmetry. As
with an electromagnetic mirror, we can either think of the
bang as boundary of spacetime, satisfying special boundary conditions, or else (by the method of images), we can
think of a mirror universe on the “other side” of the bang.
(iii) One might worry that, in deriving (5), we dropped
the only term in the Friedmann equation (the matter density ∝ a
−3
) that is odd under a → −a, while all other
terms are even. Would including this term spoil the symmetry? No: if the matter fields satisfy the condition (18)
then, far from the bang, the matter density is actually
∝ |a|
−3
(which is even under a → −a); while near the
bang it remains perfectly analytic.
(iv) We saw that the solution (17) generally has an essential singularity near the dS boundary. The exception
is when the field is massless (µ = 0), in which case (17)
remains analytic at the dS boundary [21]. This leaves
open the possibility that massless fields might obey a
boundary condition there too, which would quantize the
allowed comoving wavenumbers for massless fields [17].
(v) It is natural to speculate that our classical symmetry conditions e
a
µ
(−η, x) = −e
a
µ
(η, x) and ϕ(−η, x) =
ϕ(η, x) (along with analogous conditions for the various
other fields) follow from a path integral formulation in
which only paths satisfying these conditions are allowed
[22]. This suggests a natural wavefunction of the universe: namely, that the amplitude for a given spacelike 3-configuration of the geometry and matter fields
is the path integral over all appropriately symmetric 4-
configurations ending on the given 3-configuration.
Acknowledgements. Research at Perimeter Institute is supported by the Government of Canada, through
Innovation, Science and Economic Development, Canada
and by the Province of Ontario through the Ministry
of Research, Innovation and Science. The work of NT
is supported by the STFC Consolidated Grant “Particle
Physics at the Higgs Centre.”
5
[1] L. Boyle, K. Finn and N. Turok, “CPT-Symmetric Universe,” Phys. Rev. Lett. 121, no.25, 251301 (2018)
doi:10.1103/PhysRevLett.121.251301 [arXiv:1803.08928
[hep-ph]].
[2] L. Boyle, K. Finn and N. Turok, “The Big Bang, CPT,
and neutrino dark matter,” [arXiv:1803.08930 [hep-ph]].
[3] P. A. R. Ade et al. [Planck Collaboration], “Planck 2015
results. XIII. Cosmological parameters,” Astron. Astrophys. 594, A13 (2016) doi:10.1051/0004-6361/201525830
[arXiv:1502.01589 [astro-ph.CO]].
[4] D. Deutsch, The Beginning of Infinity: Explanations that
Transform the World, Penguin Books (2011).
[5] R. Penrose, ”Singularities and time-asymmetry,” in General Relativity: An Einstein Centenary Survey, edited
by S. W. Hawking and W. Israel (Cambridge University
Press, Cambridge, 1979).
[6] R. Penrose, The road to reality: A complete guide to the
laws of the universe, Random house (2005).
[7] M. Abramowitz and I. A. Stegun, Handbook of Mathematical Functions (1964).
[8] R. Penrose, “Conformal Treatment of Infinity,” in Relativity, Groups and Topology, Eds. C. DeWitt and B.S. DeWitt, Gordon and Breach, London (1964); republished as
Gen. Rel. and Grav. 43, 901 (2011) doi:10.1007/s10714-
010-1110-5.
[9] C. G. Callan, Jr., S. R. Coleman and R. Jackiw, “A New
improved energy - momentum tensor,” Annals Phys. 59,
42-73 (1970) doi:10.1016/0003-4916(70)90394-5
[10] N. D. Birrell and P. C. W. Davies, Quantum fields in
curved space, Cambridge University Press (1984).
[11] V. Mukhanov and S. Winitzki, Introduction to quantum
effects in gravity, Cambridge University Press (2007).
[12] E.T. Whittaker, G.N. Watson, A course of modern analysis, Cambridge University Press (1952), Ch. 6
[13] M. Abramowitz and I. A. Stegun, Table of Integrals, Series and Products, 7th Edition.
[14] S. J. Avis, C. J. Isham and D. Storey, “Quantum Field
Theory in anti-De Sitter Space-Time,” Phys. Rev. D 18,
3565 (1978) doi:10.1103/PhysRevD.18.3565
[15] P. Breitenlohner and D. Z. Freedman, “Stability in
Gauged Extended Supergravity,” Annals Phys. 144, 249
(1982) doi:10.1016/0003-4916(82)90116-6 1497 citations
counted in INSPIRE as of 27 Jun 2021
[16] S. W. Hawking, “The Boundary Conditions for Gauged
Supergravity,” Phys. Lett. B 126, 175-177 (1983)
doi:10.1016/0370-2693(83)90585-3
[17] L. Boyle and N. Turok, in preparation (2021).
[18] P. Horava and E. Witten, Nucl. Phys. B 460, 506-524
(1996) doi:10.1016/0550-3213(95)00621-4 [arXiv:hepth/9510209 [hep-th]].
[19] P. Horava and E. Witten, Nucl. Phys. B 475, 94-114
(1996) doi:10.1016/0550-3213(96)00308-2 [arXiv:hepth/9603142 [hep-th]].
[20] More generally, the solution ˜ϕ is an arbitrary linear combination of separable solutions ˜ϕk(η)ψk(x), where ψk(x)
is an eigenfunction of γ
ij∇˜ i∇˜ j ; and, if we neglect the
gravitational backreaction of ϕ, so that a(η) is given
by (5), then (11) becomes the Lam´e equation for ˜ϕk(η),
which can be solved in terms of Lam´e functions [12].
[21] The fact that both massless and massive solutions are
analytic at the bang, while only massless solutions are
analytic at the dS boundary is due, physically, to the
fact that both massless and massive particles reach the
bang in finite proper time, while only massless particles
reach the dS boundary in finite proper time.
[22] In this picture, the bang may alternatively be thought of
as a kind of spacelike orbifold boundary, with some similarity to the timelike orbifold boundaries which appear
in constructions like those in [18, 19].