EMBEDDINGS OF THE STANDARD MODEL IN E8
ROBERT ARNOTT WILSON
Abstract. I present a modified version of the Manogue–Dray–Wilson ‘octions’ model of elementary particles, that overcomes some of the objections to
that model that have been raised. In particular, I restore the compactness of
the Standard Model gauge group, and show how the symmetry-breaking of the
weak SU(2) relates to the symmetry-breaking between the three generations
of elementary fermions.
In the process of attempting to implement a Dirac equation for three generations of fermions simultaneously, it turns out that some parts of the E8
model are not required for the Standard Model, which is entirely contained in
the subalgebra so(7, 3). In particular a re-interpretation of the Dirac spinors
allows us to interpret part of the model as quantum gravity, which is then compared to General Relativity. The general structure of the model shows that the
mixing angles depend on masses, and that the masses emerge from quantum
interactions with the dynamic background spacetime (vacuum). Some sample
calculations are given to support these predictions.
1. Introduction
In [1] an embedding of the Standard Model (SM) of Particle Physics into the
real Lie algebra of type E8(−24) was proposed. One of the main objections to this
model is that the compact SU(3) colour symmetry group has been replaced by the
split real form SL(3, R). It is argued in the paper [1] that the complex structure
of the spinors allows one to effectively switch between different real forms, so that
this discrepancy is unimportant.
On the other hand, purists would argue [2] that it is of the essence in Yang–Mills
theories that the gauge group is compact, and would therefore reject this model as
unphysical. The argument in a nutshell is that gauge bosons must be represented
by anti-Hermitian matrices (mathematicians’ convention), and therefore generate
a compact Lie group. A non-compact gauge group would have gauge fermions
instead, which is normally regarded as a contradiction in terms. It is not considered
physically reasonable for three of the gluons to be bosons and the other five to be
fermions.
It is in fact quite straightforward to modify the model to repair this defect. Instead of splitting the group Spin(7, 3) into Spin(4)⊗Spin(3, 3) and then restricting
Spin(4) to SU(2) and Spin(3, 3) to SL(3, R), we split it as Spin(1, 3) ⊗ Spin(6),
and restrict from Spin(1, 3) to Spin(3) = SU(2) and from Spin(6) to SU(3), thus
solving the basic problem. There are, however, some additional technicalities that
need to be addressed, which is the main purpose of this paper. Before we embark
on this, we examine the various options in order to demonstrate that we really have
no choice.
Date: First draft: 20th July 2025. This version: 28th July 2025.
1
arXiv:2507.16517v2 [hep-ph] 28 Jul 2025
2 ROBERT ARNOTT WILSON
2. The landscape of E8 models
Amongst the various E8 models that have been proposed recently [1, 3, 4, 5],
there is a consensus that a restriction to D8 is first required, in order to separate
bosons from fermions, and that a further restriction from D8 to D5 +D3 is required
in order to separate the gauge group (D5) from the spin symmetries (D3). There
is also a consensus that the required real form of E8 is E8(−24), which contains
Spin(12, 4) as the appropriate real form of D8.
On the other hand, there is no consensus about the appropriate real form of the
splitting into D5 + D3 among the five available options:
Spin(10) ⊗ Spin(2, 4)
Spin(9, 1) ⊗ Spin(3, 3)
Spin(8, 2) ⊗ Spin(4, 2)
Spin(7, 3) ⊗ Spin(5, 1)
Spin(6, 4) ⊗ Spin(6)(1)
We can surely eliminate the third case, because Spin(8, 2) does not contain the
gauge group SU(3) × SU(2) of the nuclear forces, and we can eliminate the last
one, because Spin(6) does not contain the Lorentz group Spin(3, 1).
The other three cases all contain SU(3)×SU(2) via a splitting of D5 into D3+D2:
Spin(6) ⊗ Spin(4) ⊂ Spin(10)
Spin(6) ⊗ Spin(3, 1) ⊂ Spin(9, 1)
(2) Spin(6) ⊗ Spin(1, 3) ⊂ Spin(7, 3).
The first case here is the original Georgi SO(10) GUT from 1974, combined with
Penrose twistors [6, 7] acted on by Spin(2, 4), as an extension of the Dirac spinors.
In some sense this is the ‘obvious’ case to look at, but after 50 years this model
has not lived up to its initial promise. The second case is studied in [5], where
the group Spin(3, 3) is used to model three generations, by extending the energy
coordinate from one to three degrees of freedom. The Spin(7, 3) case is studied in
[1], but with a different real form of the splitting D3 + D2, that is not consistent
with the SM:
(3) Spin(3, 3) ⊗ Spin(4) ⊂ Spin(7, 3).
The key to choosing the correct option is to choose an appropriate copy of U(1)
to define a complex structure. In the SO(10) GUT, a choice of U(1) breaks the
symmetry to U(5) and reduces to the Georgi–Glashow SU(5) GUT [8]. But this
model predicts proton decay, which has never been observed, so we can rule out
this case. In the other two cases, U(1) can only act on 8 of the 10 real coordinates,
leading to the groups
U(4) ⊗ Spin(1, 1) ⊂ Spin(9, 1)
U(3, 1) ⊗ Spin(1, 1) ⊂ Spin(7, 3)(4)
Both of these can be considered as variants of the Pati–Salam model [9], in which
the three-colour SU(3) symmetry is extended to include a fourth colour for leptons.
The first is closer to the original, in which there are gauge bosons that mix the
leptons and quarks. Such mixing is not observed, however, so this model can be
ruled out also.
EMBEDDINGS OF THE STANDARD MODEL IN E8 3
In the second case, on the other hand, there are no such gauge bosons, and the
qualitative distinction between leptons and quarks is maintained. Indeed, SU(3, 1)
makes a clear distinction between three ‘spacelike’ colours for quarks, and one
‘timelike’ colour for leptons. However, the embedding of SU(3, 1) in Spin(7, 3) does
not really support this four-colour interpretation. Instead it supports a splitting
into 7 spacelike ‘colours’, and three timelike ‘generations’. The symmetry-breaking
down to SU(3, 1) then breaks the colour symmetry to 1 + 2 × 3, and breaks the
generation symmetry to 1 + 2.
This gives us an appropriate choice of electromagnetic U(1), which splits in
the Standard Model into a hypercharge U(1)Y and the third component of weak
isospin. The latter breaks the symmetry of Spin(3) down to Spin(2), while the
former breaks the symmetry of Spin(7) down to U(3). The centralizer of U(1)Y is
U(3) ⊗ Spin(1, 3)(5)
whose compact part is exactly the gauge group of the Standard Model. We also
have Spin(1, 3) = SL(2, C) as the complexification of Spin(3) = SU(2), which is
what is used in the SM to give mass to the mediators of the weak interaction.
At this point we have completed our survey of the landscape, and come to the
conclusion that there is a unique physically plausible embedding of the Standard
Model in E8(−24). We even have a choice between regarding hypercharge as fundamental, in which case we obtain the unbroken gauge group of the SM, including
a complex gauge group for the weak force, or regarding charge as fundamental, in
which case the symmetry group is instead a complex scalar plus SU(3, 1).
3. Variants of the Dirac algebra
It is usual in particle physics to regard hypercharge as more fundamental than
charge, but the opposite is true in classical physics. In the interests of explaining the
emergence of classical physics from quantum physics, or of quantisation of gravity,
or unification, it may therefore be more useful to switch back to thinking of charge
as more fundamental, and regarding the charged electrons as being fundamentally
different from the uncharged neutrinos. In this case, we need to investigate the
structure of Spin(7, 3) from the point of view of the subgroup SU(3, 1), rather
than the SM gauge group.
It is straightforward to calculate the splitting of the adjoint representation of
Spin(7, 3) under SU(3, 1). In addition to the 15-dimensional adjoint of SU(3, 1)
itself, there are 15 complex dimensions, which split into complex irreducibles as
4 + 6 + 4 + 1. On further restriction to SO(3, 1), the 4s become Lorentz vectors,
and the 6 becomes a Lorentz adjoint representation. In other words, we have
a representation of the Lorentz group looking very much like the complex Dirac
algebra without the scalars. However, the algebraic structure of the Lie algebra
so(7, 3) is very different from the algebraic structure of the complex Clifford algebra
Cℓ(3, 1). In particular, the complex scalars of Cℓ(3, 1) are replaced in so(7, 3)
by the adjoint representation of SU(3, 1), which contains 9 gauge bosons, that
are identified in the SM as the photon plus 8 gluons. It also contains 6 gauge
fermions, that have no electric charge, and must therefore be three neutrinos and
three antineutrinos. Because the Dirac equation has to be written in terms of the
quotient space so(7, 3)/su(3, 1), these neutrinos have zero Dirac mass, although
they could conceivably have some other type of mass.
4 ROBERT ARNOTT WILSON
With this interpretation, we have identified the algebra su(3, 1) with a complete
set of particles that have zero Dirac mass, and we can interpret these particles as
forming a quantum vacuum. The Dirac algebra on top of this extends this basic
vacuum to include pair creation and annihilation as well. However, these particles
have no momentum or energy at this stage, so they must acquire these properties
from somewhere else, perhaps from the remaining group Spin(5, 1). The adjoint
representation of the latter splits as 4 + 6 + 4 + 1 real representations under the
Lorentz group Spin(3, 1). Thus we have another type of Dirac algebra here, this
time real rather than complex.
There is therefore a big question as to what, if anything, is the relationship between these two ‘Dirac algebras’, and what, if anything, is the relationship between
the Lorentz group SO(3, 1) inside Spin(7, 3), and the Lorentz group Spin(3, 1)
inside Spin(5, 1)? Is there an abstract definition of momentum and energy in
Spin(3, 1) independent of matter inside Spin(7, 3), or can we only define momentum and energy in relation to the ambient matter, using the subgroup SO(3, 1)
of Spin(7, 3)? Common sense says we can only define momentum with respect to
matter, rather than intrinsically, which implies that Spin(5, 1) has nothing to do
with momentum, and therefore has nothing to do with the Dirac equation.
To understand these questions better, and perhaps answer them, we need to do
some detailed calculations. We use the same notation as in [1], in which the 16
coordinates of the natural representation of SO(12, 4) are labelled by 8 octonions
1, i, j, k, l, il, jl, kl and 8 split octonions U, I, J, K, L, IL, JL, KL. Generators for the
individual copies of SO(2) and SO(1, 1) acting on two coordinates are called XaB
if a is an octonion and B is a split octonion, and Da,b or DA,B if both coordinates
are of the same type. Occurrences of 1 and/or U are omitted in the notation if no
confusion can result.
We keep the same complex structure from [1], defined by X1 acting on the
2-space spanned by 1 and U, but move Spin(3, 1) to I, J, K, L, so that colour
SU(3) can act on i, j, k, il, jl, kl as three complex coordinates, and weak SL(2, C)
acts on l, IL, JL, KL. Effectively, then, l represents the hypercharge, and IL, JL
and KL can be identified as the three components of weak isospin. Alternatively,
we may wish to choose our notation so that IL + JL + KL is the conventional
third component of weak isospin, so that permutations of IL, JL and KL can
induce generation symmetries on the elementary fermions. Either way, the first
two components of weak isospin are used for the generation symmetry.
Generators for Spin(5, 1) acting on the six coordinates 1, U, I, J, K, L can be
chosen analogous to the Dirac matrices as follows:
γ1 → DI ,
γ2 → DJ ,
γ3 → DK,
γ0 → DL,
(6) iγ5 → X1.
In particular, there is no scalar i, and no analogue of γ5, only the pseudoscalar iγ5
(which is nevertheless a Lorentz scalar, so could still be used for the mass term
in a variant of the Dirac equation). The Lorentz transformations themselves are
generated by DI,L, DJ,L and DK,L, and linear combinations of these. The grading
EMBEDDINGS OF THE STANDARD MODEL IN E8 5
of the Clifford algebra can be expressed as follows:
1 : DI , DJ , DK, DL
2 : DI,J , DJ,K, DK,I , DI,L, DJ,L, DK,L
3 : XI , XJ , XK, XL
(7) 4 : X1
It is also possible to swap the degree 1 and degree 3 parts of the algebra, if desired.
Similar generators for Spin(7, 3) can be obtained by choosing a suitable copy
of SO(3, 1) inside SU(3, 1), for example choosing Lorentz scalars l and KL, and
Lorentz vectors
i, j, k, IL
(8) il, jl, kl, JL
or something similar. In order to lay bare the structure, we add first the pseudoscalars (degree 4), then the Lorentz adjoints (degree 2), and finally the Lorentz
vectors, to obtain a series of Lie algebras as follows:
su(3, 1) ⊂ u(3, 1) + so(1, 1) ⊂ so(6, 2) + so(1, 1) ⊂ so(7, 3)(9)
The pseudoscalars (Lorentz scalars, representing the Higgs boson) can be taken as
XlKL
(10) Di,il + Dj,jl + Dk,kl + DIL,JL
The choice of pseudoscalar determines which copy of SU(3, 1) we are using, but is
otherwise unimportant.
The adjoint representation of our chosen copy of SO(3, 1) inside SU(3, 1) is then
spanned by
Di,j + Dil,jl, Dj,k + Djl,kl, Dk,i + Dkl,il,
(11) XiIL + XilJL, XjIL + XjlJL, XkIL + XklJL.
One of the two other copies is obtained from this by changing the signs to
Di,j − Dil,jl, Dj,k − Djl,kl, Dk,i − Dkl,il,
(12) XiIL − XilJL, XjIL − XjlJL, XkIL − XklJL.
The third copy can be taken as
Di,jl − Dj,il, Dj,kl − Dk,jl, Dk,il − Di,kl,
(13) XilIL + XiJL, XjlIL + XjJL, XklIL + XkJL.
Finally, the Lorentz vectors are
Di,l, Dj,l, Dk,l, XlIL;
Dil,l, Djl,l, Dkl,l, XlJL;
XiKL, XjKL, XkKL, DIL,KL;
(14) XilKL, XjlKL, XklKL, DJL,KL.
The first two have natural signature (1, 3), and together form a complex 4-vector
representation of U(3, 1). Either of them, or any linear combination, could be
chosen to represent γ1, γ2, γ3 and γ0. The other two have signature (3, 1), and are
obtained by applying γ5 = XlKL. They form another complex 4-vector for U(3, 1).
6 ROBERT ARNOTT WILSON
Of course, the Lie algebra su(3, 1) is itself a 15-dimensional algebra, which can
also be generated by analogues of the Dirac matrices, since it is just another real
form of D3. But this is the only real form that cannot be obtained just by multiplying some of the Dirac matrices by i, and therefore a more subtle construction is
required. In place of γ1, γ2 and γ3 we take (anti-Hermitian) Gell-Mann matrices
on the last three coordinates, so that they generate su(3), and the Lie brackets of
pairs of them generate a copy of so(3) inside it:
κ1 :=


0 0 0 0
0 0 i 0
0 i 0 0
0 0 0 0


, κ2 :=


0 0 0 0
0 0 0 0
0 0 0 i
0 0 i 0


, κ3 :=


0 0 0 0
0 0 0 i
0 0 0 0
0 i 0 0

 (15)
 .
In place of γ0 we take a Hermitian matrix mixing the time and space coordinates:
κ0 :=


0 i i i
−i 0 0 0
−i 0 0 0
−i 0 0 0

 (16)
 ,
so that the products [κ0, κ1], [κ0, κ2] and [κ0, κ3] generate Lorentz transformations
to extend the algebra to so(3, 1), represented by the real matrices.
In terms of the E8 notation of [1], these matrices can be written as
κ1 = Di,jl + Dj,il, κ2 = Dj,kl + Dk,jl, κ3 = Dk,il + Di,kl (17) ,
as generators for su(3), extended by
(18) κ0 = X(i+j+k)IL − X(i+j+k)lJL
to generate su(3, 1). These four matrices act on the two 4-vectors listed in (14),
which are swapped by κ5 := XlKL. Now the copy of so(3, 1) generated by the Lie
brackets of these κ matrices is exhibited in (11), compared to the Standard Model
copy which is the one exhibited in (12). The difference lies only in the signs, so is
rather subtle, but both mathematically and physically very important.
The change of sign means that spinors are not required for describing spin.
Instead, classical rotation using position and momentum vectors is sufficient. The
physical reason for this is that an electron in isolation requires a spinor for its
description, but an electron is never in isolation, it is always connected to the
rest of the universe by electromagnetic and gravitational forces. Classical rotating
objects that are connected, say by a piece of string, to the rest of the universe, also
have the spin 1/2 property, that after a 360◦
rotation the string becomes twisted,
but after a 720◦
rotation, the string is again untwisted. Hence there is no physical
or mathematical reason why spinors are required for describing spin.
The Dirac equation is an equation that relates mass to spin, so our replacement
must relate mass to the position and momentum 4-vectors, using the κ matrices
that generate su(3, 1), and represent the spacetime background, or vacuum. The
exact formula required is far from obvious, and I make no attempt to guess what
it is. Instead, let us first look at experimental evidence to guide us towards the
correct equation. The basic principle is that mass should be related to rotation
with respect to the background, and therefore, by duality or by Mach’s Principle,
to rotation of the background with respect to the particle concerned. Moreover,
since the vectors are complex, we need to consider both mass and charge, and
momentum and current.
EMBEDDINGS OF THE STANDARD MODEL IN E8 7
We therefore aim for a modified Dirac equation using the κ matrices, that generate SU(3, 1), instead of the γ matrices that generate Spin(4, 1). The Dirac spinor
(four complex coordinates, divided into two ‘left-handed’ and two ‘right-handed’)
is replaced by this pair of complex vectors (eight complex coordinates, divided into
four ‘left-handed’ and four ‘right-handed’). To reduce to the standard Dirac equation, we must reduce from 4-vectors to 2-vectors by first splitting each 4-vector into
two 2-vectors, so the group reduces to SU(1, 1) × SU(2). Then we stack the two
halves of each 4-vector on top of each other, so they are acted on partly by SU(1, 1)
and partly by SU(2). Then we regard the two 4-vectors as being complex scalar
multiples of each other, so that we can combine the two groups SU(1, 1) and SU(2)
into SL(2, C). Finally, we (mis)interpret the latter as a double cover of the Lorentz
group.
This process leaves us with some Dirac spinors that no longer have a reasonable
physical interpretation, which leads to the enduring problem of interpretation of
quantum mechanics. On the other hand, the complex 4-vectors split into a 2-vector
on complex (z, t) space, defining momentum and current, and a complex 2-vector
on (x, y) space, defining spin of mass and charge. In particular, spin is described
by SU(2) acting on a complex 2-space, and is not related to rotation SO(3) acting
on real 3-space.
The new formalism significantly simplifies the Dirac equation, since it no longer
requires the undefined concept of spinors, and at the same time extends from one
generation to three. At first glance the structure looks much more complicated,
since in place of the complex scalar we acquire an entire ‘gauge group’ SU(3, 1).
But this means that this generalised Dirac algebra not only contains an analogue
of γ5 for implementing the weak force, but also contains a complete SU(3) for
implementing the strong force. Since it also contains a generation symmetry in
the first two components of weak isospin, it should in principle support all of the
calculations required in the Standard Model.
4. Numerical predictions
If this is the case, then it is not actually necessary to use the remaining six
coordinates at all, but simply use the algebra so(7, 3) for everything. In other
words, our attempt to build an E8 model containing the Standard Model has led to
a much smaller D5 model that does the same thing. It is not our purpose here to
carry out a complete translation of the Standard Model into the language of so(7, 3),
but rather to provide a ‘proof of concept’ that so(7, 3) contains all the necessary
ingredients. In particular, we shall show in this Section that this algebraic structure
allows us to calculate some of the mixing angles of the SM.
First we project the three lepton generations onto the first two components of
weak isospin, where we can interpret the three generations of electron as the vertices
of an equilateral triangle, embedded in the circle SO(2) = U(1). There is then a
well-defined mass direction, and we can calculate the angle θ between this direction
and one of the sides of the triangle from the equation
cos(60◦ − θ)
cos θ
=
m(τ ) − m(e)
m(τ ) − m(µ)
(19) ,
which yields an angle
θ ≈ 33.024◦
(20) .
8 ROBERT ARNOTT WILSON
Clearly this is an important angle in the lepton-mixing matrix (that is, the PMNS
[10, 11] matrix), so it is no surprise that it is in agreement with the experimental
value of the electron/muon neutrino mixing angle.
To take another example, we embed the four fundamental fermion types (that
is, neutrino, electron, up and down quarks) as the vertices of a square in the
charge/hypercharge plane, suitably scaled, in the cyclic order ν, e, d, u. In this
case the embedding is into the group SO(1, 1), which is geometrically a hyperbola,
defined by the equation x
2 − y
2 = 1. The two branches of the hyperbola distinguish the leptons, which are asymptotic to one branch, from the quarks, which are
asymptotic to the other. We then calculate the angle between the charge direction
and the hypercharge direction from the equation
(21) tan ϕ = 3/2,
which yields
sin2
(ϕ/2) = 1/2 − 1/
√
13
(22) ≈ .22265.
It is again no surprise that this angle ϕ/2 is the same as the experimental value of
the weak mixing angle.
For our third example, we combine these two planes into the 4-space spanned
by l, IL, JL, KL, and for clarity of the generation symmetry we choose l and IL +
JL+KL for the charge/hypercharge plane, so that IL−JL, JL−KL and KL−IL
denote three generations of uncharged particles (neutrinos or antineutrinos), and
IL + JL, JL + KL, KL + IL denote three generations of charged particles, which,
following [12], I take to be electrons. Using charge and IL, JL, KL as coordinates,
for transparency, we then have
e = (−1, 1, 1, 0)
µ = (−1, 0, 1, 1)
τ = (−1, 1, 0, 1)(23)
To span the whole 4-space we need another particle, say the proton, which interacts
equally with all flavours of neutrinos, so must lie in the IL+JL+KL direction, which
suggests
(24) p = (1, 1, 1, 1).
We can then calculate the neutral combination
e + µ + τ + 3p = (0, 5, 5, 5)(25)
which can only reasonably be interpreted as five neutrons.
Remarkably, it is true that the total mass of these 6 particles is indeed equal to
the mass of five neutrons, to within the bounds of experimental uncertainty [13].
Therefore we can use this equation as a prediction for a more accurate value of the
tau mass than is known from experiment to date:
m(τ )p = 1776.841464(4) MeV/c2
(26) .
Moreover, this mass equation provides some clues and constraints as to how to
build a Dirac equation that relates quantum numbers of elementary particles to
continuous approximations to the quantum background.
EMBEDDINGS OF THE STANDARD MODEL IN E8 9
Comparing this third example with the first suggests that it should be possible
to find the rest of the mixing angles as mass ratios of suitable linear combinations
of these five fundamental masses. Perhaps the most obvious mass ratios to consider
are those between electron, proton and neutron, which we arrange with equal charge
in numerator and denominator, as follows:
cos ψ =
m(e)
m(n) − m(p)
≈ .3952
cos χ =
m(p)
m(n) − m(e)
(27) ≈ .999167.
These equations yield angles
ψ ≈ 66.72◦
χ ≈ 2.339◦
(28)
both of which can be found in the CKM [14, 15] matrix, as the two angles that fix
the first generation of quarks. The first agrees with the overall CP-violating phase,
while the second is the mixing angle between the second and third generations.
The Cabibbo angle, mixing the first two generations of quarks, is almost exactly
20◦
less than the corresponding angle in the PMNS matrix, calculated above as
33.024◦
. This looks like a ridiculous coincidence, until we consider the possibility
that the generation symmetry for quarks cubes to the colour symmetry rather than
cubing to the identity. This hypothesis introduces rotations of order 9 into the
formalism, and it is easy to imagine that a 20◦
rotation arises from the difference
between a 4/9 rotation and a 1/2 rotation. It may also be relevant that the PMNS
matrix contains a mixing angle that is experimentally indistinguishable from 50◦
,
which is the difference between a 1/4 rotation and a 1/9 rotation. If so, then we
should also expect to see the difference between 7/9 and 3/4, that is 10◦
, appearing
somewhere. This is close to the electron/tau neutrino mixing angle of around 8.5
◦
,
although we must look elsewhere for the difference of around 1.5
◦ between these
two values.
These examples between them potentially deal with 5, or even 6, of the 9 mixing
angles in the SM, and demonstrate that the proposed so(7, 3) model may be able
to explain a number of currently unexplained features of the SM. Since the algebra
also contains a copy of the Lorentz group, in such a way that the time/energy
coordinate mixes with IL, JL, KL, the mixing angles calculated above will also be
affected by the energy. Thus the angles are rotation-invariant, but not Lorentzinvariant. This ‘running’ of mixing angles with energy is indeed a feature of the
Standard Model.
There is certainly enough complexity in the 4-space spanned by l, IL, JL, KL
to contain the remaining mixing angles, but to find them explicitly we may need
a more rigorous description of the quantum numbers, and the full Dirac equation.
The quaternionic quantum numbers described in [12] may be useful in this regard,
but we may also need to relate the spin SU(2) symmetry, acting on j, k, jl, kl, to
the generation (or weak isospin) symmetry group SO(3), acting on IL, JL, KL.
10 ROBERT ARNOTT WILSON
5. Relativity and quantum gravity
In the Standard Model there is some ambiguity as to what is meant by ‘the’
Lorentz group, since the degree 2 part of the complex Clifford algebra splits into the
sum of two copies of the Lie algebra so(3, 1). The corresponding groups in Spin(6, 2)
are two commuting copies of Spin(3, 1), which combine into a copy of SO(3, 1)
that embeds in SU(3, 1). But because the spinors have no physical meaning in our
model, these copies of Spin(3, 1) can no longer be identified with the Lorentz group.
This removes the ambiguity, and leaves us with a single copy of SO(3, 1) that does
not have any spin representations at all, but is used in the theories of relativity
[16, 17, 18] to describe the classical forces of electromagnetism and gravity.
It therefore makes sense to investigate the embedding of SO(3, 1) in SU(3, 1)
from the relativistic point of view. The 9 dimensions of SU(3, 1) outside SO(3, 1)
form the spin (1, 1) representation of SO(3, 1), which is the same representation
that is used in GR for the Einstein tensor, and the non-scalar parts of the stressenergy tensor and the Ricci tensor. What is different here is that instead of the
conventional embedding of SO(3, 1) in GL(4, R) that expresses the principle of general covariance, we have an embedding in U(3, 1). The difference between these two
cases is the difference between the signature (10, 6) of GL(4, R) and the signature
(6, 10) of U(3, 1).
In a sense, it is possible to convert from one to the other simply by multiplying
by i. This seemingly innocuous change has essentially no effect on the linear parts
of the theory, but rather drastic effects on the non-linear parts. It completely rewrites the symmetry groups, causes havoc in the definition of general covariance,
and changes the sign of the self-interaction of the gravitational field. But it has
essentially no effect on the first-order predictions of the theory, so it is quite difficult
to test the differences between the two models. In particular, a version of GR that
uses U(3, 1) instead of GL(4, R) cannot be immediately ruled out on experimental
grounds.
Conversely, the main argument in favour of using U(3, 1) is that SU(3, 1) can
be quantised in terms of massless elementary particles, as we have shown, whereas
it is known that quantising SL(4, R) leads to a theory that is not renormalizable
[19, 20]. Moreover, since the signature is reversed, the notions of fermions and
bosons are swapped, leading to predictions of ‘supersymmetric partners’ of the
known particles. The lack of experimental detection of such partners is another
clue that SU(3, 1) may be physically viable while SL(4, R) is not.
The structure of Spin(7, 3) also shows that the proposed group SU(3, 1) of spacetime transformations is ‘emergent’ from the particle interactions described by the
Dirac algebra, and does not need to be added in separately. Indeed, we can interpret SU(3, 1) as a description of the local vacuum, on top of which the Dirac
algebra describes the effect of the local forces. But because so(7, 3) is a simple Lie
algebra, it is impossible to separate the Dirac algebra from the vacuum, and each
affects the other through elementary particle interactions.
This process works in both directions, so that not only is the local spacetime
symmetry group emergent from the elementary particle interactions, but also the
speed at which elementary particle interactions take place depends on the local
spacetime symmetry group. This is indeed a prediction of GR, that has been tested
and found to be correct. A consequence is that electromagnetic measurement of
time using atomic clocks must be corrected for this effect, as indeed it is.
EMBEDDINGS OF THE STANDARD MODEL IN E8 11
The most obvious non-electromagnetic experimental effect that can potentially
be explained in this way is the neutron lifetime anomaly. Measurements of the
neutron lifetime in beam experiments and bottle experiments lead to discrepancies
of the order of 1% between the two methods, far more than can be realistically
attributed to experimental uncertainties or systematics. Beam neutrinos experience
a flat spacetime, as each one only lives in the experiment for a fraction of a second.
Bottle neutrinos, on the other hand, are confined in the bottle for something of
the order of their entire lifetime, during which time the bottle has rotated in the
gravitational field by about 1/100 of a complete rotation, on average. The resulting
curvature in their experience of spacetime may therefore be sufficient to explain the
1% discrepancy in the two different measurements.
Other experiments that indicate a connection to the quantisation of spacetime
come from anomalous measurements of the lifetimes of other radioisotopes, some of
which appear to exhibit fluctuations related to solar neutrino activity. Since these
neutrinos lie in the group SU(3, 1), they alter the local shape of spacetime, and
therefore affect lifetimes in the same way as in the neutron experiments.
6. Background dependence
The role of the putative extended Dirac equation in relativity is to use the new
κ matrices to unite so(3, 1) with the Einstein tensor in su(3, 1)/so(3, 1), and hence
to define a unified ‘mass’ that works in both electromagnetism and gravity. But
it also shows that this unified mass is dependent on the structure of the local
(quantised) spacetime background, and that the equivalence of electromagnetic
and gravitational mass is only local, and dependent on the background. This is
indeed what Einstein’s equivalence principle actually says, although it is widely
misunderstood as saying that there is a universal concept of mass defined by the
Dirac equation.
The existence of such a universal mass contradicts the principle of relativity, and
is therefore inconsistent. The only way that the Standard Model can insist on universal mass parameters is by defining a ‘standard’ background vacuum state, which
in practice appears to be the average vacuum state experienced by experiments
on the surface of the Earth around 1971–3, in the period when the transition from
classical to quantum electrodynamics as the dominant theory was completed. Using
this standard background allows the Standard Model to define constant masses, but
prevents unification with the dynamic background required in general relativity.
In the SO(7, 3) model, the dynamic background at a point is quantised in terms
of the photon, eight gluons and six neutrinos/antineutrinos. Restricting to SO(3, 1)
splits the neutrinos/antineutrinos into an electric field and a gravitational field, and
splits the gluons into three antisymmetric or magnetic gluons, and five symmetric
or tidal gluons. The anti-symmetric gluons behave like tiny massless magnets, with
North and South poles defining the anti-symmetry. They therefore stick together
like magnets, and form magnetic field lines, which in this model become physical
objects, though remaining massless. This may explain why magnetic field lines
often behave as though they are physical objects. The symmetric gluons behave
more like a massless fluid, that flows with the tides. Again, these massless tides
behave as though they are physical objects, and have effects that may be similar
to the effects of ‘dark matter’. That is, they gravitate, but without having (Dirac)
mass.
12 ROBERT ARNOTT WILSON
In principle, the gluons can exist even in the absence of matter, creating largescale invisible structures of magnetic and tidal fields. These large-scale massless
structures then attract matter to form similar structures, that then become visible
by virtue of the interactions between matter particles.
As an example of how the static and dynamic backgrounds produce different
results, consider again the mass ratios of the electron, proton and neutron. First
we quantise the proton and neutron with quantum numbers (1, 1, 1, 1) and (0, 1, 1, 1)
respectively, as above. Then we interpret the last three coordinates as a dependence
on a direction in space, and the first coordinate as a dependence on time, The mass
ratio of proton to neutron therefore relates to a tidal difference in the average
vacuum state on the surface of the Earth. There are approximately 730 tides in a
full rotation (i.e. a year) on Earth, which equates to a ratio of approximately
729/730 ≈ .998630(29)
while the experimental value of the proton/neutron mass ratio is around
(30) .998624.
In other words, the mass ratio obtained from experiment, using the Standard
Model to define inertial mass in a constant background, agrees to an accuracy of
.998630/.998624 ≈ 1.000006(31)
that is 6ppm, with the value obtained by calculation, using the proposed new model
to define gravitational mass in terms of the tidal background. This is well within
the uncertainty in experimental measurements of G, which is our best experimental
check on the ratio of inertial to active gravitational mass.
In the other case, we compare the electron in (−1, 1, 1, 0) with the proton in
(1, 1, 1, 1), and notice that there are now two directions in space, with an angle
between them again determined by the tidal field. This angle can only be the angle
between the two rotations already considered, that is the angle between the equator
and the ecliptic, also known as the tilt of the Earth’s axis. If we use the sine of the
average angle of tilt in around 1971–3, that is about 23.4444◦
, to estimate the ratio
of the electron mass to the difference between neutron and proton masses, then we
obtain a proton/electron mass ratio of about 1836.11, which is close to the constant
value 1836.15 that the Standard Model derives from the assumption of a constant
background [21]. However, it is evident [22] that it was not possible to reconcile all
the different measurements made over the years 1949–72, as indeed the new model
predicts. If we use the angle of tilt 23.4368◦ fifty years later, the ratio works out at
around 1836.67.
This means that the inertial mass defined by the Standard Model has remained
fixed, while the gravitational mass, defined by the new model, has varied with the
variation of the background [23, 24]. Of course, we cannot test this prediction
directly, as we cannot measure the gravitational mass of an electron. The best
we can hope for is to measure the gravitational mass of a hydrogen atom. If we
assume, as is reasonable given the essentially unchanging lengths of the day and
the year, that the proton and neutron gravitational masses have remained constant
over the period, then the gravitational mass of a hydrogen atom has changed by
about 170ppb, several orders of magnitude below what could be detected by direct
experiments.
EMBEDDINGS OF THE STANDARD MODEL IN E8 13
On the other hand, the calculations here only refer to an average background over
a period of years. On shorter timescales it should be possible to detect much larger
deviations of gravitational mass from the long-term average, as the background
varies locally in a largely unpredictable way. For example, direct measurements
of gravitational mass of copies of the International Prototype Kilogram (IPK) will
vary over time, and over space, largely unpredictably. Experiment reveals that there
are indeed variations of this type, that are large enough to be measured, and which
cannot be explained by standard physics. They are explained by the SO(7,3) model,
at least qualitatively, by random unpredictable variations in the quantised vacuum.
A similar effect is visible in experiments to measure the Newtonian gravitational
constant G, which continue to come up with inconsistent results [25, 26]. What
all these experiments reveal, therefore, is an effect of quantum gravity, that subtly
alters the relationship between inertial and gravitational mass over a sufficiently
large distance in spacetime.
Indeed, any experiment that measures mass of short-lived particles using detailed information about the momentum of decay products, including neutrinos, is
potentially liable to contamination from a variable equivalence between inertial and
gravitational mass, and may therefore report different results at different times, or
in different places. The exact form of the variation is difficult to predict, and may
contain a significant random component, but one should be alert for potential correlations with the time of day, the time of year, the phase of the moon, the phase of
the tides, the phase of the sunspot cycle, the tilt of the Earth’s axis, the inclination
of the Moon’s orbit to the ecliptic, the latitude of the experiment, the weather,
the train timetable, the holiday season, and anything else that has an observable
physical effect.
For example, the reported W/Z mass anomaly [27] could well be attributable to
such a cause, which might be the one suggested in [28], that implies a dependence
on (among other things) the latitude of the experiment, or it might be something
else entirely. In any case, if the dependence of the measurements on properties of
neutrinos means that the result is effectively a mixture of inertial and gravitational
masses, it would be difficult to obtain a value that is constant over a period of
decades, to any greater accuracy than about 10−4
.
More generally, not only decay times but also decay modes may be influenced
by the details of the background quantum vacuum. Any experiment that exhibits
CP-violation is likely to be susceptible to such effects, since CP-violation involves
a discrepancy between complex conjugation of charge U(1) and space reversal of
rotation SO(2). Or, to be more precise, a discrepancy between complex conjugation
of SU(2) and parity-reversal of SO(3).
The experimental fact of CP-violation is itself an argument that spin SU(2) is not
the same thing as the double cover of rotation SO(3). The magnitude of the effect
can be estimated from the difference between a flat complex 2-space and a curved
real 3-space. The Standard Model works with a flat SU(2), while gravitational
effects arise from a curved SO(3). The curvature of the classic experiment [29] over
a distance of 57 feet amounts to about .000002 radians, which is just the angle
required to explain the experimental results.
What this means is that the neutral kaon eigenstates are described in this model
not by SU(2), as the Standard Model maintains, but by SO(3). In particular,
the ‘quantum superposition’ that is required to explain the eigenstates using the
14 ROBERT ARNOTT WILSON
standard SU(2) theory is not required when we use SO(3) instead. The kaons
quickly decay, leaving only the most stable of the three (gravitational) eigenstates.
During the experiment, the kaons rotate off the eigenstate due to the curvature of
the gravitational field. Hence the anomalous kaons quickly decay and restore the
remaining kaons to the most stable eigenstate relative to the new background.
Much the same thing probably happens to neutrinos. There are again three gravitational/weak eigenstates, but they do not decay, because there is nothing lighter
for them to decay into. But they still oscillate [30, 31, 32] between the different
eigenstates as the gravitational field curves underneath them. In terms of experimentally measurable effects, there are two separate effects that can potentially
be detected: firstly, an average effect that depends only on the average described
by the classical gravitational field, and secondly, more local and possibly random
effects due to fluctuations in, or local concentrations of, neutrino and/or gluon densities. In terms of theory, neutrinos come in strong eigenstates labelled by i, j, k,
and weak eigenstates labelled by IL, JL, KL, in such a way that the relationship
between the two is background-dependent. The weak eigenstates are defined by
the electron, muon and tau particle, while the strong eigenstates are defined by the
three directions in space.
7. Discrete structure
Underlying the continuous SO(7, 3) model there is a discrete structure of different
types of elementary particles, defined by appropriate sets of quantum numbers.
There must therefore be a finite symmetry group that fits into the structure of
the 10-dimensional representation and respects, or even explains, the symmetrybreaking
10 → 7 + 3 → (1 + 2 × 3) + (2 + 1)(32)
Since finite groups are compact, this group must fit into the 24-dimensional compact
subgroup SO(7) × SO(3).
The obvious group that fits this structure is the group S4 of order 24, that is
the symmetric group of all permutations on four letters, which is isomorphic to
the rotation symmetry group of the cube.. It has five irreducible representations
1
+, 1
−, 2, 3
+ and 3
− such that 3
− describes the cube, 1
+ + 3
+ the permutation
representation on the four letters (four body diagonals of the cube), 1
− is the
sign representation that distinguishes odd from even permutations, and 1
+ + 2 is
the permutation representation on 3 letters (three pairs of opposite faces of the
cube). There are also monomial representations (here, these are just permutation
representations with signs attached to the matrix entries) 1
− + 2 and 1
− + 3
−.
Then we can write the permutation representation on the three generations as
3 → 2 + 1
+ (33)
leaving the other representations to split
7 → 1
− + 3
+ + 3
− (34) .
Alternatively, we can swap 1
+ with 1
− and work with a more subtle monomial
generation structure that incorporates (weak) doublets under 1
−:
3 → 2 + 1
−
7 → 1
+ + 3
+ + 3
− (35)
EMBEDDINGS OF THE STANDARD MODEL IN E8 15
In either case, the splitting of the ten coordinates into four weak and six strong
in the SO(10) GUT implies that the weak force is represented in 1
+ + 1
− + 2,
and the strong force in 3
+ + 3
−, which exhibits a ‘broken’ weak symmetry and an
unbroken strong symmetry. The 7 coordinates of 1
± +3
+ +3
− combine part of the
weak force with the strong force and can potentially be interpreted, not as colours,
which we have implemented as continuous variables, but as 7 different charges, for
7 different types of particles and anti-particles:
(36) 0, ±1/3, ±2/3, ±1.
Hence the 21 fermionic degrees of freedom split into three generations of seven
charges in this way.
The structure of these 21 degrees of freedom as a representation of S4 is
(1
± + 3
+ + 3
−) ⊗ (2 + 1
∓) = 1
− + 2 + 3 × 3
+ + 3 × 3
− (37)
It is unclear exactly how to interpret this decomposition, but there is some mixing
between 3
+ and 3
− arising from the decompositions
2 ⊗ 3
+ = 3
+ + 3
−
= 2 ⊗ 3
− (38) .
It is possible, therefore, that the charges emerge on the right-hand side of the
equation out of the colours defined on the left-hand side. Or vice versa.
If we look in the same way at the 24 bosonic degrees of freedom, we have
Λ
2
(2 + 1
±) = 1
− + 2
Λ
2
(1
± + 3
+ + 3
−) = 1
− + 2 + 3 × 3
+ + 3 × 3
− (39)
where in the second line we see the same representation as in the fermionic case.
There therefore appears to be some kind of deep ‘supersymmetry’ between bosons
and fermions, described by the isomorphism between these two representations.
Again, the appropriate interpretation is far from clear, but 1
− + 2 appears in the
fermionic case as three generations of neutrinos, with antineutrinos obtained by a
change of sign, and in the first of the bosonic cases it looks like a 3-dimensional Higgs
sector, obtained as the antisymmetric square of the three-generation representation.
The Higgs boson itself presumably comes from the irreducible part of this, as
Λ
2
(2) = 1
− (40)
and the other bosonic copy looks like the weak interaction, with the Z boson in 1
−
and the W± in 2. However, there may be a better interpretation than this.
Indeed, it may be better to abstract even further, from the representations to
the group itself, where the chain of normal subgroups
(41) 1 ⊂ V4 ⊂ A4 ⊂ S4
of orders 1, 4, 12 and 24 respectively splits the even permutations into one identity
element, 3 elements of order 2 and 8 elements of order 3, reminding us of the
splitting of the bosons as 1+ 3+ 8 in the Standard Model. This group structure has
been suggested by Jansson [12] as a way to describe the action of the weak force in
generation-mixing interactions, as well as allocating an efficient system of quantum
numbers to the elementary fermions. Similarly, the odd permutations split into 6
elements of order 2, and 6 of order 4, which might describe the splitting of the 12
fermions into 6 leptons and 6 quarks.
16 ROBERT ARNOTT WILSON
8. Conclusion
In this paper I have demonstrated that there is essentially a unique embedding
of the Standard Model in E8(−24) and that it entails a version of the old SO(10)
GUT using the real form Spin(7, 3). The latter can be broken down into a ‘gauge
group’ SU(3, 1) plus a complex ‘Dirac algebra’ without scalars. The complex pseudoscalars in the ‘Dirac algebra’ can be interpreted as the Higgs field. Although I
have not written down a precise replacement for the Dirac equation, it is nevertheless clear that the gauge group sits in the kernel of any putative Dirac equation of
the proposed type, so consists of particles without Dirac mass. The signature (6, 9)
implies that there are 9 gauge bosons (1 photon and 8 gluons) and 6 gauge fermions
(3 neutrinos and 3 antineutrinos). These particles form the quantum vacuum on
top of which matter sits.
I have shown how the extension from SU(3) to Spin(7) extends the three colours
and three anticolours of the SM to a total of 7 ‘colours’, or more precisely, charges.
Similarly, the extension from U(1) to Spin(3) extends from a one-generation model
to a three-generation model, and permits some calculations of mixing angles from
masses (or vice versa). These calculations are possible because the masses defined
by the Dirac equation on the quotient space SO(7, 3)/SU(3, 1) cannot be separated
from the mixing angles inside the gauge group—all 45 degrees of freedom are connected to each other in the simple group Spin(7, 3). As a consequence, we find
that the rest of E8(−24) is not required in the model, as so(7, 3) already contains
everything that exists in the SM, except the spinors, which we no longer need, as
they have been replaced by pairs of complex 4-vectors in the Dirac equation.
Moreover, the splitting of the Lie algebra su(3, 1) into so(3, 1) plus a tensor that
transforms like the Einstein tensor permits a description of the vacuum that is
equivalent, to first order, to that provided by GR. However, second-order effects
due to the self-interaction of the gravitational field have the opposite sign to GR, so
that it should eventually be possible to distinguish the two models experimentally.
At this point, we can look at particle physics in a dynamic rather than static
background, and produce evidence that the Standard Model is dependent on the
choice of a ‘standard’ background. Interactions between elementary particles and
the background appear to be responsible for many of the unexplained parameters
of the Standard Model.
Of course, this model is not a ‘Theory of Everything’, it is just a mathematical
framework within which it might be possible to develop such a theory. Significant
further work will be required in order to understand the massive particles, and how
they are represented by 15 complex dimensions of the algebra. Complexification
here first uses U(1) to reverse the signature (6, 9) to (9, 6), so that there are 9
fundamental massive fermions and 6 fundamental massive bosons. The masses
themselves are added in using the real scalar SO(1, 1). But to make more progress
here we need an explicit replacement for the Dirac equation, that allows us to
calculate the masses of elementary particles from a combination of the particle
quantum numbers and the properties of the dynamic quantum background.
Many other mathematical frameworks for unification have been proposed, but
what our analysis shows is that it is very important to keep tight control on the
correct real and complex forms of all the groups and algebras that are involved. In
particular, a framework based on SO(10) can only work in the signature SO(7, 3), in
order to get rid of the unwanted gauge bosons that mediate non-existent forces, and
EMBEDDINGS OF THE STANDARD MODEL IN E8 17
replace them with gauge fermions (neutrinos and antineutrinos), that are responsible for infinitesimal changes to the relationship between space and time, momentum
and energy, and mass. It follows that a fundamental requirement for a unified theory of gravity and particle physics is to generalise the Yang–Mills paradigm to
noncompact groups, and hence allow gauge fermions into the theory.
Frameworks based on other subgroups of SO(7, 3) may also be viable, provided
they are interpreted correctly. For example, a subgroup SO(7) × SO(3) might be
implemented in terms of imaginary octonions together with imaginary quaternions,
leading to a compact gauge group of dimension 24 and 21 non-compact dimensions
in the tensor product of imaginary octonions with imaginary quaternions. This idea
is the basis for models developed by Dixon [33, 34], and more recently by Furey
[35, 36]. A subgroup SO(3, 1)×SO(4, 2) supports a ‘twistor’ model which combines
a ‘left-handed’ Weyl spinor and a ‘right-handed’ Penrose twistor, as proposed by
Woit [37, 38].
References
[1] C. A. Manogue, T. Dray and R. A. Wilson (2022), Octions: an E8 description of the standard
model, J. Math. Phys. 63, 081703.
[2] J. Distler and S. Garibaldi (2010), There is no E8 theory of everything, Communications in
Math. Phys. 298 (2), 419–436.
[3] A. G. Lisi (2007), An exceptionally simple theory of everything, arXiv:0711.0770
[4] R. A. Wilson (2022), Chirality in an E8 model of elementary particles, arXiv:2210.06029.
[5] D. Chester, A. Marrani and M. Rios (2020), Beyond the standard model with six-dimensional
spacetime, arXiv:2002.02391.
[6] R. Penrose (1967), Twistor algebra, J. Math. Phys. 8 (2), 345–366.
[7] T. Adamo (2017), Lectures on twistor theory. arXiv:1712.02196.
[8] H. Georgi and S. Glashow (1974), Unity of all elementary-particle forces, Physical Review
Letters 32 (8), 438.
[9] J. C. Pati and A. Salam (1974), Lepton number as the fourth ‘color’, Phys. Rev. D 10 (1),
275–289.
[10] B. Pontecorvo (1958), Inverse beta processes and non-conservation of lepton charge, Soviet
Physics JETP 7, 172.
[11] Z. Maki, M. Nakagawa and S. Sakata (1962), Remarks on the unified model of elementary
particles, Progress of Theoretical Physics 28 (5), 870.
[12] H. Jansson (2025), Electroweak quantum numbers in the D4 root system, The European
Phys. J. C 85, 76.
[13] R. A. Wilson (2022), Remarks on the group-theoretical foundations of particle physics, Intern.
J. of Geom. Methods in Modern Phys. 19, 2250164.
[14] N. Cabibbo (1963), Unitary symmetry and leptonic decays, Physical Review Letters 10 (12),
531–533.
[15] M. Kobayashi and T. Maskawa (1973), CP-violation in the renormalizable theory of weak
interaction, Progress of Theoretical Physics 49 (2), 652–657.
[16] G. ’t Hooft (2001), Introduction to general relativity, Rinton.
[17] A. Einstein (1916), Die Grundlage der allgemeinen Relativit¨atstheorie, Annalen der Physik
49 (7), 769–822.
[18] A. Einstein (1955), The meaning of relativity, 5th ed., Princeton UP.
[19] M. Leclerc (2006), The Higgs sector of gravitational gauge theories, Annals of Physics 321,
708–743.
[20] D. Ivanenko and G. Sardanashvily (1983), The gauge treatment of gravity, Physics Reports
94, 1–45.
[21] E. R. Cohen and B. N. Taylor (1973), The 1973 least-squares adjustments of the fundamental
constants, J. Phys. Chem. Ref. Data 2 (4), 663–734.
[22] B. N. Taylor, W. H. Parker and D. N. Langenberg (1969), Determination of e/h, using
macroscopic quantum phase coherence in superconductors: implications for quantum electrodynamics and the fundamental physical constants, Reviews of modern physics 41(3), 375–496.
18 ROBERT ARNOTT WILSON
[23] R. A. Wilson (2022), Is there a universal concept of mass in fundamental physics?
arXiv:2205.05443.
[24] A. Einstein (1919), Do gravitational fields play an essential role in the structure of elementary particles of matter? Sitzungsberichte der K¨oniglichen Preußischen Akademie der
Wissenschaften, 349–356.
[25] G. T. Gillies (1997), The Newtonian gravitational constant: recent measurements and related
studies, Reports on progress in physics 60 (2), 151–225.
[26] C. Rothleitner and S. Schlamminger (2017), Invited review article: Measurements of the
Newtonian constant of gravitation, G, Review of Scientific Instruments 88, 111101.
[27] T. Aaltonen et al. (CDF Collaboration) (2022), High precision measurement of the W boson
mass with the CDF II detector, Science 376:6589, 170–176.
[28] R. A. Wilson (2022), A toy model for the W/Z mass ratio, arXiv:2204.07970
[29] J. H. Christenson, J. W. Cronin, V. L. Fitch and R. Turlay (1964), Evidence for the 2π decay
of the K2
0 meson, Phys. Rev. Lett. 13, 138.
[30] B. Pontecorvo (1968), Neutrino experiments and the problem of conservation of leptonic
charge, Soviet Phys. JETP 26, 984–988.
[31] V. Gribov and B. Pontecorvo (1969), Neutrino astronomy and lepton charge, Phys. Rev. D
22 (9), 2227–2235.
[32] A. Bellerive et al. (SNO collaboration) (2016), The Sudbury neutrino observatory, Nuclear
Phys. B 908, 30–51. arXiv:1602.02469.
[33] G. Dixon (1999), Division algebras: 26 dimensions, 3 families, arXiv:hep-th/9902016
[34] G. Dixon (2010), Division algebras; spinors; idempotents; the algebraic structure of reality,
arXiv:1012.1304.
[35] C. Furey (2018), SU(3)c × SU(2)L × U(1)Y (×U(1)X) as a symmetry of division algebraic
ladder operators. Eur. Phys. J. C, 78, 375.
[36] N. Furey (2019), Three generations, two unbroken gauge symmetries and one eightdimensional algebra, Phys. Lett. B 785, 84–89.
[37] P. Woit (2021), Euclidean twistor unification, arXiv:2104.05099.
[38] P. Woit (2023), Spacetime is right-handed, arXiv:2311.00608.
Queen Mary University of London
Email address: r.a.wilson@qmul.ac.uk