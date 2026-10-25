A measure on the space of CFTs and pure 3D gravity
Alexandre Belina,b,c, Alexander Maloneyd,e,f , Florian Seefeldc,g,h
aDipartimento di Fisica, Universit`a di Milano - Bicocca
I-20126 Milano, Italy
b
INFN, sezione di Milano-Bicocca, I-20126 Milano, Italy
c
Institute of Physics, Ecole Polytechnique F´ed´erale de Lausanne,
CH-1015 Lausanne, Switzerland
dDepartment of Physics, Syracuse University, Syracuse, NY
e
Institute for Quantum and Information Sciences, Syracuse University, Syracuse, NY
fDepartment of Physics, McGill University, Montreal, Canada
g Centre for Quantum Mathematics, University of Southern Denmark,
5230 Odense M, Denmark
h Department of Mathematics and Computer Science, University of Southern Denmark,
5230 Odense M, Denmark
alexandre.belin@unimib.it, alex.maloney@mcgill.ca, fseefeld@imada.sdu.dk
Abstract
We define a normalizable measure on the space of two-dimensional conformal
field theories, which we interpret as a maximum ignorance ensemble. We test
whether pure quantum gravity in AdS3 is dual to the average over this ensemble.
We find a negative answer, which implies that CFTs with a primary gap of order
the central charge are highly atypical in our ensemble. We provide evidence that
more generally, holographic CFTs are atypical in the space of all CFTs by finding
similar results for permutation orbifolds: subgroups of SN with a good large N
limit are very sparse in the space of all subgroups. Along the way, we derive
several new results on the space of CFTs. Notably we derive an upper bound
on the spacing in central charge between CFTs, which is doubly exponentially
small in the large central charge limit.
arXiv:2509.04554v2 [hep-th] 23 Dec 2025
Contents
1 Introduction 1
1.1 Summary of results . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 5
2 A measure on the space of CFTs 7
2.1 CFTs with c ≤ 1 . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 9
2.2 The landscape at higher c . . . . . . . . . . . . . . . . . . . . . . . . . 11
2.3 Regulating the measure . . . . . . . . . . . . . . . . . . . . . . . . . . . 12
2.4 Other results about the landscape of CFTs . . . . . . . . . . . . . . . . 12
3 Implications for pure gravity in AdS3 14
4 Permutation orbifolds 16
4.1 Subgroup number and conjugacy classes . . . . . . . . . . . . . . . . . 17
4.2 The transitivity and oligomorphy restrictions . . . . . . . . . . . . . . . 18
5 Discussion 19
5.1 Twist gap . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . 20
5.2 Chemical potentials for ∆min and ϵc . . . . . . . . . . . . . . . . . . . . 20
5.3 Double scaling for gravity? . . . . . . . . . . . . . . . . . . . . . . . . . 21
5.4 Permutation Orbifolds and Oligomorphic families . . . . . . . . . . . . 21
A Distribution of Accumulation points 22
B Lower-bounding the density of known oligomorphic and transitive
families 26
1 Introduction
The study of low-dimensional models of gravity has shed light on some of the most
mysterious aspects involving quantum gravity, most notably the black hole information
paradox [1–4]. Most of the recent progress has followed from an in-depth study of
Jackiw-Teitelboim (JT) gravity in two-dimensional Anti-de Sitter (AdS) space. JT
gravity is a simple toy-model for quantum gravity, which has no local propagating
degrees of freedom. Nevertheless, the gravitational theory remains non-trivial due to
boundary excitations which give rise to the Schwarzian theory and to the inclusion of
non-trivial topologies contributing to the gravitational path integral. Remarkably, the
gravitational path integral can be explicitly computed and it agrees with a particular
matrix model in a double-scaled limit [5].
This outcome should be contrasted with the standard incarnations of the AdS/CFT
correspondence, most notably that of N = 4 SYM and type IIB string theory on
AdS5 × S
5
. The foundation of the correspondence relies on the equality of partition
1
functions between the bulk and boundary theories
ZAdS = ZCFT . (1.1)
For JT gravity, the prescription is modified and reads
ZAdS =
Z
dHP(H) ZCFT(H)
. (1.2)
The gravitational path integral is no longer dual to the partition function of a quantum
mechanical system with definite Hamiltonian, but rather to the ensemble average over
some probability distribution P(H) of quantum mechanical Hamiltonians H. This
implies that the boundary dual of pure quantum gravity in AdS2 is not quantum
mechanics, which requires a fixed Hamiltonian.
The appearance of an ensemble average shed lights on the contribution of Euclidean
wormholes in the gravitational path integral. As first observed in [6], the contribution of
Euclidean wormholes in the gravitational path integral spoils the factorization of CFT
partition functions on disconnected Euclidean boundaries. If we consider boundary
conditions for the gravitational path integral given by the union of two components
B1 ∪ B2, we find
ZAdS(B1 ∪ B2) ̸= ZAdS(B1)ZAdS(B2). (1.3)
This factorization puzzle is a feature rather than a bug, if the boundary theory is indeed
an ensemble-average. This follows from the fact that the integral over Hamiltonians
correlates the two disconnected boundaries
ZAdS(B1 ∪ B2) = Z
dHP(H) ZCFT(H)(B1)ZCFT(H)(B2). (1.4)
But the factorization puzzle must also be addressed in higher dimensional AdS/CFT,
as Euclidean wormholes exists in arbitrary dimensions [6–8]. There however, it is far
from obvious what type of ensemble one should be considering, or if there is any ensemble averaging whatsoever in the first place. After all, one can study N = 4 SYM
at fixed N and gY M where explicitly, no averaging is involved. Understanding the
implications learned from JT gravity to higher dimensions remains an open problem.
The goal of this paper is to make progress on this front.
In terms of higher dimensional holography, the natural first step is three-dimensional
gravity. 3D quantum gravity in AdS is the perfect ”halfway-point“between JT gravity
and a top-down theory like N = 4 SYM. A theory of pure 3D quantum gravity shares
many similarities with JT gravity: perturbative UV-completeness, no local propagating degrees of freedom yet an interesting spectrum of boundary excitations (Virasoro
generators replace the Schwarzian mode of JT gravity), and a special role played by
constant negative curvature metrics.1
1There is an important distinction between JT gravity and 3D gravity: in JT gravity, the dilaton
enforces the fact that the full off-shell path integral localizes on constant negative curvature surfaces.
In 3D gravity, constant negative curvature metrics are the solutions to the equations of motion while
2
However, 3D gravity drastically differs from JT gravity at the level of its dynamical
constraints. Indeed, the boundary dual of quantum gravity in AdS3 should be a twodimensional CFT (or perhaps an ensemble thereof), but CFTs are highly constrained
by modular invariance and crossing symmetry. This is very different from quantum
mechanical Hamiltonians, where any hermitian matrix is as good as any other at the
level of defining a consistent theory. We can thus define any probability measure over
hermitian matrices and this defines a probability measure over consistent theories.
One of the major difficulties in trying to build ensemble averages in higher dimensions
is dealing with the constraints that CFTs should satisfy: CFTs should be crossingsymmetric and modular invariant. Averaging over the spectrum of the dilation operator
without extreme care would badly violate these constraints and lead to undesirable
pathologies.
There is accumulating evidence that the dual of pure three-dimensional gravity in
AdS3 is dual to some type of ensemble average. Maloney, Witten and Keller [9, 10]
computed the thermal partition function of 3D gravity by summing over all smooth
solutions to the equations of motion. Extracting the density of states from this calculation yielded two undesirable properties. First, the density of states was a continuous
function of energy. Second, the density of states was negative in some regions of conformal weights, see also [11]. Both properties were seen as problematic for a direct
interpretation in terms of a unitary compact conformal field theory dual to 3D gravity.
The negativity of the density of states is still unresolved, but there are several different
ways to cure the negativity: one can either add off-shell contributions to the path integral [12, 13], or add new non-black hole states [14]. The continuum of states, on the
other hand, has a natural interpretation in hindsight: 3D gravity is dual to an ensemble
average over quantum systems. For smooth probability distributions, performing an
ensemble of the type (1.2) will always yield a continuous density of states. Such an
average also predicts the breakdown of factorization, and the appearance of Euclidean
wormholes. And indeed, the ensemble interpretation is reinforced by the matching of
many on-shell wormholes in 3D gravity with an ensemble of 2d CFTs [15–19].
The construction of the ensemble can be approached from multiple view-points.
One can either define a set of moments for the CFT data (scaling dimensions, spin,
and OPE coefficients of the CFT operators), and work in a moment expansion. This
was the approach taken in [16], and the leading order statistics for the OPE coefficients
is Gaussian. This reproduces many on-shell Euclidean wormholes of the bulk theory.
The issue is that the moments of OPE coefficients are highly non-Gaussian [20,21], and
it quickly becomes hard to track the moments of the CFT data. Alternatively, one can
follow the approach of [22] and define directly a matrix-tensor model whose potential
is obtained from the crossing equation, which guarantees that all the moments are
correctly encoded. The tensor model then generates, through its Feynman diagrams,
the sum over bulk topologies [23], with a contribution for each topology that agrees
with the bulk partition function on a given topology (even at finite central charge),
formulated most elegantly as a Virasoro TQFT [17,24] or conformal Turaev-Viro theory
the full path integral would receive contributions from off-shell geometries.
3
[25, 26]. The tensor model also encodes non-trivial statistics for the density of states,
which in the bulk come from an off-shell wormhole with torus boundaries [27] (see
also [28]).
These developments hint that a precise formulation of the CFT dual to pure quantum gravity in AdS3 is close. However, there are important subtleties in either formulation of the ensemble which are not currently understood. In the moment version of
the ensemble, the issue lies in the fact that it is unclear whether the set of moments
form a consistent ensemble: moments of a probability distribution need to satisfy an
infinite number of consistency conditions (the positive semi-definiteness of the Hankel
matrix in the Hamburger moment problem), and it is unclear whether this is indeed
the case. This is connected to tails in the probability distribution of the CFT data,
which one is trying to squeeze to satisfy the crossing equations exactly. In the tensor
model, the subtleties arise due a certain number of scaling limits that need to be taken
to reproduce the gravity limit. This is most likely a triple scaling limit, but the precise
nature of this limit is not currently understood. In either case, the subtlety comes
from trying to define a probability distribution that in the right limit, imposes crossing
exactly, since any bulk computation is, almost by definition, exactly crossing invariant.
The goal of this paper is to bypass these problems, and to define an average directly
over the space of CFTs. We will thus consider the following ensemble average
· ≡ Z
C(c0,ϵc
)dµ· , (1.5)
where C(c0, ϵc) represents the space of CFTs in some window of size ϵc around a mean
central charge c0 and · is any observable that can be defined over the ensemble (for
example a torus partition function). This requires defining a normalizable measure on
the space of CFTs, which will be one of our results. We will then investigate the extent
to which such an ensemble can be dual to pure gravity in AdS3.
2
It is important to note that we have traded the issue of the precise definition of an
ensemble of CFT data with another (potentially harder) problem: that of understanding the space of CFTs at a given central charge, an unsolved problem even in d = 2.
Our understanding of this space is limited by the set of CFTs we know how to construct, but it is worth noting that these may be highly atypical in the space of CFTs.
The best example of this is the Narain CFTs (free bosons on a lattice). Even with
a lot of determination, it was impossible to construct families of lattices of increasing
dimension such that the scaling dimension of the lightest primary scaled linearly with
c. This is the equivalent to finding a 2d CFT with only Virasoro symmetry and a large
gap of order c to the first primary operator, but with Virasoro replaced by the chiral
algebra U(1)c
. Averaging over the Narain ensemble produced an average gap of order
c [30, 31], with a variance exponentially small in c [32].3 This means that the typical
2Note that for rational CFTs, a sum over topologies in the dual TQFT can produce a measure over
the space of CFTs with that central charge [29]. It would be interesting to understand the connection
with this work.
3
It is worth mentioning that both the mean and variance results are obtained by computing the
4
lattice is actually of order c, even if we cannot construct a single theory with such a
gap. This shows that the space of what we currently know how to construct can be
very different from a typical theory and that sometimes, it is simpler to describe the
average over some ensemble, rather than trying to find/construct typical members of
it.
Extrapolating this idea to the space of all CFTs, it is conceivable that a typical CFT
at large central charge has a gap of order the central charge, even if we cannot currently
construct a single one. Similar statements apply to the chiral algebra, it also appears
conceivable that a typical CFT at central charge c has only Virasoro symmetry as its
chiral algebra. This would resonate well with the situation for Random Matrix Theory
in quantum mechanics, where Hamiltonians with extra symmetry certainly exist, but
they are highly atypical within the space of all Hamiltonians. If these statements were
true, then the ensemble (1.5) we will construct in this paper would produce 3D gravity
as its dual bulk description.
1.1 Summary of results
We define a normalizable probability measure over the space of CFTs. The measure is
defined as follows
Z
C(c0,ϵc,∆min)
dµ ≡
1
N


X
Ci
+
X
Mj
1
Vj
Z
Mj
dµZ
j

 . (1.6)
The details of all the various parameters that enter in this definition are given below
(2.1), but the main ingredients are the following. The measure is specified by three
parameters: the first two parameters define a window of central charges centered at
c0 and of width 2ϵc. The third parameter defines a minimal gap of scaling dimensions, such that the average is taken only over CFTs where all operators have scaling
dimension ∆ > ∆min. This third parameter should be viewed as a regulator, since
the measure we define would not be normalizable without it. The probability measure is then given by summing over all isolated CFTs with weight one and summing
over all disconnected conformal manifolds with weight one over the Zamolodchikov volume, while integrating each conformal manifold with the Zamolodchikov metric. This
measure treats all isolated CFTs democratically, and weighs conformal manifolds with
data only from the Zamolodchikov metric, the most natural measure on the space of
continuously connected CFTs. As such, it can be viewed as the maximum ignorance
ensemble on the space of CFTs.
The fact that this measure is normalizable relies on a conjecture due to Kontsevich
and Soibelman [33] (discussed also by Douglas and Acharya [34]), which draws inspiration from the study of Calabi-Yau sigma models. The conjecture states precisely
partition function directly, and then manipulating it to extract properties about the gap. This is an
annealed free energy type of computation. A direct extraction of the typical gap would require a log
and would be similar to a quenched-free energy type of computation. It would be interesting to see if
the two results agree in scaling.
5
that the space of CFTs below a given central charge is finite, and the only sources of
divergence that could occur come from singular points of the conformal manifold which
cause a blowup of the Zamolodchikov metric, and is correlated with towers of scaling
dimensions becoming light. We will illustrate these divergences with examples both
for isolated CFTs and for conformal manifolds. This conjecture follows similar ideas
to those of the swampland program and the distance conjecture, in particular its CFT
incarnation [35–37].
Given this measure on the space of CFTs, we test whether pure quantum gravity
could result from the average over all CFTs using this measure, in the limit of large
central charge (c0 → ∞). Unfortunately, we find that the answer is negative, at least in
the limit where the regulator ∆min is removed. The problem comes from the pollution
of the space of CFTs by taking tensor products of low-c CFTs, like the minimal models.
These products give infinite number of CFTs (that we will call accumulation points)
on an extremely dense grid of central charge values. This divergence is cut-off by the
regulator, but given that we assume the number of CFTs to be finite at any given
cutoff, this implies that the number of pure gravity like CFTs (i.e. gap of order c in
primary dimensions) must also be finite. As such, at any fixed c, there always exists a
finite ∆min at which the products of minimal models dominate over pure gravity like
theories.
While this is disappointing for the purposes of 3D gravity,4 our venture through
the space of CFTs yields interesting results on the nature of this space, as we now
summarize.
Results on the space of CFTs
We present several new results on the space of CFTs:
1. The space of CFTs is extremely dense in central charge. At large central charge,
the difference between two values of central charges where CFTs live is5
δc ∼ e
−e
c
. (1.7)
To the best of our knowledge, this is the first place where a doubly exponential
behaviour in central charge appears. Doubly exponential effects are the hallmark
of the late times physics of black holes. It would be interesting to understand the
significance of this result for quantum gravity in AdS3. Doubly non-perturbative
results in c are also expected in the tensor model [22], where they would encode
information about the space of actual CFTs.
2. We present accumulation points of irrational CFTs. These are accumulation
points of CFTs that have conformal manifolds on which there are irrational points.
4We comment on possible work-arounds in the discussion section.
5This is in fact the difference in central charge between two values at which live an infinite number
of CFTs. If we want to keep ∆min finite, this result is valid provided we scale ∆min ∼ e
−e
c
. At fixed
∆min and large c, the spacing would eventually becomes constant.
6
The first example appears at central charge c = 9, and comes from taking the symmetric orbifold of three N = (2, 2) minimal models. Such theories accumulate in
the large level limit to c = 9, and each of these theories posses marginal operators
that deform away from the orbifold point and make the CFT irrational.
3. We construct conformal manifolds of bounded central charge but of unbounded
dimensionality. The simplest example appears below c = 6, and comes from
taking the product of two N = (2, 2) minimal models. In the large level limit,
the central charge remains bounded (and goes to six), while the dimensionality of
the conformal manifold scales linearly with the level. Similar results with higher
polynomial growth exist at any c = 3l with l > 2.
4. Permutation orbifolds by a subgroup of SN with holographic properties are highly
atypical in the space of all possible subgroups of SN . In particular, the probability
that a subgroup leads to a convergent spectrum in the large N limit with a single
stress tensor is more than exponentially suppressed and scales as6
p(N) ∼ e
−N2
(1.8)
The rest of the paper is organized as follows. In section 2, we introduce a normalizable measure on the space of CFTs and discuss various properties on the space of
two-dimensional CFTs. We discuss the implications for pure 3D gravity in section 3.
In section 4, we discuss permutation orbifolds and a measure on the space of subgroups
of SN , and discuss the probability that a subgroup has a nice large N limit. Finally,
we conclude with a discussion in section 5, in particular on the fate of 3D quantum
gravity.
2 A measure on the space of CFTs
In this section, we study the space of all CFTs with central charge c and define a
probability measure on that space. Our goal is to define a maximum ignorance ensemble of CFTs, and understand what the properties of a typical CFT drawn from that
probability measure are.
We first start by noting that the space of CFTs is most likely a discrete space in
terms of the central charge. In AdS, this means that the cosmological constant in
AdS3 is quantized. While there is no complete proof of this statement, it follows from
the c-theorem that one cannot continuously change the value of the central charge
by deforming a CFT with a relevant operator. The only possibility is that there
are continuous families of CFTs labeled by parameters that do not correspond to
deformations of the action by a local operator. There are examples of these: generalized
free fields (GFF), Liouville CFT, etc. But they all have some sort of pathology (no
stress-tensor and no modular invariance for the GFF, no normalizable vacuum for
6Similar results showing that Narain CFTs with holographic properties are sparse in the space of
lattices will be presented in [38].
7
Liouville). To be on the safe side of this issue, we will consider the space of CFTs in
a small window of central charges. We define a mean value of the central charge c0,
and consider the central charge window c ∈ [c0 − ϵc, c0 + ϵc]. We shall call this space
C(c0, ϵc). The consideration of this window will guarantee that we always have CFTs
in the space under consideration. We will soon see that the window size ϵc can be taken
to be extremely small while still containing many CFTs.
We now want to define a probability measure on this region of CFT space, and
understand what a typical draw looks like given this measure. From the get go, it is
important to distinguish two classes of CFTs: isolated CFTs with no exactly marginal
operators, and continuous families of CFTs living on conformal manifolds.7
Within a given family of CFTs living on the same conformal manifold, there is a
natural measure induced by the Zamolodchikov metric. However, there is no standard
measure on the space of isolated CFTs, or no standard measure to compare isolated
CFTs to families living on conformal manifolds.8 Since we are looking for a maximum
ignorance ensemble, the most natural measure on the space of CFTs is to weigh evenly
all isolated CFTs9
, and weigh the continuous families by the volume of their conformal
manifolds. This gives the following measure over the space of CFTs in C(c0, ϵc)
Z
C(c0,ϵc)
dµ ≡
1
N


X
Ci
+
X
Mj
1
Vj
Z
Mj
dµZ
j

 , (2.1)
where the sum over i runs over isolated CFTs, while the sum over j runs over conformal
manifolds, Vj
is the volume of the conformal manifold and µ
Z
j
is the associated measure
coming from the Zamolodchikov metric. We note that there can be dualities (like Tduality or S-duality) on a given conformal manifold, that relate theories that a priori one
would have thought are different. To only average over distinct CFTs, the conformal
manifold should thus always be quotiented by the action of the duality group. The
normalization factor N assures that the measure integrates to one and reads
N ≡


X
Ci
+
X
Mj
1
Vj

 . (2.2)
Here, we give no input on the CFTs other than the Zamolodchikov metric, which is
arguably the most natural metric on a conformal manifold. This probability measure
can thus be viewed as the maximum ignorance ensemble on C(c0, ϵc).
This measure is meaningful if the normalization factor N is finite, i.e. if the measure
7
If there were continuous families of CFTs that are not related by local operators, and also do not
suffer from pathologies, they would need to be taken into account here.
8See [39, 40] for a discussion of this question along with various propositions for measures on the
space of all (even disconnected) CFTs.
9Another possibility is to consider as measure for individual CFTs the size of their discrete automorphism group. Picking this measure instead will not significantly affect the conclusions reached in
this paper.
8
is normalizable. Unfortunately, it is not finite across all values of the central charge and
at high central charge, it will generally be divergent. This will force us to regularize
the measure, and as we will see, a natural way to do so is be introducing a lower-bound
on the spectral gap. But first, we test our measure in a context where there exists a
complete classifications of CFTs: CFTs with c ≤ 1.
2.1 CFTs with c ≤ 1
We would like to understand the space of CFTs for c ≤ 1. For example, we can consider
c0 = 3/4 and ϵ = 1/4. Thankfully, CFTs with c < 1 are fully classified: they are the
Virasoro minimal models (see for example [41]). At c = 1, CFTs are also classified:
there is the compact free boson and its Z2 orbifold. The free boson is not an isolated
theory, as the compactification radius is arbitrary. In fact, the compactification radius
is a modulus of the theory, and one can change radius by deforming the CFT by the
exactly marginal : JJ¯ :, where J is the U(1) current of the theory.
Since the space of CFTs below c = 1 is well understood, we can try and define the
measure µ over all such theories, namely the space C(c0 = 3/4, ϵ = 1/4). As we will
now see, the problem is that this measure is poorly defined, since N diverges. Both its
isolated (i.e. the minimal models) and continuous parts (i.e. the free boson) diverge.
For the minimal model, this is because there are infinitely many minimal models, with
an accumulation point at c = 1. For the free boson, it is because the volume of moduli
space using the Zamolodchikov metric diverges for a single free boson. Both these
divergences can be regulated by introducing a lower bound on the spectral gap, as we
will now see explicitly. We will start with the minimal models.
The Virasoro minimal models
We start by quickly reviewing some features of the Virasoro minimal models, see [41]
for more details. These theories are unitary CFTs with
c = 1 −
6
m(m + 1) , (2.3)
for any m ≥ 3. They have a finite number (m(m − 1)/2) of Virasoro primaries, whose
weights are
hr,s =
((m + 1)r − ms)
2 − 1
4m(m + 1) , (2.4)
with the integers 1 ≤ r ≤ m and 1 ≤ s ≤ m + 1. There are infinitely many minimal
models which accumulate to c = 1 as m → ∞.
10 We will soon be interested in
10There are in fact several families of minimal models, depending on how left and right moving
representations are combined. For simplicity, we will only keep track of the diagonal minimal models
which have only scalar operators. Adding the other families will not substantially change the properties
described below.
9
regulating the number of CFTs, and a natural way to proceed is to impose a minimal
gap.
It is easy to see that for the minimal models, the lightest operator is h2,2. It has
dimension
∆min = 2h2,2 =
3
2m(m + 1) . (2.5)
The number of CFTs with a gap no smaller than a given ∆min is thus
NMM ∼ ∆
−1/2
min . (2.6)
At fixed ∆min, we thus have a finite number of CFTs. We now turn to the free boson.
The compact free boson
The partition function of the free compact boson is given by
Z(τ, τ¯) = 1
|η(τ )|
2
X
e,m∈Z
q
(e/R+mR/2)2/2
q¯
(e/R−mR/2)2/2
, (2.7)
where q = e2πiτ and the boson is compactified such that ϕ ∼ ϕ + 2πR. The integers
e, m label electric/magnetic charges and the weights and spin read
∆e,m = e
2
/R2 +
m2R2
4
, Je,m = em . (2.8)
The free boson admits an exactly marginal deformation, induced by the operator : JJ¯ :
where J is the U(1) current. The effect of the deformation is to change the radius of
the boson. The conformal manifold of the theory is given by the different choices of
radii R, and the Zamolodchikov metric is up to order one factors
ds2
Z ≈
dR2
R2
. (2.9)
The free boson also has a T-duality symmetry, and is left invariant under the action
R →
2
R
, (2.10)
as can explicitly be seen in (2.7). To count only distinct CFTs, one should therefore
restrict the range of R, and without loss of generality, we will pick the range
R ∈ [
√
2, ∞). (2.11)
10
The volume of the conformal manifold diverges due to the decompactification limit
R → ∞. Introducing a maximal radius Rmax, we have
Vfree boson =
Z Rmax
√
2
dR
R
∼ log Rmax . (2.12)
Using the relation between the spectrum and the radius (2.8), we have Rmax ∼ ∆
−1/2
min
and thus
Vfree boson ∼ − log ∆min . (2.13)
The divergence is slower than that coming from the minimal models. This means that
the minimal models dominate the space of CFTs in the ensemble below c = 1.11 Since
the measure is normalizable at fixed ∆min, an average over theories can be performed.
This was studied for example in [45], in particular the spectral form factor of this
ensemble. We now discuss the space of CFTs at higher values of c.
2.2 The landscape at higher c
For c > 1, it is much harder to make definitive statements as the landscape of CFTs is
still poorly understood. Nevertheless, the results we have already obtained, combined
with the fact that we can build new CFTs at c > 1 by tensoring together CFTs with
c ≤ 1 already teach us a lot about the landscape. For example, we already know that
there will be an accumulation point of infinitely many CFTs at c = cknown + 1, by
considering the CFTs
C = Cknown ⊗ MMm , or Cknown ⊗ FBR , (2.14)
where MMm and FBR are the m-th minimal model and free boson at radius R, respectively. Note that the divergence in the number of CFTs may not always come from
both the free boson construction and the minimal models construction. This is because
of the fact that if Cknown contains itself a free boson CFT in it, the conformal manifold
of the tensor product is enlarged, and in particular has finite volume. Already for two
free bosons, the conformal manifold has a finite volume [46].
It trivially follows that there are accumulation points of CFTs at all integer n, by
considering
C = FB⊗n−1 ⊗ MMm , (2.15)
and at half integer n + 1/2 with n ≥ 1 by tensoring-in an additional copy of the Ising
model
C = MM3 ⊗ FB⊗n−1 ⊗ MMm . (2.16)
In fact, simply by tensoring in multiple copies of the minimal models, one can show
that the accumulation points of CFTs become extremely dense. In fact, this leads us
11It is interesting to try and interpret the limit of the minimal models as a genuine CFT at c =
1, which would have a continuous spectrum. See [42] for a discussion of this, or [43, 44] for the
supersymmetric case.
11
to our first result on the space of CFTs (see Appendix A for the derivation).
Landscape Result 1. The central charge gap between any two accumulation points
of CFTs can be no bigger than
δcaccum ≤

3
2
−(3/2)c
, c → ∞ (2.17)
Note that this is doubly non-perturbative in the central charge! This result is about
the density of accumulation point of CFTs, so it means that the difference in central
charge between two values of c at which there are infinite number of CFTs is bounded
above by something extremely small. This means that the space of CFTs is plagued
by a very dense set of points where our naive measure diverges. This leads us to a
regulation of the measure.
2.3 Regulating the measure
We have seen that already for CFTs close to c = 1, and close to an extremely dense
set of points at larger c, the number of CFTs blows up, leading to a divergence of
our measure. To regulate this divergence, we introduce a new parameter in our space
of CFTs: ∆min. This is a gap on the spectrum of local operators, meaning we only
consider CFTs where all local operators have dimension
∆O ≥ ∆min , ∀ O . (2.18)
This defines for us a new space of CFTs C(c0, ϵc, ∆min) and we have already seen that
this measure is normalizable for any ∆min > 0, and c0 = 3/4, ϵ = 1/4 or for any other
neighbourhood of CFTs with c < 1.
In fact, it has been conjectured that the number of CFTs below a given central
charge, with fixed ∆min is finite [33, 34]. The conjecture relies on geometric observations on the moduli space of supersymmetric CFTs corresponding to Calabi-Yau sigma
models, and is similar in spirit to other conjectures of the Swampland program [47].
For now, we will proceed under the assumption that the conjecture is true, and discuss
the alternative when we come to 3D gravity below. Before turning to 3D gravity, we
will mention other results and properties for the landscape of CFTs.
2.4 Other results about the landscape of CFTs
Above, we have found accumulation points of CFTs: values of the central charge where
an infinite number of CFTs live. So far, all the CFTs we have discussed are rational.
A natural question to ask is whether there are accumulation points of irrational CFTs.
What we will now show, is that there are accumulating conformal manifolds on which
irrational points exist.
In general, the space of non-rational CFTs is sadly not well understood. For example, one does not even know of a concrete CFT with c > 1 and only Virasoro
12
symmetry.12 The non-rational CFTs that are best understood are supersymmetric,
the most famous of which is the D1D5 CFT (see [49] for a review). These theories are
obtained by deforming a symmetric product orbifold (we will give a review of symmetric orbifolds in the following section) of T
4 or K3, by an exactly marginal operator.
The marginal operator is guaranteed to be exactly marginal by supersymmetry, and
gives anomalous dimensions to the higher spin currents in perturbation theory, rendering the theories irrational [50, 51]. Beyond the D1D5 CFT, we also know of infinitely
many other examples, by taking symmetric product orbifolds of the N = (2, 2) minimal
models or their tensor products [51–53] and applying similar deformations.
Unfortunately, these theories are not well understood beyond their study in conformal perturbation theory starting from the orbifold point, see [50, 51, 53–60]. For
example, the global structure of the conformal manifolds are poorly understood. Nevertheless, the mere existence of such theories already teaches us interesting things
about the landscape of non-rational CFTs. Using the construction of [52], we obtain
our second result about the landscape of CFTs:
Landscape Result 2. There are accumulation points of irrational CFTs. This simplest example appears at c = 9. This accumulation point is described by taking the
CFTs
SMMk ⊗ SMMk ⊗ SMMk
S3
, k → ∞ (2.19)
and deforming away from the orbifold point by a twist-3 operator.
Here, k is a label for the supersymmetric minimal models, similarly to m for the
bosonic ones. The deformation operator that turns the orbifold theory into an irrational
CFT exists at any k, and these CFTs have central charge
c =
9k
k + 2
, (2.20)
thus the central charge asymptotes to 9 in the large k limit. Note that here, we really
find an accumulation point of conformal manifolds, and our claim is that it contains
irrational 2d SCFTs.
Of course, each of these theories has a very interesting (and complicated) conformal
manifold, and we cannot really talk about an accumulation point of non-rational CFTs
per say, since one should average over the conformal manifold of such theories, and the
notion of rationality will not be invariant on the conformal manifold. Nevertheless, this
establishes that there is an accumulation point of CFTs near c = 9 that have conformal
manifolds where some (and probably most) points are irrational.
Another aspect worth noting is that these theories have conformal manifolds of very
large dimension, [52]. In fact, this leads us to our third result on the landscape
Landscape Result 3. There exists conformal manifolds of CFTs of bounded central
charge, where the dimensionality of the conformal manifold is unbounded.
12See however [48] for progress on obtaining such a CFT through a relevant deformation or products
of minimal models.
13
For example, for the theories (2.19) the dimension of the conformal manifold scales
like k
2
. The question of bounding the number of marginal operators was discussed
from a modular bootstrap perspective in [61], where they argued that it would be
surprising to find theories where the number of marginal operators is arbitrarily large
while the central charge is bounded. Naturally, these theories do not violate any of
the modular bootstrap bounds, and the loophole comes from the large number of very
relevant operators, whose dimensions approach zero in the large k limit.
Note that these theories could also give a problem for the normalization of the
measure, depending on how the volume of the conformal manifolds scale in this limit.
Fortunately, introducing a spectral gap ∆min cures both problems. The properties of
the spectrum of the N = (2, 2) minimal models follows closely that of their bosonic
cousins, and there are BPS operators (hence protected on the conformal manifold) that
have very small scaling dimensions as k becomes large. Therefore, putting a minimal
spectral gap will first cap off the number of distinct conformal manifolds. In doing so,
it also caps off the theories whose conformal manifold has unbounded dimension.
An interesting question is whether we can make any statement about the gap in
central charge between irrational CFTs. What is the upper bound we can currently
construct? The best that we can do, is take the N-fold symmetric orbifold of the
SMM1, which has a unit gap between theories. At any N > 5, the theory has an
exactly marginal operator that can make the theory irrational [52]. Therefore, we have
a gap of size one in central charge between two irrational theories (the one at N and
the next one at N + 1). We can also take the symmetric orbifold of other minimal
models, or products of minimal models. This will decrease the gap, but still make it
finite in the large central charge limit. It would be interesting to see if we can make it
smaller.
3 Implications for pure gravity in AdS3
We now discuss the implications for pure 3D gravity in AdS3. The hope is that pure
3D gravity can be obtained by integrating over our probability measure, namely
ZAdS3 =
R
C(c0,ϵc,∆min)
dµZCF T
R
C(c0,ϵc,∆min)
dµ
, (3.1)
with
c0 =
3ℓAdS
2GN
. (3.2)
This would mean that pure 3D gravity is the maximum ignorance ensemble over all
CFTs, and that a typical draw from our ensemble would have the properties of 3D
gravity, like a gap of order c0 to the first Virasoro primary.
The first issue, is that on the quantum gravity side, there is no notion of the
parameters ϵc and ∆min. In the end, these parameters were both regulators of some
type and it is natural to think that the bulk theory must correspond to some limit
14
where these parameters disappear. We will start by discussing the limit ∆min → 0. We
would thus like to understand what happens in the limit
lim
∆min→0
R
C(c0,ϵc,∆min)
dµZCF T
R
C(c0,ϵc,∆min)
dµ
. (3.3)
To understand the outcome, we first go back to conjecture of Kontsevich and Soibelman, which states that there are a finite number of CFTs as long as ∆min remains finite.
Let us start by assuming that this conjecture is true. If this is indeed the case, it means
in particular that there are finite number of CFTs that look like pure gravity: large gap
in operator dimensions, no extra currents, etc. Now at some fixed ∆min, it may well be
the case that the number of pure gravity like theories highly dominates over any other
type of CFT (for example the product of minimal models). But as we decrease ∆min,
this number stays constant while the number of products of minimal models start to
drastically increase. At some (potentially much smaller) value of ∆min, the products
of minimal models now dominate the average. In any case, in the limit
lim
∆min→0
R
C(c0,ϵc,∆min)
dµZCF T
R
C(c0,ϵc,∆min)
dµ
, (3.4)
we are guaranteed that the ensemble will be dominated by the product of minimal
models, and that true pure gravity-like theories will be completely washed away by the
proliferation of the other theories. In particular, in the average, things like the spectral
gap will be small (we expect it to vanish in this average). It is therefore not possible
to obtain 3D gravity in a limit of this kind.
Another possibility is that the conjecture of Kontsevich and Soibelman is wrong,
and that there are an infinite number of CFTs, even at fixed ∆min. If this is the
case, then we have a more serious problem: we have failed to define a normalizable
probability measure. It is still possible that there could be another way to regulate the
measure such that we can define a mathematically meanfingfull average. We discuss
several other options in the discussion section.
Given the difficulties encountered already with the ∆min limit, the fate of the ϵc → 0
is less relevant. We expect that taking this limit will yield a very erratic probability
measure at fixed c0, since it will start to probe the quantization of the cosmological
constant. If we keep ϵc fixed, then we have some type of spread or variance for the
central charge. A scenario like this has been discussed in [62], but we are not aware of
any bulk computation that would probe the variance of the cosmological constant, or
that would establish the finiteness of ϵc from the bulk perspective.13
To conclude, we have found that, at least for the probability measure we defined, it
is simply not true that pure gravity in AdS3 is the average over the maximum ignorance
ensemble of CFTs. A typical draw from that ensemble is in fact very different from pure
13It is worth noting that for string theory on AdS3 × S
3 × T
4
, the bulk theory is proposed to
be at fixed chemical potential for the central charge, rather than at fixed central charge (see for
example [63]).
15
gravity, and has a huge proliferation of light operators. This means that pure gravity
theories (if they exist) are somehow highly atypical within the space of all CFTs.
One may wonder whether a more general statement is true, that holographic CFTs
(not necessarily pure gravity-like, but theories dual to semi-classical GR with minimally
coupled matter) are also atypical in the space of all CFTs. To test this idea in settings
where the landscape of CFTs is well understood, we now discuss its realization for one
particular landscape of CFTs: permutation orbifolds.
4 Permutation orbifolds
It is in general quite difficult to build landscapes of CFTs for which the holographic
properties of each single theory can be well understood. However, permutations orbifolds have the useful property that many of their holographic characteristics are governed by group theory. When starting with a seed CFT C, and taking the tensor
product of N copies of it C
⊗N , the resulting theory has a huge global symmetry coming from all the ways we can permute the N copies. This symmetry is given by the
symmetric group SN . One can then gauge the resulting SN global symmetry (or any
subgroup of it), and obtain the permutation orbioflds
CN ≡
C
⊗N
GN
, GN ⊆ SN .
From just a single seed CFT C, we have produced a huge landscape of new CFTs,
where each new CFT is associated to a choice of subgroup GN . By taking N large,
we can study these theories in the regime which would correspond to the semiclassical
limit in a putative bulk dual
cN = Ncseed .
These theories are an interesting case study in light of holography. Indeed, many
of their properties at large N are insensitive to the choice of seed CFT, but instead
depend entirely on the choice of subgroup GN . For example, one expects a holographic
CFT to have have a finite number of states at any fixed scaling dimension ∆ in the
large N limit. For permutation orbifolds, this condition is purely group theoretic and
reduces to demanding that GN has a finite number of orbits on k-tuples in the large
N limit [64, 65]. It turns out that this property has been studied by group theorists
for subgroups of Sym(N). Subgroups of this type are called oligomorphic on N [66].
The notion of oligomorphic families [67] has been proposed to capture the notion of
families {GN } of finite subgroups of SN such that
lim
N→∞
GN = G
where G is an oligomorphic group on N.
Another property which is typically assumed of holographic CFTs is the uniqueness
of the stress-tensor, namely that the stress-tensor is the unique quasi-primary operator
16
of spin-2. For permutation orbifolds, whether this condition is met or not depends
again on the underlying group structure: the group GN must have a unique orbit on
1-tuples, i.e GN is a transitive subgroup of SN .
It is important to note that subgroup transitivity is an independent condition from
oligomorphicity: there are oligomorphic groups that are not transitive (for example
SN/2 × SN/2 ⊂ SN ), and there are transitive groups that are not oligomorphic (like
ZN ). For our purposes, we will demand both, and see that in fact transitivity alone is
enough to already derive interesting bounds.
The set of subgroups GN ⊆ SN whose permutation orbifolds CN we will be interested
in is thus
ON = {groups which are oligomorphic as N → ∞}\
{transitive subgroups of SN }.
The question “Within the landscape of permutation orbifolds, how many of them
have holographic properties?” can thus be restated as a subgroup counting problem:
What fraction of subgroups of SN does ON represent? If this fraction vanishes in the
large N limit (as we will see it does), we are led to conclude that holographic-like
permutation orbifolds are rare in the large N limit.
4.1 Subgroup number and conjugacy classes
It is useful to mention some preliminaries about what exactly we mean by counting subgroups here, and some known results from the mathematical litterature. The number
of subgroups of SN , denoted s(SN ), traditionally counts all possible ways to construct
a subgroup of SN using its elements. Therefore, if the group GN has several different
embeddings in SN , s(SN ) will count each of these as different subgroups. To date,
the best known bounds on s(SN ) are found in [68, 69, Corollary 3.3 and Theorem 4.2
respectively],14
2
(1/16+o(1))N2
≤ s(SN ) ≤ 24(1/6+o(1))N2
, (4.1)
In fact, it is even conjectured [68, 69] that
s(SN ) = 2(1/16+o(1))N2
. (4.2)
However, this is the total number of subgroups, which discriminates among different embeddings of a same group GN . Some of these might have similar or different
numbers of orbits when acting on k-tuples. If we look at the groups {1,(12)}, {1,(13)}
and {1,(12)(34)...(N − 1 N)}, these are all different embeddings of the cyclic group
Z2. When acting on the 1-tuples {i}, i = 1, ..., N, we can nevertheless see that both
{1,(12)} and {1,(13)} have N − 1 orbits, while {1,(12)(34)...(N − 1 N)} has N/2 orbits. Therefore, when studying the set of subgroups of SN for orbifold purposes, what
14We are using the little o notation, where f(x) = o(g(x)) is defined as |f(x)| ≤ ϵg(x) for any ϵ > 0
as x → ∞. In other words, f(x) = o(g(x)) effectively means that f grows much slower than g.
17
we are actually interested in is the number of subgroups with similar group action.
Such subgroups (in their permutation group embedding) are called permutation isomorphic, which has been shown to be equivalent to the subgroup embeddings being
conjugate [70], and we are thus interested in the number of subgroups up to conjugacy,
which we will denote c(SN ). As mentioned in [69, Section 6], and by noting that there
can be at most N! subgroups in a same conjugacy class, we have similar asymptotics
as 4.1 for the number of subgroup conjugacy classes, as we have
s(SN )
N!
≤ c(SN ) ≤ s(SN )
⇒ 2
(1/16+o(1))N2−N log N ≤ c(SN ) ≤ 24(1/6+o(1))N2
⇒ 2
(1/16+o(1))N2
≤ c(SN ) ≤ 24(1/6+o(1))N2
, (4.3)
asymptotically. As we will see shortly, there are results about the densities of transitive
and oligomorphic subgroups when considering them up to conjugacy.
4.2 The transitivity and oligomorphy restrictions
In order to estimate the density of ON , we first look at the transitivity requirement. It
has been shown in [71] that, for strans(SN ) the number of transitive subgroups of SN ,
we have the upper bound
strans(SN ) ≤ 2
b
N2
√
log N , (4.4)
for any N and some constant b.
15 We can extend this result to conjugacy classes of
transitive subgroups, since N2/
√
log N ≫ N log N. From this, we see that the density
of transitive subgroups (up to conjugacy) goes to 0.
ctrans(SN )
c(SN )
∼ e
N2
√
log N
−N2
∼ e
−N2
, N → ∞ . (4.5)
This already proves that holographic-like permutation orbifolds are sparse within
the set of all orbifold theories. Nevertheless, the corrections to the leading asymtpotic
are large, and given by ∼ e
N2/
√
log N . What we would like to know is how the oligomorphic condition further constrains the number of subgroups. Unfortunately, this is a
difficult question. At the level of oligomorphic groups (i.e. at N = ∞) it is still poorly
understood which groups come from oligomorphic families, and can therefore be used
to construct permutation orbifolds for finite N. This makes the question of density of
oligormorphic families as one approaches infinite N very delicate.
While we will not be able to derive an upper bound on the number of oligomorphic
groups, we will derive a lower bound simply by constructing large classes of oligomorphic (and transitive) families. We do this in App. B, finding that for any constant l
15The constant has not been determined (nor has it been it been numerically bounded, to the best
of our knowledge). The theorem proves that such a constant exists.
18
fixed in the large N limit
coligo T
trans(SN ) ≥ (log N)
l−1
. (4.6)
This gives us the estimate
(log N)
l−1 ≤ coligo T
trans(SN ) ≤ 2
b
N2
log N , (4.7)
for any fixed l in the large N limit. We see that there is a huge gap between the
lower and upper bounds, and it is likely that the number of oligomorphic families is
quite a bit larger than what we have been able to construct.16 At the same time, we
do not expect it to come close to the upper bound. One can reasonably expect that
holographic permutation orbifolds are extremely sparse within the entire landscape.
Finally, we note that there is also a discussion of “typical” subgroups of SN which
can be found in the subgroup theory literature, even if only at the state of a conjecture.
From [69, Sections 4 and 6], the “typical” subgroups of SN are conjectured to be
elementary abelian 2-groups, which have the form (Z2)
q
for q ∈ {1, 2, ..., 2/n}.There is
a large number of these subgroups, and in fact this large number of elementary abelian
2-groups gives rise to the lower bound of 4.1. If these groups really saturate the space
of subgroups of SN , then a typical subgroup has ∼ N/2 orbits on 1-tuples. This would
immediately imply that most subgroups are not oligomorphic, and in fact the density
of oligomorphic subgroups of SN would therefore also decay as e
−N2
as N → ∞, as
expected.
5 Discussion
In this paper, we have introduced a probability measure over the space of CFTs. It is
defined by three parameters: a mean central charge c0, a central charge spread ϵc and a
minimum gap ∆min for the spectrum of local operators. This measure is normalizable,
provided that a conjecture due to Kontsevich and Soibelman is true. The measure we
have defined treats all isolated CFTs equally and weighs conformal manifolds locally
by their Zamolodchikov metric. We interpret it as the maximum ignorance ensemble
over CFTs.
In the process of describing our measure, we have provided several new results
on the space of CFTs: a bound on the maximal spacing in central charge between
CFTs, results on accumulation points of irrational CFTs and on the dimensionality of
conformal manifolds of 2d SCFTs.
We then tested whether pure gravity could be obtained as the average over all
CFTs using our measure. Unfortunately, we saw this was not the case, and either
the conjecture of Kontsevich and Soibelman is true and a typical CFT does not look
like pure gravity, or the conjecture is false and we do not know how to produce a
16In appendix B, we show that the growth of oligomorphic but non transitive groups is exponentially
larger, which is already an important sign in this direction.
19
normalizable measure. This implies that pure gravity-like theories are highly atypical
within the space of CFTs, which resonates with our results on permutation orbifolds.
For those theories, we found that permutation orbifolds with a single stress-tensor and
a finite number of operators of fixed dimension in the large N limit are highly atypical.
We conclude with some workarounds and open questions.
5.1 Twist gap
Another way to regulate the measure is to introduce a twist gap in the spectrum of
Virasoro primaries. This means we want CFTs for which all primary operators have
min(h, h¯) > hmin . (5.1)
This also implies a bound on scaling dimensions, but is a much stronger condition.
It implies that the theory has no extra currents and that the chiral algebra is only
Virasoro. It is possible that for a regulator of this type, it becomes true that a typical
CFT is pure gravity like: all the products of minimal models get ruled out since taking
the tensor product of two CFTs always generates new currents.
While this is a logical possibility, it becomes impossible to say anything quantitative.
The space of CFTs with a twist gap is extremely poorly understood, and up to the
construction of [48], we did not even know of a single example.
A second reason why this does not appear appealing to us, is that this is imposing by
hand some strong property in the CFT. This is far from a maximum ignorance ensemble
over all CFTs, since this restricts the chiral algebra. To make an analogy with random
matrix theory, there we do not impose by hand that we exclude integrable quantum
systems, they are just highly disfavored by the matrix integral. For example, the
probability to have degenerate eigenvalues is measure zero. If the parallel with chaotic
Hamiltonian goes through, it seems natural to expect something similar here, where
rational CFTs with extra currents should be disfavored by the probability measure,
not excluded by hand.
5.2 Chemical potentials for ∆min and ϵc
We have regularized the measure by introducing a window in central charge, to avoid
erratic jumps as we change c0, and to make the measure normalizable. Another way
to accomplish the same effect, is to introduce chemical potentials for both. We could
try to introduce a chemical potential for the central charge, similar to how the DMVV
formula works in symmetric orbifolds [72]. This would fix the expectation value of the
central charge in the ensemble, rather than a strict central charge window. One issue
is that the number of CFTs grows very quickly with central charge, so the chemical
potential-like term could not be a simple exponential like in statistical mechanics.
Similarly, one can introduce a chemical potential for the gap size. We would add
20
to the probability measure a factor
e
−
µgap
∆min . (5.2)
This would allow to always average over the full space of CFTs C(c0, ϵc), and the
divergence at small gap would be killed by the exponential term. We still expect
similar issues for the purposes of 3D gravity, as the regulator µgap would then be sent
to zero, but it would be interesting to see how the average behaves as a function of it.
5.3 Double scaling for gravity?
We now comment on the possible ways to still have 3D gravity be the average over
all CFTs. One possibility, is of course to have a fixed ∆min in the ensemble. Then,
it is possible that pure gravity-like theories dominate over the space of all CFTs with
fixed gap. But it would not be very satisfying to have a parameter on one side of the
ensemble, and not on the gravity side. On the gravity side, nothing forbids fields with
small mass. As long as they are above the BF bound, AdS is stable and there is no
justification for the gap. This makes the gravity side of the ensemble at fixed ∆min
questionable.
Another possibility which is more interesting, is that gravity emerges in some scaling
limit. In this scaling limit, we would scale ∆min → 0 as c → ∞.
17 Then, the parameter
disappears in the large c limit, and provided the number of pure gravity-like CFTs
grows faster than the rate at which the products of minimal models are polluting the
ensemble, we could still get pure gravity in the end. The only objection to this idea, is
the fact that pure 3D quantum gravity, on any fixed topology, appears to make sense
at finite central charge [22,24]. It is thus puzzling that we would only be able to make
a connection in the large c limit. Nevertheless, it would be interesting to pursue this
further.
5.4 Permutation Orbifolds and Oligomorphic families
We have seen that subgroups of SN that are transitive and have a well-defined large
N limit are highly atypical. It is important to note that the bound we have found,
namely that the probability to have an oligomorphic subgroup that is transitive of
p ∼ e
−N2
, (5.3)
is only coming from using the transitivity condition. One should also note that while
this is the dominant scaling at large N, the subleading growth is huge and the total
probability is really
p ∼ e
N2
√
log N
−N2
, (5.4)
17A natural choice for the size of the gap in this limit is ∆min ∼ e
−c which, provided we can interpret
the light fields as free fields in the bulk, would guarantee that the number of bulk states at low energies
satisfies the HKS bound [73].
21
The term
N2
√
log N comes from the number of transitive groups, many of which are not
oligomorphic. The oligomorphic condition is clearly much stronger, and would reduce
this subleading growth drastically. At the level of explicit constructions, we have found
a growth which is faster than any power of log N, so essentially a polynomial growth in
N. This leaves a huge gap in N-scaling between what we can construct and the bound
coming from transitivity alone.
It would be very interesting to bridge this gap. The issue is that the oligomorphic
condition is something that can only be phrased in a limiting procedure as N → ∞. It
is very challenging to directly try to impose an oligomorphic condition on subgroups
abstractly, as it requires to define sequences in increasing values of N. The most
hopeful avenue would be to find a criterion that guarantees oligomorphicity, and can
be phrased as an expectation value over all subgroups to estimate the probability this
way. We hope to return to this question in the future.
Acknowledgements
We are happy to thank Connor Behan, Nathan Benjamin, Suzanne Bintanja, Jose
Calderon-Infante, Scott Collier, Jan de Boer, Tolya Dymarsky, Lorentz Eberhardt,
Victor Gorbenko, Thomas Hartman, Christoph Keller, Diego Liska, Miguel Montero,
Kyriakos Papadodimas, Eric Perlmutter, Boris Post, Julian Sonner and Irene Valenzuela for stimulating discussions. The work of FS was supported by the Laboratory for
Theoretical Fundamental Physics (LTFP) at the Ecole Polytechnique Federale de Lausanne, as well as the research grant 00025445 from Villum Fonden and by the Sapere
Aude: DFF-Starting Grant 4251-00029B. This work was made possible by Institut
Pascal at Universit´e Paris-Saclay with the support of the program “Investissements
d’avenir” ANR-11-IDEX-0003-01. Research of AM is supported in part by the Simons
Foundation Grant No. 12574 and the Natural Sciences and Engineering Research
Council of Canada (NSERC), funding reference number SAPIN/00047-2020
A Distribution of Accumulation points
In this appendix, we bound the density of accumulation points of 2d CFTs. Given the
m-th minimal model MMm with central charge
cm = 1 −
6
m(m + 1), m ≥ 3 (A.1)
where we find an accumulation of points towards c∞ = 1 as m → ∞, we can construct
infinitely many accumulation points by taking the tensor product of n minimal models
with fixed mi
, i ∈ {1, ..., n} with a tensor product of k accumulation sequences MMlj
,
22
j ∈ {1, ..., k}, giving a family of CFTs of the form
Cm = MMm1 ⊗ ... ⊗ MMmn ⊗ MMl1 ⊗ ... ⊗ MMlk
, (A.2)
cCm = n + k −

6
m1(m1 + 1) + ... +
6
mn(mn + 1) +
6
l1(l1 + 1) + ... +
6
lk(lk + 1)
.
(A.3)
This gives an accumulation point at
cC = n + k −

6
m1(m1 + 1) + · · · +
6
mn(mn + 1)
. (A.4)
Note that, using this construction and fixing k = 1, we can for example show that
if
C
′
m′ = Cm ⊗ MMm′, (A.5)
then we will get an accumulation point at cCm + 1. We can therefore see that points
forming an accumulating family in the interval [N, N + 1), where N is an integer, will
give accumulation points with equal separation between them in the interval [N+1, N+
2). The density of accumulation points will therefore asymptotically increase. In fact,
the construction of new points functions recursively, where any new points are built
out of “squeezing in” the accumulation pattern in-between a preexisting accumulation
point and itself plus one. We can thus try to study the asymptotic evolution of the
separation between accumulation points.
To do this, we first look at how we obtain the accumulation points in a given interval.
Note first that, if we take an accumulation sequence such as the one described above,
the accumulation point is bounded by
n + k −
6n
3 · 4
≤ cC ≤ n + k
⇒
n
2
+ k ≤ cC ≤ n + k. (A.6)
To obtain this, we took the first minimal model n times on the LHS, while we took the
m = ∞ limit n times on the RHS. Therefore, the only tensor products which can give
us an accumulation point between [N, N + 1) are those with up to n = 2N − 1.
To bound the gap between accumulation points, we proceed as follows: If we have
an accumulation point c inside [N, N + 1), obtained from the accumulating sequence
CFT C, we can tensor C with any minimal model MMm, which will give us
c
′ = c + 1 −
6
m(m + 1) , (A.7)
with the goal to produce a new accumulation point in the interval [N + 1, N + 2). We
are guaranteed that the resulting theory cannot be outside of [N, N + 2), because the
central charge of each minimal model is smaller than one, but we are not guaranteed
23
to land in [N + 1, N + 2). If our original CFT had central charge very close to N, and
we tensored in a minimal model with too low central charge, we would fail to be in the
interval [N + 1, N + 2). The strategy will be to optimize the gap while making sure we
are landing in [N + 1, N + 2).
Let us start with two accumulation points CN and C
′
N in [N, N +1) with asymptotic
central charge cN and c
′
N , and we define
δcN ≡ cN − c
′
N > 0 (A.8)
We can now consider the new families
C
m
N+1 = CN ⊗ MMm (A.9)
CN+1 = CN ⊗ MMk , k → ∞ (A.10)
C
′
N+1 = C
′
N ⊗ MMk , k → ∞ (A.11)
These have asymptotic central charge
c
m
N+1 = cN + 1 −
6
m(m + 1) (A.12)
cN+1 = cN + 1 (A.13)
c
′
N+1 = c
′
N + 1. (A.14)
We would now like to find an mc, such that for any m ≥ mc, c
m
N+1 > c′
N+1. This
guarantees we land in the interval [N + 1, N + 2). This mc clearly exists, as for
sufficiently large m, we are arbitrarily close to cN+1 > c′
N+1. We can now show that
the separation between all accumulation points has been reduced in the process. Along
the way, we will also bound the optimal mc, which is the minimal value of m such that
δc′ = 0. First consider
δc′ ≡ c
mc
N+1 − c
′
N+1 = cN − c
′
N −
6
mc(mc + 1) = δcN −
6
mc(mc + 1) (A.15)
We want δc′ > 0, so we demand
6
mc(mc + 1) < δcN
⇒ mc > −
1
2
+
1
2
r
1 +
24
δcN
. (A.16)
m must be an integer, so mc will be the smallest integer compatible with (A.16). To
round up, the worse estimate is that it shifts mc by one, so we have
mc <
1
2
+
1
2
r
1 +
24
δcN
. (A.17)
24
This gives hence
δc′ ≤
4δc3/2
N
3
√
δcN +
√
24 + δcN
≈
r
2
3
δc3/2
N + O(δc2
N ), (A.18)
for small δcN . We see that the separation of accumulation points gets reduced under
the process we described.
One now needs to worry about the separation between the accumulation point we
just found, and the next accumulation point. If we simply took the next one to be
C
′
N+1, that separation would not noticeably get reduced. Luckily, an upper bound
on the separation between C
mc
N+1 and the next accumulation point is given by looking
at the accumulation point C
mc+1
N+1 . The separation between the two is the separation
between two neighboring minimal models, which is
δcmc ≡ c
m+1
N+1 − c
m
N+1 =
6
mc(mc + 1) −
6
(mc + 1)(mc + 2) =
12
mc(mc + 1)(mc + 2) .
(A.19)
This gives
δcmc ≤
4δc3/2
N
3
√
δcN +
√
24 + δcN
≈
r
2
3
δc3/2
N . (A.20)
Wee see that both separations A.18 and A.20 get reduced under the process we have
described. Given any initial separation between two accumulation points, this gives
the worse possible separation after one iteration of the process. There are of course
many other accumulation points in the interval [N + 1, N + 2), but we have described
the largest ones.
One can then solve the recursive relation which we obtained, namely
δcN+1 ≤
r
2
3
δc3/2
N , (A.21)
with δc0 = 1. We find
δcN ≤

3
2
1−(3/2)N
. (A.22)
Since N tells us the central charge window we are in, we have c ∼ N thus
δc ≤

3
2
1−(3/2)c
, (A.23)
25
which is doubly exponentially decaying.
B Lower-bounding the density of known oligomorphic and transitive families
In this appendix, we will try to find a lower bound on coligo∩trans(SN ). We will proceed by calculating the number of known permutation group families which are both
oligomorphic and transitive. We can then compare that with our upper bound on the
possible number of such groups. The main restrictriction on constructing such families
as of now is oligomorphicity. The known oligomorphic and transitive groups relevant
to holographic CFTs are direct products and wreath products of already oligomorphic
groups. We can define these groups from their action on k-tuples of XN = {1, ..., N}.
First, set Gp, Hq to be two subgroups of Sp, Sq respectively, each acting on {1, ..., p}
and {1, ..., q} respectively. We set pq = N. Then:
• The wreath product Gp ≀ Hq ≤ SN has elements of the form σ = (g1, g2, ...gq, h)
with gi ∈ Gp and h ∈ Hq, and size |Gp ≀ Hq| = |Gp|
q
|Hq|. Any k-tuple of distinct
elements is defined as a p × q matrix Mij with exactly k non-zero elements. The
action is then given by
σ · Mij = Mgj (i),h(j)
,
i.e we permute the elements of each column independently, and then permute the
columns.
• For the direct product Gp×Hq ≤ SN and with size|Gp × Hq| = |Gp| |Hq|, a typical
element is of the form σ = (g, h) ∈ Gp × Hq with g ∈ Gp and h ∈ Hq. A k-tuple
is again a p × q matrix Mij with exactly k non-zero elements, and the action of σ
on Mij is then
σ · Mij = Mg(i),h(j)
,
i.e we first permute rows, then columns.
From [66, 74, 75], we know that subgroups of the form S√
N ≀ S√
N and Nd
k=1 SN1/d are
oligomorphic and transitive if doted with these specific group actions. In general, from
these definitions, we can deduce the conditions on Gp and Hq such that Gp ≀ Hq and
Gp × Hq are oligomorphic and transitive.
We first see that if Gp is oligomorphic and transitive on Xp, and if Hq is transitive
on Xq with q kept constant with respect to N (i.e. it is O(N0
)) then Gp ≀ Hq, Hq ≀ Gp
and Gp × Hq are also oligomorphic and transitive. Note that Gp ≀ Hq and Hq ≀ Gp are
two different groups in general.
Furthermore, in the special case where both Gp and Hq are in oligomorphic and
transitive families, then Gp ≀ Hq, Hq ≀ Gp and Gp × Hq are also in oligomorphic and
transitive families.
We can therefore construct the set of known oligomorphic and transitive groups for
any N. We proceed by recursive steps.
26
1. For some integer n, for N = n the most basic subgroups of Sn which are oligomorphic and transitive are Sn itself and the alternating group An (as An is (n − 2)-
transitive). We have, a priori, 2 families.
2. For N = n1n2...nd, we have the families Nk
i=1 Tni
and Tn1
≀ Tn2
≀ ... ≀ Tnk which
are oligomorphic and transitive for Tni ∈ {Ani
, Sni
} if d ∈ N, as the Tni
’s are
themselves transitive. We also include the case d = 1, where we just have TN .
We can extend this further to all the possible combinations of wreath and direct
products (taking into account the fact that wreath products do not commute
and that both wreath and direct products are associative) of the Ti
, which we
write Tn1□Tn2□...□Tnd
. We write AN = {Tn1□Tn2□...□Tnd
|N = n1...nd, d ∈
N, □ a wreath or direct product}.
3. Finally, for N = n1...ndmd+1...m2d+1, any group within the ensemble BN of known
oligomorphic and transitive families is of the form
H
(1)
md□G
(1)
n1 □H
(2)
md+1
□G
(2)
n2
...□H
(d)
m2d□G
(d)
nd □H
(d+1)
m2d+1
, (B.1)
where □ is again either a direct or wreath product, and with the following restrictons:
(a) G
(j)
nj ∈ Anj
,
(b) H
(j)
mj ≤ Smj
is either a transitive subgroup or the trivial group if mj = 1. If
it is a transitive subgroup, it cannot be constructed by a product sequence
involving any symmetric or alternating groups (nor Amj
or Smj
),
(c) d ∈ N, md+1...m2d+1 ∼ O(1). This necessarily gives us that at least one of
the ni
’s grow with N, avoiding cases presented in the following remark.
Remark Note that we can also construct groups of the form Nk
i=1 Sni
and Sn1
≀ Sn2
≀ ... ≀ Snk
| {z }
k
for all ni ∼ O(1), and k ∼ O(N). These are not oligomorphic, as for a K-tuple,
even for K ≪ N, the number of orbits is O(N). For example, the group Nlog2 N
i=1 S2
has size



Nlog2 N
i=1 S2


 = |S2|
log2 N = N and thus it cannot be oligomorphic. Likewise, S2 ≀ S2 ≀ ... ≀ S2
| {z }
k
with k = log2 N has 1
3Nlog 3/ log 2 orbits for K = 3 tuples.
We have AN ⊂ BN , which will help us to find |BN |. Note also that the construction
presented gives indeed non-conjugate subgroups, as for example for all the constructions
of the form Sn1
≀ Sn2
... ≀ Snd
≀ Hn where n ∼ O(1) and the ni
’s all different, all different
ways to commute the product give back different conjugacy classes since either the
group order is different, or the group action is different.
We are now interested in calculating the lower bounds on the density of BN . We
will again proceed by steps:
1. Let cd(N) be the number of possible non-conjugate subgroups Tn1□Tn2□...□Tnd
in AN obtained by a factorization of N = n1...nd into d parts. If we look at only
the Sn1
≀ Sn2
... ≀ Snd
, we see that we have as many such constructions as there are
27
ordered partitions of N with d parts. This gives a lower bound on cd(N) ≥ fd(N),
the number of ordered factorizations of N of length d. From [76–78], we know
that for Fd(x) = P
n≤x
fd(n), we have
Fd(x) = x
(log x)
d−1
(d − 1)! 
1 + O

d
2
log x
 . (B.2)
Since we are specifically interested in the case where N → ∞ and d finite, we can
approximate this as Fd(x) = x (log x)
d−1
/ (d − 1)!, and take the average value of
fd(N) ≈
Fd(N)
N
=
(log N)
d−1
(d − 1)! . (B.3)
It is therefore clear that fd(N) is increasing with N
Note that there are also exactly 
d
i

ways to replace i Snj
’s by Anj
’s in the
product Sn1
≀ Sn2
... ≀ Snk
. There is some subtlety here, as we note that although
Sn ≀ Sn commutes (and is accordingly counted as a single factorization in fd(N)),
Sn ≀ An does not, hence both Sn ≀ Anand An ≀Sn count as two different terms. This
gets fortunately caught by the combinatorial terms.
Note also that direct products commute whilst wreath products do not. Therefore
the way to counts terms of the form Sn1 × ... × Snd
is by counting the number
of unorganized factorizations of length d of N, which we denote ud(N). Note
that we can use the approximation ud(N) ∼
1
d!
fd(N) For small d. The counting
will however complicate once we allow a mixing of wreath and direct products.
Indeed, (A ≀ B) × C ̸= A ≀ (B × C), hence we will get extra factors depending
on the ways to arrange the product terms. Let us denote Cd(N) the number of
possible non-conjugate constructions Sn1□Sn2□...□Snd
. We will therefore have
cd(N) = X
d
i=0

d
i

Cd(N) (B.4)
= 2dCd(N) (B.5)
From [78], we have the relation
fd(N) = X
N
i|N
fd−1(N/i), (B.6)
with f1(N) = 1, which can help us out. Looking at the simple case where d = 3,
28
we have the following possible constructions, with associated counting
Sn1
≀ Sn2
≀ Sn3 → f3(N)
Sn1
≀ (Sn2 × Sn3
) → 2! X
n|N
n > 1
u2(N/n)
(Sn1
≀ Sn2
) × Sn3 →
X
n|N
n > 1
f2(N/n)
Sn1 × Sn2 × Sn3 → u3(N)
Giving an overall counting of C3(N) = 19/6 · f3(N) − 2f2(N).
In general, let T
d
N be a group of the form Sn1□Sn2□...□Snd
. Then note that to
construct a group of the form T
d+1
N , we have two systematic constructions with
associated counting
T
m+1
n × T
d−m
N/n →
⌊
d−1 X2 ⌋
m=0
X
n|N
n > 1
Cm+1(n)Cd−m(N/n) (B.7)
T
m+1
n
≀ T
d−m
N/n → 2
⌊
d−1 X2 ⌋
m=0
X
n|N
n > 1
Cm+1(n)Cd−m(N/n). (B.8)
Note that we have a slight overcounting for the cases where T
m+1
n = T
d−m
N/n and
the two therefore commute. This only happens if d is odd and n =
√
N. We
must therefore subtract an overall factor of C(d−1)/2(
p
(N)) only if d is odd. We
can safely ommit it as we work in the large N regime. Therefore, we have a
reccurrence relation
Cd+1(N) = 3 X
n|N
n > 1



Cd(N/n) +
⌊
d−1 X2 ⌋
m=1
Cm+1(n)Cd−m(N/n)


 (B.9)
⇒ Cd+1(N) ∼ 3adfd+1(N) + O

(logN)
(d−1)
, (B.10)
where Cd(N) = adfd(N) + O

(logN)
(d−2)
Therefore, for each length of factor29
ization d, there are approximately
cd(N) ∼
6
d
3
fd(N) + O

(logN)
(d−2)
(B.11)
=
6
d
3
(log N)
d−1
(d − 1)! + O

(logN)
(d−2)
(B.12)
possible non-conjugate subgroups. On the other hand, since cd(N) ≥ fd(N) as
seen previously, we necessarily have that cd(N) scales as (log N)
d−1
2. Now, the number of subgroups up to conugacy in AN , which we denote cAn
is
given by adding up the cd(N)’s over all finite d’s. This therefore gives us
cAn ∼
l∼X
O(1)
d=1
cd(N) ∼
l∼X
O(1)
d=1
(log N)
d−1
(d − 1)! 6
d
. (B.13)
hence for arbitrary cutoff l ≪ N, the number of elements in AN is bounded from
below by
cAN ≥
6
l
(l − 1)!(log N)
l−1
(B.14)
3. Now we can finally work out cBN
, the number of subgroups up to conjugacy class
in BN . We used the construction H
(1)
m1□G
(1)
n1 □H
(2)
m2□G
(2)
n2
...□H
(d)
md□G
(d)
nd □H
(d+1)
md+1 ,
with N = m1n1m2n2...mdndmd+1 and m1m2...md+1 ∼ O(1). We can already see
that the contributions to cBN
coming from varying the sizes and constructions of
the H
(j)
mj will be of finite order (given by the cutoff l). This will only change the
prefactor in B.14. Hence we will have
cBN ∼cAN
(B.15)
≥(log N)
l−1
. (B.16)
Therefore, for any l ≪ N, we have coligo∩trans(SN ) ≥ (log N)
l−1
. We thus have the
bounds
(log N)
l−1 ≤ coligo∩trans(SN ) ≤ e
bN2
√
log N , (B.17)
for some b.
Important Remark We will now discuss subgroups that are oligomorphic, but not
transitive. We will see that the growth of such groups is parametrically faster,
indicating that the transitivity condition is quite restrictive. First, note that we
can form oligomorphic groups of the type SN−n × Sn. We can define its action
on two disjoint sets XN−n and Xn, with the elements in SN−n × Sn (which can
just be seen as g = (g1g2) with g1and g2 acting disjointly on XN−n and Xn). This
group will have 2K orbits when acting on K-tuples. In fact, for any n ≤ N/2, we
have SN−n × Sn having 2K orbits. This family of groups is therefore oligomorphic
30
but not transitive. We can see that all families of the type Sn1 × Sn2 × ...Snk with
N = n1 + n2 + ... + nk, k finite are of this type. We denote this family ON .
When looking at groups in ON , we see that for a given N, there are as many
possible groups as there are unordered partitions of N into N = n1 +n2 +...+nk,
k finite, given by p(k, N), with the asymptotics given by [79, Theorem 4.2.1]:
X
l
k=1
p(k, N) = Nl−1
l!(l − 1)!
for N → ∞ and l a finite cutoff. We therefore see that the number of families
in ON is bounded from below by O(Nl
) for any finite l, which grows much faster
than the O

(log N)
l

for the families in BN . Although this is not conclusive, it
seems that the condition of transitivity greatly reduces the number of available
oligomorphic subgroup families with which we can work to construct holographic
CFTs.
References
[1] G. Penington, “Entanglement Wedge Reconstruction and the Information
Paradox,” arXiv:1905.08255 [hep-th].
[2] A. Almheiri, N. Engelhardt, D. Marolf, and H. Maxfield, “The entropy of bulk
quantum fields and the entanglement wedge of an evaporating black hole,”
arXiv:1905.08762 [hep-th].
[3] G. Penington, S. H. Shenker, D. Stanford, and Z. Yang, “Replica wormholes and
the black hole interior,” arXiv:1911.11977 [hep-th].
[4] A. Almheiri, T. Hartman, J. Maldacena, E. Shaghoulian, and A. Tajdini,
“Replica Wormholes and the Entropy of Hawking Radiation,”
arXiv:1911.12333 [hep-th].
[5] P. Saad, S. H. Shenker, and D. Stanford, “JT gravity as a matrix integral,”
arXiv:1903.11115 [hep-th].
[6] J. M. Maldacena and L. Maoz, “Wormholes in AdS,” JHEP 02 (2004) 053,
arXiv:hep-th/0401024.
[7] D. Marolf and J. E. Santos, “AdS Euclidean wormholes,” Class. Quant. Grav. 38
no. 22, (2021) 224002, arXiv:2101.08875 [hep-th].
[8] A. Maloney, V. Meruliya, and M. Van Raamsdonk, “Ordinary wormholes,”
arXiv:2503.12227 [hep-th].
[9] A. Maloney and E. Witten, “Quantum Gravity Partition Functions in Three
Dimensions,” JHEP 1002 (2010) 029, arXiv:0712.0155 [hep-th].
[10] C. A. Keller and A. Maloney, “Poincare Series, 3D Gravity and CFT
Spectroscopy,” JHEP 02 (2015) 080, arXiv:1407.6008 [hep-th].
31
[11] N. Benjamin, H. Ooguri, S.-H. Shao, and Y. Wang, “Light-cone modular
bootstrap and pure gravity,” Phys. Rev. D 100 no. 6, (2019) 066029,
arXiv:1906.04184 [hep-th].
[12] N. Benjamin, S. Collier, and A. Maloney, “Pure Gravity and Conical Defects,”
JHEP 09 (2020) 034, arXiv:2004.14428 [hep-th].
[13] H. Maxfield and G. J. Turiaci, “The path integral of 3D gravity near
extremality; or, JT gravity with defects as a matrix integral,” JHEP 01 (2021)
118, arXiv:2006.11317 [hep-th].
[14] G. Di Ubaldo and E. Perlmutter, “AdS3 Pure Gravity and Stringy Unitarity,”
Phys. Rev. Lett. 132 no. 4, (2024) 041602, arXiv:2308.01787 [hep-th].
[15] A. Belin and J. de Boer, “Random Statistics of OPE Coefficients and Euclidean
Wormholes,” arXiv:2006.05499 [hep-th].
[16] J. Chandra, S. Collier, T. Hartman, and A. Maloney, “Semiclassical 3D gravity
as an average of large-c CFTs,” JHEP 12 (2022) 069, arXiv:2203.06511
[hep-th].
[17] S. Collier, L. Eberhardt, and M. Zhang, “3d gravity from Virasoro TQFT:
Holography, wormholes and knots,” SciPost Phys. 17 (2024) 134,
arXiv:2401.13900 [hep-th].
[18] J. de Boer, D. Liska, and B. Post, “Multiboundary wormholes and OPE
statistics,” JHEP 10 (2024) 207, arXiv:2405.13111 [hep-th].
[19] J. Chandra, “Statistics in 3d gravity from knots and links,” arXiv:2508.10864
[hep-th].
[20] A. Belin, J. de Boer, and D. Liska, “Non-Gaussianities in the Statistical
Distribution of Heavy OPE Coefficients and Wormholes,” arXiv:2110.14649
[hep-th].
[21] T. Anous, A. Belin, J. de Boer, and D. Liska, “OPE statistics from higher-point
crossing,” arXiv:2112.09143 [hep-th].
[22] A. Belin, J. de Boer, D. L. Jafferis, P. Nayak, and J. Sonner, “Approximate
CFTs and random tensor models,” JHEP 09 (2024) 163, arXiv:2308.03829
[hep-th].
[23] D. L. Jafferis, L. Rozenberg, and G. Wong, “3d Gravity as a random ensemble,”
arXiv:2407.02649 [hep-th].
[24] S. Collier, L. Eberhardt, and M. Zhang, “Solving 3d gravity with Virasoro
TQFT,” SciPost Phys. 15 no. 4, (2023) 151, arXiv:2304.13650 [hep-th].
[25] T. Hartman, “Conformal Turaev-Viro Theory,” arXiv:2507.11652 [hep-th].
[26] T. Hartman, “Triangulating quantum gravity in AdS3,” arXiv:2507.12696
[hep-th].
[27] J. Cotler and K. Jensen, “AdS3 gravity and random CFT,” JHEP 04 (2021) 033,
arXiv:2006.08648 [hep-th].
32
[28] J. Boruch, G. Di Ubaldo, F. M. Haehl, E. Perlmutter, and M. Rozali,
“Modular-Invariant Random Matrix Theory and AdS3 Wormholes,” Phys. Rev.
Lett. 135 no. 12, (2025) 121602, arXiv:2503.00101 [hep-th].
[29] A. Dymarsky and A. Shapere, “TQFT gravity and ensemble holography,” JHEP
02 (2025) 091, arXiv:2405.20366 [hep-th].
[30] A. Maloney and E. Witten, “Averaging over Narain moduli space,” JHEP 10
(2020) 187, arXiv:2006.04855 [hep-th].
[31] N. Afkhami-Jeddi, H. Cohn, T. Hartman, and A. Tajdini, “Free partition
functions and an averaged holographic duality,” JHEP 01 (2021) 130,
arXiv:2006.04839 [hep-th].
[32] S. Collier and A. Maloney, “Wormholes and spectral statistics in the Narain
ensemble,” JHEP 03 (2022) 004, arXiv:2106.12760 [hep-th].
[33] M. Kontsevich and Y. Soibelman, “Homological mirror symmetry and torus
fibrations,” in KIAS Annual International Conference on Symplectic Geometry
and Mirror Symmetry, pp. 203–263. 11, 2000. arXiv:math/0011041.
[34] B. S. Acharya and M. R. Douglas, “A Finite landscape?,”
arXiv:hep-th/0606212.
[35] E. Perlmutter, L. Rastelli, C. Vafa, and I. Valenzuela, “A CFT distance
conjecture,” JHEP 10 (2021) 070, arXiv:2011.10040 [hep-th].
[36] F. Baume and J. Calder´on-Infante, “On higher-spin points and infinite distances
in conformal manifolds,” JHEP 12 (2023) 163, arXiv:2305.05693 [hep-th].
[37] H. Ooguri and Y. Wang, “Universal bounds on CFT Distance Conjecture,”
JHEP 12 (2024) 154, arXiv:2405.00674 [hep-th].
[38] A. Maloney To appear .
[39] M. R. Douglas, “Spaces of Quantum Field Theories,” J. Phys. Conf. Ser. 462
no. 1, (2013) 012011, arXiv:1005.2779 [hep-th].
[40] N. Benjamin and A. L. Fitzpatrick, “Higher d Eisenstein series and a
duality-invariant distance measure,” JHEP 04 (2024) 142, arXiv:2308.11715
[hep-th].
[41] P. Di Francesco, P. Mathieu, and D. Senechal, Conformal Field Theory.
Graduate Texts in Contemporary Physics. Springer-Verlag, New York, 1997.
http://www-spires.fnal.gov/spires/find/books/www?cl=QC174.52.
C66D5::1997.
[42] I. Runkel and G. M. T. Watts, “A Nonrational CFT with c = 1 as a limit of
minimal models,” JHEP 09 (2001) 006, arXiv:hep-th/0107118.
[43] S. Fredenhagen, C. Restuccia, and R. Sun, “The limit of N=(2,2) superconformal
minimal models,” JHEP 10 (2012) 141, arXiv:1204.0446 [hep-th].
[44] S. Fredenhagen and C. Restuccia, “The geometry of the limit of N=2 minimal
models,” J. Phys. A 46 (2013) 045402, arXiv:1208.6136 [hep-th].
33
[45] N. Benjamin, E. Dyer, A. L. Fitzpatrick, and Y. Xin, “The Most Irrational
Rational Theories,” JHEP 04 (2019) 025, arXiv:1812.07579 [hep-th].
[46] A. Borel and Harish-Chandra, “Arithmetic subgroups of algebraic groups,”
Annals of Mathematics 75 no. 3, (1962) 485–535.
[47] H. Ooguri and C. Vafa, “On the Geometry of the String Landscape and the
Swampland,” Nucl. Phys. B 766 (2007) 21–33, arXiv:hep-th/0605264.
[48] A. Antunes and C. Behan, “Coupled Minimal Conformal Field Theory Models
Revisited,” Phys. Rev. Lett. 130 no. 7, (2023) 071602, arXiv:2211.16503
[hep-th].
[49] J. R. David, G. Mandal, and S. R. Wadia, “Microscopic formulation of black
holes in string theory,” Phys. Rept. 369 (2002) 549–686, arXiv:hep-th/0203048
[hep-th].
[50] M. R. Gaberdiel, C. Peng, and I. G. Zadeh, “Higgsing the stringy higher spin
symmetry,” JHEP 10 (2015) 101, arXiv:1506.02045 [hep-th].
[51] L. Apolo, A. Belin, S. Bintanja, A. Castro, and C. A. Keller, “Deforming
symmetric product orbifolds: a tale of moduli and higher spin currents,” JHEP
08 (2022) 159, arXiv:2204.07590 [hep-th].
[52] A. Belin, N. Benjamin, A. Castro, S. M. Harrison, and C. A. Keller, “N = 2
Minimal Models: A Holographic Needle in a Symmetric Orbifold Haystack,”
SciPost Phys. 8 no. 6, (2020) 084, arXiv:2002.07819 [hep-th].
[53] N. Benjamin, S. Bintanja, A. Castro, and J. Hollander, “The stranger things of
symmetric product orbifold CFTs,” JHEP 11 (2022) 054, arXiv:2208.11141
[hep-th].
[54] S. Hampton, S. D. Mathur, and I. G. Zadeh, “Lifting of D1-D5-P states,” JHEP
01 (2019) 075, arXiv:1804.10097 [hep-th].
[55] C. A. Keller and I. G. Zadeh, “Lifting 1
4
-BPS States on K3 and Mathieu
Moonshine,” Commun. Math. Phys. 377 no. 1, (2020) 225–257,
arXiv:1905.00035 [hep-th].
[56] B. Guo and S. D. Mathur, “Lifting of states in 2-dimensional N = 4
supersymmetric CFTs,” JHEP 10 (2019) 155, arXiv:1905.11923 [hep-th].
[57] B. Guo and S. D. Mathur, “Lifting of level-1 states in the D1D5 CFT,” JHEP
03 (2020) 028, arXiv:1912.05567 [hep-th].
[58] B. Guo and S. D. Mathur, “Lifting at higher levels in the D1D5 CFT,” JHEP 11
(2020) 145, arXiv:2008.01274 [hep-th].
[59] N. Benjamin, C. A. Keller, and I. G. Zadeh, “Lifting 1/4-BPS states in
AdS3 × S
3 × T
4
,” JHEP 10 (2021) 089, arXiv:2107.00655 [hep-th].
[60] C. A. Keller, “Conformal perturbation theory on K3: the quartic Gepner point,”
JHEP 01 (2024) 197, arXiv:2311.12974 [hep-th].
34
[61] S. Hellerman and C. Schmidt-Colinet, “Bounds for State Degeneracies in 2D
Conformal Field Theory,” JHEP 08 (2011) 127, arXiv:1007.0756 [hep-th].
[62] J.-M. Schlenker and E. Witten, “No ensemble averaging below the black hole
threshold,” JHEP 07 (2022) 143, arXiv:2202.01372 [hep-th].
[63] L. Eberhardt, “Summing over Geometries in String Theory,” JHEP 05 (2021)
233, arXiv:2102.12355 [hep-th].
[64] A. Belin, C. A. Keller, and A. Maloney, “String Universality for Permutation
Orbifolds,” Phys. Rev. D91 no. 10, (2015) 106005, arXiv:1412.7159 [hep-th].
[65] F. M. Haehl and M. Rangamani, “Permutation orbifolds and holography,” JHEP
03 (2015) 163, arXiv:1412.2759 [hep-th].
[66] P. J. Cameron, Oligomorphic Permutation Groups. Cambridge University Press,
Jun, 1990.
[67] A. Belin, C. A. Keller, and A. Maloney, “Permutation Orbifolds in the large N
Limit,” Annales Henri Poincare (2016) 1–29, arXiv:1509.01256 [hep-th].
[68] L. Pyber, “Enumerating finite groups of given order,” The Annals of
Mathematics 137 no. 1, (Jan, 1993) 203.
[69] L. Pyber, “Asymptotic results for permutation groups,” in DIMACS Series in
Discrete Mathematics and Theoretical Computer Science, pp. 197–219. American
Mathematical Society, Sep, 1993.
[70] J. D. Dixon and B. Mortimer, Permutation Groups. Springer London, Limited,
2012.
[71] A. Lucchini, F. Menegazzo, and M. Morigi, “Asymptotic results for transitive
permutation groups,” Bulletin of the London Mathematical Society 32 no. 2,
(Mar, 2000) 191–195.
[72] R. Dijkgraaf, G. W. Moore, E. P. Verlinde, and H. L. Verlinde, “Elliptic genera
of symmetric products and second quantized strings,” Commun. Math. Phys.
185 (1997) 197–209, arXiv:hep-th/9608096.
[73] T. Hartman, C. A. Keller, and B. Stoica, “Universal Spectrum of 2d Conformal
Field Theory in the Large c Limit,” JHEP 09 (2014) 118, arXiv:1405.5137
[hep-th].
[74] C. A. Keller and B. J. M¨uhlmann, “The spectrum of permutation orbifolds,”
Letters in Mathematical Physics 109 no. 7, (Feb, 2019) 1559–1572.
[75] P. J. Cameron, “Oligomorphic permutation groups,” in Perspectives in
Mathematical Sciences II, pp. 37–61. WORLD SCIENTIFIC, Jul, 2009.
[76] H.-K. Hwang, “Distribution of the number of factors in random ordered
factorizations of integers,” Journal of Number Theory 81 no. 1, (Mar, 2000)
61–92.
[77] Y.-K. Lau, “Local distribution of ordered factorizations of integers,” Journal of
Number Theory 91 no. 2, (Dec, 2001) 312–317.
35
[78] J. Sprittulla, “Ordered factorizations with k factors,” 2016.
[79] J. L. R. Alfons´ın, “Sylvester denumerant,” in The Diophantine Frobenius
Problem, pp. 71–102. Oxford University Press, Dec, 2005.
36