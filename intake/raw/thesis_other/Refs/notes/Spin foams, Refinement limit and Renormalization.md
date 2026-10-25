Spin foams, Refinement limit and
Renormalization
Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
Abstract Spin foams provide path integrals for quantum gravity, which employ
discretizations as regulator. To obtain regulator independent predictions, we must
remove these fiducial structures in a suitable refinement limit. In this chapter we
present the current state of research: We begin with a discussion on the role of
diffeomorphism symmetries in discrete systems, the notion of scale in background
independent theories and how we can consistently improve theories via renormalization to reduce regulator dependence.We present the consistent boundary formulation,
which provides a renormalization framework for background independent theories,
and discuss tensor network methods and restricted spin foams, which provide concrete renormalization algorithms aiming at the construction of consistent boundary
amplitudes for spin foams. We furthermore discuss effective spin foams, which have
allowed for the construction of a perturbative refinement limit and an associated
effective continuum action.
Keywords
Quantum Gravity, Spin Foams, Regge Calculus, Renormalization, Numerical Methods, Tensor Networks
Seth K. Asante
Theoretisch-Physikalisches Institut, Friedrich-Schiller-Universität Jena, Max-Wien-Platz 1, 07743
Jena, Germany, e-mail: seth.asante@uni-jena.de
Bianca Dittrich
Perimeter Institute f. Theoretical Physics, 31 Caroline St. N, N2L 2Y5 Waterloo, Ontario, Canada,
e-mail: bdittrich@perimeterinsitute.ca
Sebastian Steinhaus
Theoretisch-Physikalisches Institut, Friedrich-Schiller-Universität Jena, Max-Wien-Platz 1, 07743
Jena, Germany, e-mail: sebastian.steinhaus@uni-jena.de
1
arXiv:2211.09578v1 [gr-qc] 17 Nov 2022
2 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
1 Introduction
Spin foams construct non-perturbative path integrals for quantum gravity, which
implement a rigorous notion of quantum geometry. Such path integrals require
however a regularization, which for spin foams is implemented via a discretization.
This regulator has to be removed in order to obtain sensible amplitudes, which
do not depend on arbitrary discretization choices. That is, we have to determine the
refinement limit. This can be implemented via renormalization algorithms, which
organize this enormous computational challenge into iterative steps and allow for
truncation schemes.
This chapter is organized as follows:
Sec. 2 provides some basic background on Regge calculus and spin foams needed
for the following discussions.
Sec. 3: discusses why constructing the refinement limit is indispensable in order
to restore diffeomorphism symmetry and to obtain discretization independent
amplitudes.
Sec. 4: explains how to define a notion of scale and renormalization flow of
couplings for background independent theories such as spin foams.
Sec. 5: sketches the consistent boundary formalism. This provides a framework to
construct and express the refinement limit via a family of consistent amplitudes
for spacetime regions with finer and finer boundary data. The consistency conditions motivate an iterative renormalization scheme, applicable to background
independent theories and preserving the locality of (spin foam) amplitudes.
Sec. 6: discusses tensor network algorithms and their adaption and application to
(analogue) spin foams. Tensor network algorithms can be understood as realizing
the construction of consistent boundary amplitudes.
Sec. 7: discusses the renormalization flow of restricted spin foams, which arises
from a combination of symmetry reduction and semi-classical approximation
from the full spin foam models.
Sec. 8: sketches effective spin foam models and first results on their (perturbative)
refinement limit.
Sec. 9: provides a short summary and comments on some open issues.
2 Basics of Regge calculus and spin foams
Here we will introduce basic facts and notions of Regge calculus and spin foams.
Regge calculus [1] is a discretization of general relativity, defined on triangulations. Its fundamental degrees of freedom are the edge lengths of the triangulation.
It is a coordinate-free theory, as we only refer to the distances between vertices,
not how these vertices are embedded. The basic building blocks of a 𝑑-dimensional
triangulation are 𝑑-simplices, which are defined as the convex hull of (𝑑 + 1) vectors
in R
𝑑
(or R
(1,𝑑−1)
for Lorentzian signature). So, 𝑑-simplices can be embedded into
Spin foams, Refinement limit and Renormalization 3
𝑑-dimensional flat spacetime and are thus intrinsically flat. A simplex is uniquely
described (up to translations, rotations etc.) by its edge lengths, e.g. six edge lengths
for a 3-simplex (tetrahedron) or ten edge lengths for a 4-simplex. From the edge
lengths of a simplex we compute its dihedral angles, i.e. the angles enclosed between two (𝑑 − 1)-simplices. The angle is associated to the (𝑑 − 2)-simplex shared
by the (𝑑 − 1)-simplices. Curvature in Regge calculus is distributional and encoded
in deficit angles associated to (𝑑 − 2)-simplices, e.g. triangles in 4D. A deficit angle
measures the difference between 2𝜋 and the sum of dihedral angles of 𝑑-simplices
that contain the (𝑑 −2)-simplex. The dynamics of the theory is encoded in the Regge
action, which is a discretization of the Einstein-Hilbert action.
Area Regge calculus [2] on the other hand, is a 4D theory that uses areas of
triangles instead of edge lengths as its fundamental variables. The 4-simplices are
again intrinsically flat and determined by the values of its ten triangle areas, i.e. the
deficit angles are functions of these areas. While the number of triangles is the same
as the number of edges in a 4-simplex, for larger triangulations we have (generically)
much more triangles than edges. To formulate a theory in terms of area variables
equivalent to (length) Regge calculus, additional constraints must be imposed [3].
Spin foams [4, 5] are path integrals for quantum gravity, defined on a 2-complex.
This 2-complex is frequently chosen to be dual to a triangulation. It consists of
vertices, edges and faces. Vertices are dual to 𝑑-simplices, edges are dual to (𝑑 −
1)-simplices and faces are dual to (𝑑 − 2)-simplices. The 2-complex is colored
with group1 theoretic data, which are quantum numbers encoding geometry. In 4D,
irreducible representations of the group, associated to the faces, encode their areas,
whereas tensors invariant under the action of the group, called intertwiners, are
assigned to edges. They encode the shape of 3D polyhedra [6]. A spin foam model
then locally assigns amplitudes to the 2-complex: vertex amplitudes to vertices, edge
amplitudes to edges and face amplitudes to faces. These amplitudes are derived from
general relativity expressed as a constrained topological quantum field theory [7].
A frequently derived result elucidates [8, 9, 10, 11] the connection of spin foams
to (Area) Regge calculus: in the limit where all representations are large, the spin
foam vertex amplitude is dominated by boundary data corresponding to geometric
4-simplices and it oscillates with the Regge action associated to the 4-simplex.
3 The need for renormalization: restoring diffeomorphism
symmetry
The spin foam approach, much like Regge gravity [1], is based on a discretization of
the underlying spacetime manifold. Such discretizations do often interfere with the
symmetries of the system, in this case diffeomorphism symmetry.
1 The groups in questions are SO(4) for Euclidean signature models and SO(3, 1) for Lorentzian
signature models.
4 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
The question whether Regge gravity features a notion of diffeomorphism symmetry has been debated in the literature [12, 13, 14, 15]. On the one hand linearized
diffeomorphisms have been identified in linearized Regge gravity around a flat background [12]. In this context the diffeomorphism modes are essential to obtain the
correct number of two propagating graviton modes in the continuum limit. Arguments have been put forward [12, 14], that the existence of such gauge symmetry
modes should extend to the full theory. On the other hand, the data associated to
Regge triangulations do not include any obvious notion of embedding coordinates2,
on which diffeomorphism could act. Therefore it has been often suggested that each
distinct Regge configuration does define a physically different geometry. Furthermore, Regge calculus solutions with curvature are typically uniquely specified by
their boundary data, which speaks against the existence of gauge symmetries.
This debate arose due to the common, but in this context misleading, characterization of gauge symmetries as (local) transformations acting on the dynamical
variables, which leave the action invariant [14]. Requiring invariance of the action
constitutes only one condition for the action. If the action is a function of 𝑁 variables,
then one can find, locally around each point with non-vanishing gradient, (𝑁 − 1)
such transformations.
The crux of the matter is, however, that most of these transformations act trivially
on configurations that define solutions of the system [16, 17]. In fact, whether
gauge symmetries “exist" (have a non-trivial action) or “do not exist" (have a trivial
action), does depend on the given solution. In the case of Regge gravity (without a
cosmological constant) flat solutions do feature gauge symmetries, whereas solutions
with curvature typically do not.
It is indeed advantageous to think of 4D3 Regge gravity as a system with diffeomorphism symmetry, but where this symmetry is typically broken [16, 17, 18].
This can be turned into a quantitative statement: If there is a non-trivial action of a
gauge symmetry on a given solution, then the Hessian of the action, evaluated on this
solution, has to have null modes, that is vanishing eigenvalues. Broken symmetries
are characterized by non-vanishing eigenvalues, whose absolute value is however
much smaller than the absolute value of the remaining eigenvalues. This opens the
questions, of how to find discretizations, where these eigenvalues are actually zero,
and thus (a discrete version of) diffeomorphism symmetry is restored.
4D Regge gravity solutions with curvature [17], 3D Regge gravity solutions with
cosmological constant (and therefore curvature) [16], as well as Area Regge solutions
with non-metricity [18] all feature broken diffeomorphism symmetries in this sense.
The same concepts apply to simple mechanical systems: by adding time 𝑡 to the
configuration variables 𝑞
𝐵 one can introduce reparametrization invariance as a gauge
symmetry: Starting from a Lagrangian 𝐿(𝑞
𝐵, 𝑑𝑞𝐵/𝑑𝑡), we define a new Lagrangian
2 We will see below, that this is similar to time reparametrization invariant systems, where the
auxiliary time parameter also does not appear in the description of the discrete dynamics.
3 In 3D Regge gravity (without cosmological constant) all solutions are flat and diffeomorphism
symmetry is not broken.
Spin foams, Refinement limit and Renormalization 5
𝐿𝑟 𝑖(𝑞
𝐵
, 𝑑𝑞𝐵
/𝑑𝑠, 𝑡, 𝑑𝑡/𝑑𝑠) = 𝐿(𝑞,
𝑑𝑞𝐵/𝑑𝑠
𝑑𝑡/𝑑𝑠
)𝑑𝑡/𝑑𝑠 , (1)
with an auxiliary parameter 𝑠. The action ∫ 𝑠1
𝑠0
𝐿𝑟 𝑖𝑑𝑠 along a path (𝑞(𝑠), 𝑡(𝑠)) remains
invariant, if we apply a reparametrization (𝑞( 𝑓 (𝑠)), 𝑡( 𝑓 (𝑠))), where 𝑓 is a monotonically growing function with 𝑓 (𝑠0) = 𝑠0 and 𝑓 (𝑠1) = 𝑠1. This holds also for paths
that extremize the action, we have therefore a non-trivial action of reparametrizations
on solutions, and therefore a gauge symmetry.
Discretizing such systems one typically breaks reparametrization symmetry [19,
20], and loses energy as a constant of motion. The latter is a well-known byproduct of
discretizing mechanical systems, and can only be avoided by a perfect discretization
[21, 19].
Such perfect4 discretizations are defined to exactly mirror the continuum dynamics [23, 20]. To be more precise, given a map from the set of variables in the
discretization to observables in the continuum system, a discretization is said to be
perfect, if the discrete solutions do agree with the continuum solutions, as probed by
the observables.
For mechanical systems (with or without reparametrization invariance), the classical perfect action, that is the action describing a perfect discretization, agrees with
the Hamilton-Jacobi function, aka Hamilton’s principal function [21, 23, 19].
That is, consider a dynamical system with time parameter5 𝑠 and variables 𝑥
𝐴.
The dynamics is described by a Lagrangian 𝐿C(𝑥
𝐴, 𝑥¤
𝐴), where 𝑥¤
𝐴 is 𝑑𝑥𝐴/𝑑𝑠. The
Hamilton-Jacobi function is defined as action evaluated on solutions, that is
𝑆HJ(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) =
∫
𝐿C(𝑥
𝐴
|sol(𝑠), 𝑥¤
𝐴
|sol(𝑠)) d𝑠 , (2)
where 𝑥
𝐴
|sol extremizes the action, with 𝑥
𝐴
|sol(𝑠0) = 𝑥
𝐴
0
and 𝑥
𝐴
|sol(𝑠1) = 𝑥
𝐴
1
. From this
definition follows the following important additivity property
𝑆HJ(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) = Extr𝑥
𝐴
𝑧

𝑆HJ(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
𝑧
, 𝑠𝑧 ) + 𝑆HJ(𝑥
𝐴
𝑧
, 𝑠𝑧 ; 𝑥
𝐴
0
, 𝑠0)

. (3)
Here Extr𝑥
𝐴
𝑧
𝐹(𝑥
𝐴
𝑧
) means that we take the extremum of 𝐹 over the range of {𝑥
𝐴
𝑧
}𝐴.
Note that this extremum is attained at 𝑥
𝐴
|sol(𝑠𝑧 ), that is the solution evaluated at 𝑠𝑧 .
The action for a perfect discretization is given by
𝑆Per({𝑥
𝐴
𝑛
}) =
𝑁
∑︁−1
𝑛=0
𝑆HJ(𝑥
𝐴
𝑛+1
, 𝑠𝑛+1; 𝑥
𝐴
𝑛
, 𝑠𝑛) . (4)
Here {𝑠𝑛}
𝑁
𝑛=0
is a choice of discrete time values and {𝑥
𝐴
𝑛
}𝐴 the corresponding set
of variables at time parameter 𝑠𝑛. This perfect action reproduces the dynamics of
4 This notion is inspired by perfect actions developed for Lattice QCD [22].
5 We allow here systems with and without reparametrization invariance. For the latter 𝑠 can be
identified with 𝑡, for the former 𝑡 is part of the variables, e.g. 𝑥
0 = 𝑡.
6 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
the continuum action in the following sense: Given boundary values (𝑥
𝐴
0
, 𝑠0) and
(𝑥
𝐴
𝑁
, 𝑠𝑁 ), the solutions, given by the extrema for the discrete action, are given by
𝑥
𝐴
𝑛 = 𝑥
𝐴
|sol(𝑠𝑛), where 𝑥
𝐴
|sol(𝑠) is the continuum solution. See [21] for an explicit
proof.
With the perfect mirroring of the continuum dynamics by the perfect discretization, one also expects that symmetries of the continuum action, that can be captured
by the discrete variables, are present for the perfect discretization.
In particular, consider a continuum action with time reparameterization invariance. That is, if for fixed 𝑥
𝐴
0
= 𝑥
𝐴(𝑠0) and 𝑥
𝐴
𝑁
= 𝑥
𝐴(𝑠𝑁 ) we have a solution 𝑥
𝐴
|sol(𝑠),
then 𝑥
𝐴
|sol( 𝑓 (𝑠)) , for a monotonically increasing function 𝑓 : R → R, is also a solution. The perfect action (4) will show a discrete mirroring of this symmetry: for fixed
boundary values 𝑥
𝐴
0
, 𝑥𝐴
𝑁
an entire family of solutions is given by 𝑥
𝐴
𝑛 = 𝑥
𝐴
|sol( 𝑓 (𝑠𝑛)).
Another property, that the perfect action (4) enjoys, is a notion of discretization
independence: The value of the perfect action (4) evaluated on a solution with given
boundary values (𝑥
𝐴
in, 𝑠in) = (𝑥
𝐴
0
, 𝑠0), (𝑥
𝐴
out, 𝑠out) = (𝑥
𝐴
𝑁
, 𝑠𝑁 ) does not depend on the
number of subdivision points, that is 𝑁. It is always given by the Hamilton-Jacobi
function of the continuum system.
Thus, the perfect action (4) is also a fixed point of the following refinement6
flow: starting from a given discrete action 𝑆D(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) for a time interval, we
subdivide this interval into two, (𝑠1, 𝑠𝑧 ) and (𝑠𝑧 , 𝑠0), and compute a new action
𝑆
0
D
(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) = Extr𝑥
𝐴
z

𝑆D(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
𝑧
, 𝑠𝑧 ) + 𝑆D(𝑥
𝐴
𝑧
, 𝑠𝑧 ; 𝑥
𝐴
0
, 𝑠0)

. (5)
The additivity property (3) of the Hamilton-Jacobi function ensures that the perfect
action (4) is invariant under this flow, 𝑆
0
Per = 𝑆Per.
This suggest two ways to calculate a perfect discretization: (𝑎) one can solve the
continuum dynamics, and compute the Hamilton-Jacobi function, which then defines
the perfect action. This procedure can be described as blocking from the continuum
[24, 25, 26], but might be only practical for free theories. Another possibility is
to start with a discrete action and subject it to a refinement flow as described in
(5). Alternatively, one can solve the corresponding fixed point conditions. The latter
method allows to find analytical expressions for perfect actions also in the case of
more complicated systems [20, 26].
The notion of perfect discretization and refinement flow applies also to the quantum case [20, 26]. The role of the Hamilton-Jacobi function is taken over by the
quantum mechanical propagator
𝐾(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) = h𝑥
𝐴
1
, 𝑠1 |𝑥
𝐴
0
, 𝑠0i , (6)
which can be defined from the path integral. The additivity property (3) translates
into the convolution property for the (continuum) propagator 𝐾C
6 We use here refinement flow instead of the more widely used term coarse graining flow, as we
first refine and then solve for the degrees of freedom added by the refinement. We will discuss in
Section 4 the notion of scale in more detail.
Spin foams, Refinement limit and Renormalization 7
𝐾C(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) =
∫
𝐾C(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
𝑧
, 𝑠𝑧 )𝐾C(𝑥
𝐴
𝑧
, 𝑠𝑧 ; 𝑥
𝐴
0
, 𝑠0)
Ö
𝐴
d𝑥
𝐴
𝑧
. (7)
We can define a quantum version of the refinement flow (5), given by
𝐾
0
D
(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
0
, 𝑠0) =
∫
𝐾D(𝑥
𝐴
1
, 𝑠1; 𝑥
𝐴
𝑧
, 𝑠𝑧 )𝐾D(𝑥
𝐴
𝑧
, 𝑠𝑧 ; 𝑥
𝐴
0
, 𝑠0)
Ö
𝐴
d𝑥
𝐴
𝑧
, (8)
where 𝐾D is a given discretization of the quantum amplitude. The convolution
property (7) of the continuum amplitude 𝐾C ensures, that it is a fixed point of the
flow defined by (8). Such fixed points can be obtained by applying (8) iteratively.
Alternatively one can directly solve the fixed point conditions. The latter method
does allow to construct propagators for e.g. the anharmonic oscillator [20] and has
been used to determine one-loop measures for the path integral [26].
We so far assumed general mechanical and quantum mechanical examples in (2)
and (6), with or without a notion of time-reparametrization invariance. If the continuum system do show time-reparametrization invariance, then the Hamilton-Jacobi
function (2) and the continuum propagator (6) will not depend on the auxiliary7 time
parameter values 𝑠0 and 𝑠1. Discretizing such systems one will find that, in most
cases, even non-perfect discrete actions and non-perfect discrete propagators will
not depend on such auxiliary parameters.
Consider, for example, a reparametrization invariant system, describing a particle
in a potential, with variables 𝑥
0 = 𝑡, 𝑥1 = 𝑞. The continuum action is given by
𝑆C =
∫
𝑑𝑠 
1
2
𝑞¤
2
(𝑡¤)
−1 − 𝑉(𝑞) 𝑡¤

, (9)
which can be discretized to
𝑆D =
𝑁
∑︁−1
𝑛=0
1
2

(𝑞𝑛+1 − 𝑞𝑛)
2
(𝑡𝑛+1 − 𝑡𝑛)
−1 −
1
2
(𝑉(𝑞𝑛+1) + 𝑉(𝑞𝑛)) (𝑡𝑛+1 − 𝑡𝑛)

. (10)
The reparametrization invariance is typically 8 broken by the discretization, i.e.
fixing boundary values (𝑞𝑁 , 𝑡𝑁 , 𝑞0, 𝑡0), the solutions for the 𝑞𝑛 and 𝑡𝑛 are unique .
The 𝑠-parameter can be understood as auxiliary time coordinate. Its nonappearance in the discretization of reparametrization invariant systems is completely
analogous to the non-appearance of spacetime coordinates in Regge calculus. We
showed that there is nevertheless a notion of (broken) reparametrization symmetry
for these systems. The same holds for (broken) diffeomorphisms in the case of Regge
calculus.
Similar concepts and strategies apply to the discretization of (quantum) field
theories. There is however an important difference between systems based on a
one-dimensional spacetime and systems based on higher dimensional spacetimes.
7 Often, the variables 𝑥
𝐴 will include a ‘physical’ time parameter, thus the 𝑠–parameter is auxiliary.
8 The symmetry is not broken for vanishing potential, as with the discretization (10) the particle
trajectory is piecewise linear and the free particle trajectory is linear in (𝑡, 𝑞) space.
8 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
Fig. 1 Left: Under refinement
of a one-dimensional discrete
system, the boundary data remains unchanged. Right: For
higher dimensions, refining
the discretization implies a refinement of the boundary. E.g.
for a discretized scalar field, a
triangular building block built
from nine “smaller" triangles
carries more boundary data
than the smaller triangles.
The refinement flow in one-dimensional systems with local 9 actions preserve this
locality. This is (typically) not the case for higher dimensional systems, where each
step of the refinement flow (typically) generates coupling between building blocks
that are farther and farther apart.
The heuristic reason for this is the following: one-dimensional systems are often
discretized by subdividing the one-dimensional space-time into edges. The ‘amount’
of boundary data is the same for one edge and for a gluing of a number of edges
into a ‘refined’ edge, see Figure 1. The finer data, which are integrated out for the
refinement flow, all reside inside the refined edge. The refinement does therefore not
introduce couplings between the data associated to different refined edges.
For higher-dimensional systems, however, the amount of boundary data increases,
when refining building blocks, see Figure 1. In many refinement schemes one therefore coarse grains the boundary data of the refined blocks, that is subdivides these
data into a coarse set and a fine set and integrates out all the finer data. As these finer
data on the boundary are shared by at least two refined blocks, this does generically
lead to couplings between these blocks. With each refinement iteration the couplings
then connect blocks that are farther and farther apart.
We will discuss in Section 5 refinement schemes, which avoid this mechanism
of producing non-local couplings. This happens by introducing a truncation for the
boundary data of the refined building blocks. Here it will be crucial to carefully
choose the truncation: in fact, it should be adapted to the dynamics of the system.
One example, where improved and perfect actions have been constructed is Regge
gravity with cosmological constant [23]. In particular the 3D action based on homogeneously curved building blocks is perfect, as the solutions are also homogeneously
curved. This provides an example where the broken diffeomorphism invariance of
3D Regge gravity with cosmological constant is regained via a refinement procedure.
Perfect actions have been also constructed for lattice QCD [24], and for linearized
field theories with gauge symmetries, including electromagnetism and 3D and 4D
gravity [25, 26]. The choice of how to coarse grain the fields should respect the
gauge symmetries [25], but there is still quite some freedom, which does influence
e.g. how non-local the resulting action is [27]. One can also import the notion of
9 Here we mean with local, actions and amplitudes which only couple variables associated to
top-dimensional building blocks.
Spin foams, Refinement limit and Renormalization 9
perfect action into the Hamiltonian framework and construct ‘perfect Hamiltonians’
[28, 29, 30, 31].
Perfect amplitudes have been constructed to one-loop order for the anharmonic
oscillator, for 3D Regge gravity, as well as for linearized 4D gravity [20, 32, 26]. In
fact, solving the fixed point equations derived from (7) leads to an alternative construction for the continuum path integral. It can in particularly be used to determine
the path integral measure [32, 33, 26].
Restoring reparametrization or diffeomorphism invariance for discretizations
comes with a number of further advantages:
• Discrete systems with diffeomorphism invariance are also discretization independent and thus perfect [20, 34]. E.g. choosing discretizations with different number
of building blocks leads to the same predictions.
• In constructing discrete actions and amplitudes one faces lots of ambiguities. As
systems with diffeomorphism invariance are perfect, and thus at a fixed point of
the coarse graining flow, these ambiguities are usually resolved. The work [20]
proofed that such ambiguities disappear for a class of one-dimensional systems.
• Restoring diffeomorphism invariance means that one can properly split the variables into physical observables and gauge degrees of freedom. One can also
define a canonical formalism for discrete (time) systems [35, 36, 37, 38, 39]. If
diffeomorphism invariance is not broken, one will obtain constraints, which are
first class [40, 41]. This does allow to derive a consistent discretization of Hamiltonian systems with diffeomorphism symmetry. Correspondingly a (discretized)
path integral with diffeomorphism symmetry, will act as a projector onto the wave
functions satisfying the constraints [20, 42].
In contrast, for systems, where diffeomorphism symmetry is broken, one has
pseudo-constraints [35, 36, 40]. These are equations of motions, which depend
very weakly on some variables — the pseudo gauge variables. Although one
could argue that the ‘problem of implementing the constraints’ , e.g. on initial
values, has disappeared, choosing the initial values freely, will typically result in
solutions with unphysical properties [35, 36, 16].
• Broken diffeomorphism symmetry leads to inconsistencies for perturbation theory. These can be resolved in a framework where diffeomorphism symmetry and
discretization independence are restored order by order [34].
The first point implies that restoring diffeomorphism invariance is equivalent
to having full control over the solutions of the system. Gravity being a non-linear
system, we can only hope for an approximation and truncation scheme. Often it is
already helpful to obtain improved (as opposed to perfect) amplitudes. These deliver discretization independent results for sufficiently coarse observables. We will
discuss in Section 5 a renormalization scheme for the construction of a family of
consistent amplitudes, which (𝑎) preserves the locality of amplitudes, (𝑏) implements a refinement flow and (𝑐) implements a truncation adapted to the dynamics
of the system.
10 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
4 The notion of scale and renormalization flow of couplings in
diffeomorphism invariant systems
Here we discuss the notion of scale and how the flow of coupling constants is
realized in diffeomorphism invariant systems. Although coarse graining/refinement
algorithms for such systems will be very similar to e.g. condensed matter systems, it
is important to note the differences in interpreting the results.
For condensed matter systems one assumes initial amplitudes at a fixed small
scale, referred to as lattice constant. Usually these amplitudes are seen as fundamental
description, from which one derives effective amplitudes to describe the dynamics
at larger scales. To this end one applies coarse graining. i.e., starting from the
fundamental lattice one coarse grains the fundamental building blocks into larger
blocks and correspondingly fundamental variables into coarser observables. One
then integrates out finer degrees of freedom, obtaining in this way an effective
dynamics for the coarser observables at a larger lattice scale. This process can be
iterated, producing effective dynamics at different lattice scales.
Often, one can describe these effective dynamics via effective actions, and these
can be parameterized via coupling constants. That is, the effective dynamics at
different lattice scales is described by effective actions having the same form, but
with different values of the coupling constants. This defines a “renormalization flow
of the coupling constants", i.e. these are functions of the lattice scale.
For diffeomorphism invariant systems the situation is different: the initial amplitudes describe a discrete system, which can have arbitrary scale. ‘Scale’ or the
‘lattice constant’ are part of the basic variables. A possible measure for scale in the
discretization of the reparametrization invariant system (10) is given by the differences (𝑡𝑛+1 −𝑡𝑛). As these are part of the dynamical variables, one needs to solve the
dynamics in order to determine their values.10 But the average size is determined by
(𝑡𝑁 −𝑡0)/𝑁, and this size can be chosen — via the boundary data — to be arbitrarily
small or arbitrarily large. This is a general property of diffeomorphism invariant
systems: the lattice scale is determined by the boundary data and the number of
building blocks used in the discretization.
If the lattice scale is chosen to be large, the discrete actions provide, however, typically bad approximations to the continuum dynamics. E.g. (10) gives
only a good approximation to the continuum dynamics, if |𝑉(𝑞𝑛+1) − 𝑉(𝑞𝑛)| 
|𝑞𝑛+1 − 𝑞𝑛|
2
/|𝑡𝑛+1 − 𝑡𝑛|
2
. Therefore, we do not interpret a given discretization of
a diffeomorphism invariant system, which breaks this symmetry, as fundamental.
Rather, it serves as an approximation to the dynamics defined by the perfect action.
Different from the condensed matter case, we therefore interpret the iterative
refinement procedure (5) as a process of improving this approximation. Although one
can extract from this refinement procedure (5) a notion of flowing coupling constants,
this does rather reflect the process of constructing better and better approximations
to the actual dynamics, as defined by the perfect action.
10 The solution will generally lead to values for the (𝑡𝑛+1 − 𝑡𝑛), which differ for different 𝑛. That is,
the lattice constant should be rather understood to be a function of (space-)time.
Spin foams, Refinement limit and Renormalization 11
This improvement of the dynamics affects in particular the action for larger
scales, that is in our example, for larger differences (𝑡𝑛+1 −𝑡𝑛). E.g. for the harmonic
oscillator, a choice for an initial discretization of the action is given by
𝑆D =
𝑁
∑︁−1
𝑛=0
1
2

(𝑞𝑛+1 − 𝑞𝑛)
2
(𝑡𝑛+1 − 𝑡𝑛)
−1 −
𝜔2
2
(𝑞
2
𝑛+1
+ 𝑞
2
𝑛
) (𝑡𝑛+1 − 𝑡𝑛)

. (11)
The corresponding perfect action is given by [20]
𝑆Per =
𝑁
∑︁−1
𝑛=0
𝜔
2

cos(𝜔(𝑡𝑛+1 − 𝑡𝑛)) (𝑞
2
𝑛+1
+ 𝑞
2
𝑛
) − 2𝑞𝑛+1𝑞𝑛

sin(𝜔(𝑡𝑛+1 − 𝑡𝑛)) . (12)
We see that 𝑆D does approximate well 𝑆Per for small values of 𝜔(𝑡𝑛+1 − 𝑡𝑛)  1, but
much less so for 𝜔(𝑡𝑛+1 − 𝑡𝑛) > 1.
The fixed point action (12) does describe a consistent dynamics, valid over all
scales. That is the dynamics at larger scales can be obtained either from probing
the action directly at larger scales (as set by the boundary conditions and number of
building blocks), or by probing the action at smaller scales but computing only the
dynamics of variables defined at larger scales. For a perfect action these two different
procedures give the same result.
Thus, the perfect or fixed point action does encode the dynamics of all scales at
once, and therefore also the renormalization flow of the coupling constants. E.g. for
(12), we declared (𝑡𝑛+1 − 𝑡𝑛) as representing a notion of lattice scale. The perfect
action is a quadratic polynomial in (𝑞𝑛+1, 𝑞𝑛). The coupling constants can be defined
to be given by the corresponding coefficients, which are functions depending on
(𝑡𝑛+1 − 𝑡𝑛). These coupling constants are therefore functions of the lattice scale,
given by the differences (𝑡𝑛+1 −𝑡𝑛). This dependence represents a physically relevant
notion of renormalization flow of coupling constants.
For diffeomorphism invariant systems, such as gravity, the scale is given in terms
of the spacetime metric. For reparametrization invariant field systems, one does add
the spacetime coordinates as variables, and a spacetime metric can be introduced as
function of these coordinates. Thus the notion of ‘running couplings’ translates into
couplings which are functionals depending on the spacetime metric.
In section 3 we mentioned that one can also determine the perfect action by
solving the fixed point conditions for the iterative refinement procedure (10). These
fixed point conditions constitute equations for the coupling constants as functions
of the (𝑡𝑛+1 − 𝑡𝑛), see [20]. Solving these equations is analogous to solving the flow
equations for the coupling constants, e.g. in the asymptotic safety approach [43].
In solving the fixed point conditions one does not necessarily need to produce a
solution by determining the coupling constants for larger scales from smaller scales.
In principle one can also determine the smaller scales from larger scales. As in
the asymptotic safety program [43], we expect this in particular to be relevant for
quantum gravity, where one rather knows the large scale dynamics, and is looking
for an UV completion.
12 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
We have discussed that for reparametrization invariant systems the renormalization flow of coupling constants appears in a different guise as compared to usual
lattice systems. But that does not mean that we can avoid the need to fine tune
coupling parameters in the initial discrete amplitudes. Finding the fixed points (that
is perfect amplitudes) via the refinement procedure (8) does require to take infinitely
many iteration steps. Without fine tuning the infinite iterations might e.g. lead to
divergent amplitudes or end up in trivial fixed points. Indeed, even for quantum mechanical systems one does need to fine tune parameters describing the path integral
measure [20, 44, 26], in order to avoid reaching either a diverging or a vanishing
amplitude at the fixed point.
Although there is such a large difference in the way lattice constants and flow
of coupling constants appear in systems with and without reparametrization (or
diffeomorphism) invariance, the actual coarse graining algorithms, e.g. the tensor
network algorithms discussed in Section 6, are often the same.
As a final note, we stress again that the “continuum limit” or “refinement limit”,
as implemented by the refinement flows (5),(8) for reparametrization invarant or
diffeomorphism invariant systems, should be seen as an auxiliary construction to
improve the discretization, and eventually to obtain a perfect discretization. For such
systems quantities like “scale” are part of the dynamical variables, we therefore do not
send a lattice constant to zero. In loop quantum gravity and spin foams, observables
which can be used to identify a scale, like areas and volumes, do have a discrete
spectrum in the quantum theory [45], with a minimal non-vanishing eigenvalue. This
physical notion of discreteness is expected to be preserved under the refinement limit
[46].
5 The consistent boundary formalism
Many discretized quantum systems, including spin foams, are formulated in terms of
amplitudes that localize onto building blocks. The amplitude for a lattice built out of
many building blocks is then given by the product over the amplitudes associated to
each of the building blocks. Coarse graining such a lattice, i.e. integrating over some
choice of finer data, leads generically to couplings between neighbouring building
blocks. Specifically, one can expect a coupling between two building blocks to appear,
if one integrates over some (finer) boundary data that are shared by both building
blocks. Iterated coarse graining steps lead then to couplings between building blocks
that are farther and farther apart.
Such non-local amplitudes are difficult to deal with. They would in particular
require a profound change of frameworks used in (loop) quantum gravity, e.g. the
generalized boundary formalism [47, 48] or the canonical formalism. Note that
Spin foams, Refinement limit and Renormalization 13
a canonical formalism can also be defined for discrete systems and in particular
triangulations [38], but this requires11 an action localized onto building blocks.
In the following we will discuss the consistent boundary formalism [49, 50],
which allows to keep the locality of amplitudes. Here we trade, in a sense, non-local
couplings for building blocks with finer and finer boundary data. Indeed, gluing
building blocks (in 𝑑 ≥ 2 spacetime dimensions), each with a given amount of
boundary data, we usually obtain a building block that has even more boundary data,
see Figure 1. Instead of referring to the glued building blocks as being larger12, we
say that these come with finer boundary data.
Even if one might be able to construct the amplitudes for arbitrarily fine boundary
data, one often rather wishes to compute with a certain coarse set of boundary data.
Here we wish again for a notion of ‘perfect’ amplitudes, i.e. amplitudes which mirror
exactly those obtained in an infinite refinement limit for the boundary data. Such a
notion is given by cylindrically consistent amplitudes.
To explain this notion, we will shortly review some formalism. We can associate a
boundary Hilbert space H𝑏 to a given building block, or more generally a spacetime
region. The label 𝑏 will indicate the fineness of the boundary (data). We will assume
a directed partial ordering ≺ on the set of labels: 𝑏 ≺ 𝑏
0 means that 𝑏
0
carries a finer
set of boundary data than 𝑏. We will then assume that for each pair 𝑏 ≺ 𝑏
0
, there
exists an embedding map
𝜄𝑏
0𝑏 : H𝑏 → H𝑏
0 . (13)
These maps have to satisfy 𝜄𝑏
00𝑏
0 ◦ 𝜄𝑏
0𝑏 = 𝜄𝑏
00𝑏, for any triple 𝑏
00  𝑏
0  𝑏.
The embedding maps relate coarser to finer Hilbert spaces and thus allow us
to interpret coarse boundary data in terms of finer data. Given a directed partial
ordered set of labels {𝑏}, associated Hilbert spaces and consistent embedding maps,
a continuum Hilbert space H can be defined as inductive (or direct) limit:
H = ∪𝑏H𝑏/∼ . (14)
That is, one takes the disjoint union of all Hilbert space H𝑏, but mods out by an
equivalence relation. Two states 𝜓𝑏 and 𝜓𝑏
0 are equivalent, if there exists a refinement
𝑏
00, with 𝑏
00  𝑏 and 𝑏
00  𝑏
0
, and such that 𝜄𝑏
00𝑏 (𝜓𝑏) = 𝜄𝑏
00𝑏
0 (𝜓
0
𝑏
). In words, two
states are equivalent, if they can be refined to the same state. To obtain a Hilbert
space one takes a completion of this union. To this end, one demands13 that the inner
products for the Hilbert spaces H𝑏 are also cylindrically consistent, that is satisfy
11 One can also define a canonical formalism for discrete systems on a regular lattice with non-local
actions. But a framework for systems on non-regular lattices with non-local actions has, to the best
knowledge of the authors, not been developed yet.
12 In gravity the size of the building block would be rather part of the variables.
13 This means that the embedding maps are isometries. In quantum gravity one differentiates between
kinematical and physical Hilbert spaces and inner products. One demands isometric embedding
maps for the inductive limit of the kinematical Hilbert spaces. As we will discuss below, for the
construction of cylindrically consistent amplitudes one should choose the embedding maps to be
‘dynamical’. Such dynamical embedding map might also include a projection (which implements
14 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
h𝜓𝑏 |𝜒𝑏i𝑏 = h𝜄𝑏
0𝑏 (𝜓𝑏)|𝜄𝑏
0𝑏 (𝜒𝑏)i𝑏
0 (15)
for any pair 𝑏
0  𝑏.
Canonical loop quantum gravity is based on such constructions of kinematical
continuum Hilbert spaces [51, 52, 53, 54, 55, 56]. Here we emphasize ‘kinematical’, as the embedding maps implement a notion of localizable kinematical vacuum
states, which can be also understood as being derived from amplitudes of topological
quantum field theories [56]. The Ashtekar-Lewandowski [51, 52] vacuum is peaked
on sharply vanishing electric fluxes, whereas the (possibly quantum deformed) 𝐵𝐹-
vacuum [54, 55, 56] is based on sharply vanishing (quantum deformed) curvature.
The embedding maps act by putting all finer degrees of freedom into the corresponding vacuum state. We will see below that it would be ideal to have rather embedding
maps, which put the finer degrees of freedom into a physical vacuum state, that is a
vacuum state defined by the dynamics of the system.
Operators O on H can be defined as families of operators {O𝑏}𝑏, which are
cylindrically consistent, that is satisfy 𝜄𝑏
0𝑏O𝑏 (𝜓𝑏) = O𝑏
0 (𝜄𝑏
0𝑏 (𝜓𝑏)) for all 𝑏
0  𝑏.
The different vacua and associated embedding maps do also implement different
notions of coarse graining for the operators and corresponding classical phase space
functions [57, 58].
Let us assume, that we have a directed and partially ordered set of boundary
Hilbert spaces {H𝑏}𝑏, with consistent embedding maps, which do not necessarily
correspond to the kinematical Hilbert spaces discussed above. A cylindrically consistent set of amplitudes {A𝑏}𝑏 is then defined to be a set of linear functionals on
H𝑏, satisfying A𝑏 (𝜓𝑏) = A𝑏
0 (𝜄𝑏
0𝑏 (𝜓𝑏)) for every pair 𝑏
0  𝑏, or equivalently
A𝑏 = 𝜄
∗
𝑏
0𝑏 A𝑏
0 , (16)
where 𝜄
∗
𝑏
0𝑏
denotes the pullback of 𝜓𝑏
0𝑏.
The cylindrically consistent amplitudes allow us to formally define continuum
amplitudes on the continuum Hilbert space (14). It also makes precise the notion of
exactly mirroring the continuum dynamics: the embedding maps allow to interpret
discrete states 𝜓𝑏 as continuum states, and the cylindrically consistent amplitudes
make sure that one obtains the same results for different refinements (i.e. embeddings
to different Hilbert spaces H𝑏
0) of a given boundary state 𝜓𝑏.
How to construct such cylindrically consistent amplitudes? This can again be done
in an iterative procedure. Starting with initial amplitudes A𝑏 for building blocks with
boundary 𝑏, we glue these building blocks to a block with finer boundary 𝑏
0
, see
Figure 2. The gluing operation includes to integrate the product of amplitudes over
the data that become bulk in the new building block. In this way we obtain an
amplitude A𝑏
0 for a finer boundary.
To improve the discrete amplitudes in an iterative scheme, similar to the ones
discussed in Section 3, we need a fixed point condition. To this end we need to
construct out of A𝑏
0 an amplitude for a building block with boundary 𝑏. Thus we
constraints), and might therefore not be isometric. One can still demand isometry for the physical
inner product, this will be however equivalent to demanding cylindrically consistent amplitudes.
Spin foams, Refinement limit and Renormalization 15
Fig. 2 Schematics for coarse graining spin foam amplitude: among the degrees of freedom, some
(here in red) are defined as fine and summed over. The remaining effective amplitude has a refined
boundary 𝑏
0
. Embedding maps 𝜄𝑏𝑏0 in blue map to the original Hilbert space of the coarse boundary
𝑏 and we define the renormalized amplitude A0
𝑏
.
use an embedding map to define an improved amplitude A0
𝑏
:
A0
𝑏
= 𝜄
∗
𝑏
0𝑏
 ∑︁
bulk
Ö
𝑖
A𝑖,𝑏!
. (17)
This process can be iterated, until a fixed point is reached, that is
Afix
𝑏
= 𝜄
∗
𝑏
0𝑏
 ∑︁
bulk
Ö
𝑖
Afix
𝑖,𝑏!
. (18)
If Afix
𝑏
does not depend on the choice of the finer boundary 𝑏
0
in this construction,
it can serve as the 𝑏–component of a cylindrically consistent family of amplitudes.
Note that this is often not the case, if 𝑏
0
is not sufficiently fine. But for fixed 𝑏
and finer and finer 𝑏
0
, one uses a finer and finer bulk and boundary discretization
to compute the amplitude for a coarse boundary 𝑏. Thus the series of amplitudes
{Afix
𝑏
(𝑏
0
)}𝑏
0 is expected to converge, see [49] for examples.
The resulting fixed point amplitudes will depend on the choice of embedding maps
𝜄𝑏
0𝑏, and might lead to non-sensible results for certain choices [49]. E.g. choosing
the kinematical embedding maps described above will often result in amplitudes that
just describe the associated vacuum states of topological field theories, even if the
starting point is a theory with propagating degrees of freedom.
To avoid this, it is important to determine the embedding maps from the dynamics
of the system. This also means that the embedding maps might change throughout
the coarse graining algorithms. Below, we will describe tensor network algorithms,
which do implement embedding maps, adapted to the dynamics.
The need for choosing embedding maps, which are informed by the dynamics, is
even more important for systems with diffeomorphism symmetry. In fact, the ideal
embedding maps are given by amplitudes describing the evolution of a coarser into
a finer boundary. To explain this, we remind the reader that for systems with diffeomorphism symmetry the path integral does not implement a proper time evolution,
but is rather a projector onto the space of gauge invariant, so-called physical, states.
16 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
Assume we have a way to embed states associated to discrete boundaries 𝑏 ≺ 𝑏
0
into a continuum Hilbert space, and that we can compute the continuum path integral
‘propagating’ the embedded states defined from 𝑏 to states defined from the finer 𝑏
0
.
The resulting amplitude A𝑏
0𝑏 then (𝑖) project out any gauge dependence from the
𝑏-states, and (𝑖𝑖) associates to all the finer degrees of freedom a physical vacuum
state [59].
An ideal choice for the embedding maps is then given by these refining amplitudes
𝜄𝑏
0𝑏 = A𝑏
0𝑏. The reason is that with this choice, we satisfy the cylindrical consistency
condition (16) for the amplitudes A𝑏 ≡ A𝑏∅ [50]. Here A𝑏∅ is constructed as
described above, with 𝑏 being a general boundary label, and ∅ denoting the ‘empty’
boundary with no boundary data. That is we compute the continuum path integral
for a building block with one boundary 𝑏, which can be interpreted as no-boundary
state [47, 38].
The consistency condition can now be expressed as
A𝑏∅ = A𝑏𝑏0 ◦ A𝑏
0 ∅ , (19)
where ◦ includes integrating or summing over the data associated to the boundary
𝑏
0
. This has to hold for any 𝑏
0  𝑏. We assumed that the amplitudes result from
a continuum path integral, they should therefore be discretization independent. Eq.
(19) does express such a notion of discretization independence: namely that the final
amplitude should not depend on the number of building blocks or evolution steps.
We thus see that for diffeomorphism invariant systems, the embedding maps
should be given by the amplitudes. In this way the embedding maps do also describe
the physical vacuum state for the given system. These concepts can be realized for
topological quantum field theories [59, 56].
Naturally, the situation is much more involved for systems with propagating degrees of freedom. Often, one can only resort to numerical coarse graining algorithms.
We will discuss next tensor network algorithms, which implement a version of the
coarse graining flow (17), with a dynamically determined embedding map. In fact,
embedding maps are constructed using a localized form of the transfer operator
method, which also serves to identify vacuum states.
6 Tensor Network Renormalization
A concrete numerical realization of the consistent boundary formulation for physical
systems are tensor network methods. Here we mostly discuss the “Tensor Network
Renormalization Group” (TNRG) [60] as variations of it were used in all spin
foam related research. Similar ideas were originally invented for 1D systems, called
“Density Matrix Renormalization Group” [61], and TNRG can also be understood
as a generalization of corner transfer matrix methods for 2D systems [62]. Tensor
network coarse graining methods were further developed to include entanglement
Spin foams, Refinement limit and Renormalization 17
filtering [63, 64], with “Tensor Network Renormalization” as its most recent variant
[65, 66, 67].
The key idea of TNRG is to cast the partition function of a physical system into the
form of a tensor network, a contraction of tensors, and then manipulating this network
to approximate the partition function by a coarser network of effective tensors. This
defines a renormalization group flow of tensors, while keeping the description of
the system local: tensors only interact with their direct neighbours. Here, a tensor
is a multidimensional array associated to a region of the physical system. Its labels
correspond to (a basis of) the boundary data of that region, and for each choice of
boundary data it stores the associated amplitude. In this sense, a tensor is similar to
spin foam amplitude(s) as it associates an amplitude to a region as a function of its
boundary data [68, 69]. We represent such a tensor pictorially by a node with several
legs, one leg for each index of the tensor, which in turn corresponds to a boundary
datum. Note that these tensors do not make a reference to a background spacetime;
they merely encode the degrees of freedom of the system. In this regard they are well
suited to be applied to background independent approaches to quantum gravity.
Having identified a tensor as the amplitude associated to a region of the system,
the next step is to glue tensors together. To do so we identify the shared boundary
data of two tensors and sum over all possible values this shared data can take, i.e.
we contract their indices. Pictorially we represent this contraction by connecting
the respective legs of the tensors. Continuing this process, we build a network of
connected tensors, whose contraction defines the partition function.
The goal of a coarse graining step is to approximate the original tensor network
by a coarse tensor network by renormalizing the tensors. The coarse tensor network
is then the starting point for the next iteration of the algorithm. There exist many
realizations of the TNRG and they all have two steps in common: explicit summation
over fine (bulk) degrees of freedom as well as variable transformations and truncations of (boundary) degrees of freedom to define effective boundary Hilbert spaces.
These variable transformations play the role of (inverse) embedding maps mentioned
above, as they directly translate fine into coarse degrees of freedom. Crucially, the
embedding maps are computed from the tensors in each iteration of the algorithm
via a singular value decomposition. Thus, the embedding maps can change in each
iteration and are in fact chosen according to the dynamics encoded in the tensors.
Without going into the details of the algorithms, we want to briefly explain the
role and importance of the singular value decomposition (SVD) in defining the
embedding maps. A SVD decomposes a matrix 𝑀 into two unitary matrices 𝑈 and
𝑉 and a diagonal matrix 𝜆, 𝑀 = 𝑈𝜆𝑉†
. It is applicable to real and complex matrices,
where 𝑀 need not be a rectangular matrix. The matrices 𝑈 and 𝑉 are matrices of
left and right singular vectors respectively, the entries 𝜆𝑖 of the diagonal matrix 𝜆
are called singular values. Crucially, the singular values are real, non-negative and
ordered in size, 𝜆1 ≥ 𝜆2 ≥ · · · ≥ 𝜆𝑁 ≥ 0. Hence, the size of the singular values
relative to the largest one determine how relevant the associated singular vectors
of 𝑈 and 𝑉 are to reconstruct 𝑀. On the other hand, we can define the optimal
approximation (in the least square sense) of 𝑀 by a matrix of rank 𝐷 < 𝑁 by setting
all singular values 𝑖 > 𝐷 to zero [60, 70]. So, if the size of singular values decreases
18 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
rapidly relative to the largest ones, it is possible to well approximate the matrix 𝑀
by a matrix of lower rank.
Fig. 3 After the contraction of fine indices (red), we obtain a new tensor with eight legs. To
decompose it, we turn it into a matrix by grouping its indices into two groups: the upwards pointing
indices form one group, with all remaining indices in the other. After the SVD, we obtain two
tensors, a 3-valent and a 7-valent one. We use the 3-valent one as an embedding map, as it translates
fine into coarse degrees of freedom.
How can this matrix decomposition be used to coarse grain tensors or amplitudes?
Ideally we would like to directly split tensors into multiple tensors of lower rank.
We can then recombine those into new effective tensors by contracting the original
indices. Unfortunately, a decomposition analogous to SVDs does not exist for tensors.
Instead, we rearrange the tensor into a matrix, by grouping its indices into two matrix
indices. These matrix indices simply label the product basis of the boundary Hilbert
spaces of the grouped tensor labels. Now, we decompose this matrix using a SVD:
the matrices 𝑈 and 𝑉 now define the variable transformations of the old product
basis into a new effective one labeled and ordered by the singular values. We show
an example of such a decomposition in fig. 3. From the relative size of these singular
values then directly follows the relative relevance of the corresponding singular
vectors for reconstructing the tensor. With this information, we truncate the most
irrelevant singular values / vectors, e.g. by always truncating after a fixed number of
singular values or only considering singular values above a certain size relative to
the largest one. Once we have obtained the singular vectors, we translate the product
basis back into the original tensor indices and thus define a split tensor.
One step of a coarse graining algorithm is illustrated in figs. 3 and 4. First, we
sum over fine degrees of freedom resulting in a new tensor with more boundary
data. We rearrange its indices with the goal to split into two tensors, a 3-valent one
containing the two upwards-pointing indices and a 7-valent one with the remaining
indices. The new edge of the tensors will be labeled by the singular values obtained
in the decomposition. The 3-valent tensor defines a unitary embedding map. Without
truncations they act as isometries between different basis of the boundary Hilbert
spaces. However, truncations are necessary, since the coarse boundary Hilbert spaces
grow exponentially with each iteration. Keeping track of the size of the truncated
singular values (relative to the largest ones) makes it possible to characterize the
truncation error. In the final step, the fine boundary data of the tensors get contracted
Spin foams, Refinement limit and Renormalization 19
with the derived 3-valent embedding maps, resulting in a renormalized tensor with
coarse boundary data.
Fig. 4 After the contraction
and computation of embedding maps via a singular value
decomposition, we contract
all fine boundary legs of the
effective tensor with embedding maps. They translate
fine into coarse degrees of
freedom and introduce truncations. A coarse network of
renormalized tensors remains.
6.1 Tensor networks and spin foams
In many ways, TNRG is well suited to be applied to spin foams. The method does not
require a background spacetime, the concept of tensors and their boundary data is
similar to spin foam amplitudes and the method, in contrast to Monte Carlo sampling,
works well for complex and oscillating amplitudes : in TNRG we explicitly sum over
fine degrees of freedom instead of sampling over them. Additionally, TNRG coarse
graining is performed locally, it is not necessary to consider the entire system at once.
However, spin foams cannot be readily cast into tensor network form for two reasons:
firstly, tensor networks are built under the assumption that degrees of freedom are
only shared between two tensors. For spin foams this condition is not fulfilled:
here, tetrahedra and triangles are decorated by algebraic data. While a tetrahedron
is only shared among two 4-simplices, a triangle can belong to several 4-simplices.
Assigning a tensor to each 4-simplex, only a part of the spin foam state-sum can be
expressed as a contraction of a tensor network. This insight is useful for optimizing
numerical algorithms [71], yet it is not sufficient for coarse graining à la TNRG. As
we will argue below, spin foams require a generalization of this formalism called
decorated tensor networks.
The second obstacle is that TNRG methods require finite tensors, e.g. with finite
dimensional boundary Hilbert spaces. In spin foams the representation labels on
faces are typically unbounded. Introducing a cut-off on representation labels breaks
gauge symmetry. A notable and physically relevant exception are spin foams with
non-vanishing cosmological constant, where the gauge-invariant cut-off is inversely
proportional to the square-root of the cosmological constant. In recent years, several
different spin foam models have been proposed [72, 73, 74, 75, 76]. One well-known
3D spin foam model with cosmological constant is the Turaev-Viro model [77],
20 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
which uses a quantum deformation of SU(2) [78]. Such quantum deformations are
also used in TNRG applications to (analogue) spin foam models [79, 80, 81].
6.2 Models with global symmetry: spin net models
TNRG methods are primarily aimed at condensed matter systems with a global
symmetry, the 2d Ising model being a prime example [60, 66]. Without external
magnetic field it possesses a global Z2 symmetry. Thanks to this property, it is
straightforward to cast this model into tensor network language. One way to do so is
to expand the system in terms of irreducible representations of its symmetry group,
analogous to the familiar harmonic analysis of SU(2) used in LQG and spin foams.
The boundary Hilbert spaces are tensor products of representation spaces of the
underlying group where the tensor encodes the coupling rules. This construction
(and the differences and similarities to spin foams) was first presented in [82] for
finite groups before it was extended to quantum groups in [80, 79]. Such models
with global symmetries are called spin net models.
TNRG methods were applied to 2D spin net models for various symmetry groups,
namely finite Abelian groups Z𝑞 [68], the finite non-Abelian permutation group 𝑆3
[83] and the quantum group SU(2)𝑘 [79]. Models with SU(2)𝑘× SU(2)𝑘 symmetry [81] mimic the construction of Euclidean 4D spin foam models, such as the
Barrett-Crane [84] and the EPRL model [85]. These papers show a gradual increase
in complexity of the models, e.g. non-Abelian models are more challenging than
Abelian ones due to higher dimensional representation spaces. Additionally, representation theory is used to optimize the algorithm and improve the interpretation of
the coarse graining flow. Using the coupling rules, we can bring the matrix that we
intend to split by a SVD into a block diagonal form, where each block is labeled by a
representation label. Then, we perform a SVD for each block, which is faster due to
the smaller size of the matrices, and label the new tensor indices with the block label.
Thus, we maintain the original Hilbert space interpretation of the model, allowing
for a more physical interpretation of the flow and fixed points. For more detailed
explanations we refer the interested reader to the respective papers [68, 83, 79, 81]
or this recent review [86].
The TNRG method is ideal to identify different phases of the model and map
out its phase diagram. Here we define a phase as the region in parameter space for
which the system flows to the same attractive fixed point under renormalization.
We distinguish these fixed points by how many non-vanishing singular values are
associated with the representation labels. Note that all these fixed points possess
only finitely many degrees of freedom and thus describe topological theories.
In case the theory possesses multiple phases, we find phase transitions, which can
feature interesting dynamics. Using TNRG methods, we gain insights into whether
a phase transition is of first or higher order. For a first order transition the system
quickly converges to either of the final two fixed points, no matter how close we
tune the parameters to the transition. The behavior is starkly different for transitions
Spin foams, Refinement limit and Renormalization 21
of higher order: close to the phase transition the system remains almost the same
for a number of iterations before it converges to either of the attractive fixed points.
Moreover, the closer one tunes towards the transition, the system remains almost
the same for more and more iterations. This indicates the presence of a repulsive
fixed point and an (almost) scale invariance. Additionally, close to this transition,
the singular values only slowly decrease in size and truncations cannot be justified
as the largest truncated singular value is close to the smallest kept one. This shows
that more and more degrees of freedom are relevant, which hints at a diverging
correlation length. In tensor network language, where we describe the system by
locally interacting amplitudes, this translates to infinitely large boundary Hilbert
spaces.
Before we discuss renormalizing gauge theories (for finite and quantum groups)
let us briefly mention some disadvantages of TNRG that were addressed in later
schemes like Tensor Network Renormalization (TNR) [66]. In particular for higher
accuracy, i.e. taking many singular values into account, TNRG converges to “unphysical” fixed points. They are of a particular form and highly dependent on the
initial conditions, which can obstruct identifying the correct renormalization group
flow and universality classes. This issue is addressed by entanglement filtering: it
identifies and removes short scale entanglement, which avoids the occurrence of
these particular fixed points, and leads to a proper renormalization group flow and a
better approximation of fixed points on second order phase transitions.
6.3 Local symmetries: decorated tensor networks and the fusion basis
As mentioned above, for systems with local gauge symmetry, like spin foams, we
cannot readily apply methods like TNRG. Gauge systems encode redundantly degrees
of freedom into local variables, which are subject to Gauss constraints. This increases
the computational costs for TNRG, as it scales exponentially with the number of
variables per building block.
Instead of expressing lattice gauge theories strictly in tensor network language,
[69] proposes to use decorated tensor networks. Here decorations refer to labels
associated to lower dimensional boundary components. We consider the amplitudes
associated to spacetime regions and their boundary states, e.g. 3D cubes equipped
with spin network states, as the fundamental objects of the system which we intend
to renormalize. Coarse graining is performed analogous to TNRG methods: these
amplitudes are split by using a SVD and then rearranged into new effective ones,
where we sum over bulk degrees of freedom. The key to this algorithm is the
boundary Hilbert space: firstly, to implement this procedure economically, we solve
for all Gauss constraints and explicitly express redundant variables as functions of
the remaining ones. This corresponds to choosing a maximal tree in the spin network.
Secondly, this maximal tree must be chosen with the intended splitting in mind: the
remaining variables are distributed equally across the two split amplitudes and the
data shared between them. Given this distinction, we define matrices that can be split
22 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
by a SVD. Variables belonging to either split amplitudes are summarized in either
index of the matrix, while we keep the shared variables fixed. We then perform the
decomposition for each shared configuration, which reduces numerical costs and
ensures the explicit reconstruction of the amplitude in terms of the original degrees
of freedom. Finally, the maximal tree is adapted again for the gluing of partial
amplitudes into a final effective one. This algorithm is illustrated in fig. 5. To lowest
accuracy, we keep a single singular value per shared configuration of the original
amplitude. In case we retain more singular values, each face of the renormalized
amplitude carries a tensor network of additional indices with one index per face.
This gives the name to this algorithm as the tensor network is “decorated” with an
intricate boundary Hilbert space. This algorithm was successfully applied to 3d Z2
lattice gauge theory and identified the phase transition between weak and strong
coupling phase to reasonable accuracy [69].
Fig. 5 Graphical illustration of the decorated tensor
network coarse graining algorithm for Abelian lattice
gauge theories: The boundary
Hilbert space is spanned by
spin network states. The bold
edges show the non-gauge
fixed variables. These cubes
are again split by a singular
value decomposition in two
different ways. The variables
must be adapted to the splitting, e.g. we must have data
shared between both split
amplitudes. Eventually, the
resulting prism amplitudes
are recombined into a coarse
grained cube.
Building on this foundation, the algorithm was extended to non-Abelian lattice
gauge theory in [87] and tested successfuly for the finite group 𝑆3. The general
procedure is similar to the Abelian case, however the basis transformations are
considerably more complicated as they involve a switch between spin network and
holonomy basis via group Fourier transform [82].
Beyond this successful extension of the algorithm to non-Abelian theories, it also
underlines two important facts: firstly, the choice of variables, and thus observables
described, is crucial in coarse graining algorithms. To preserve the interpretation
of the theory, the renormalized theory must be capable of capturing the coarse
observables associated with its underlying discretization. To do so, we must choose
coarse observables and variables among the original fine ones and adapt the algorithm
accordingly to describe these observabes. Secondly, for non-Abelian theories, the
spin network basis is unstable under coarse graining, as Gauss constraint violations,
Spin foams, Refinement limit and Renormalization 23
also known as torsion degrees of freedom, appear from originally gauge invariant
amplitudes [88, 58, 89].
Both aspects are solved by using the fusion basis for 3D lattice gauge theory.
The fusion basis [56, 90] is a gauge-invariant basis for lattice gauge theories that
a) organizes the degrees of freedom according to a coarse graining (also known as
fusion) scheme and b) is able to represent torsion degrees of freedom.
For example, consider a 3D cube with six plaquettes. Each plaquette can carry a
curvature and torsion excitation. This excitation can be measured by a (generalized)
Wilson loop around a given plaquette and is characterized by a pair of quantum
numbers. Pairs of plaquettes can be fused — correspondingly one can fuse the elementary plaquette excitations. These fused excitations can be again characterized by
a pair of quantum numbers, arising from a Wilson loop around the fused plaquettes,
and so on. This information can be encoded into a (fusion) tree, which has one leave
for every elementary plaquette, and carries a pair of quantum numbers on every leave
and branch. The quantum numbers are subject to fusion rules, whose precise form
depends on the gauge symmetry (quantum) group.
Gluing cubes to larger blocks we also glue the trees to larger trees. We can then
apply a tree (i.e. variable) transformation, such that we can fuse the excitations
associated to elementary plaquettes, which are coarse grained to effective plaquettes
for the larger building blocks, see Fig. 6. Note that this allows us access to the
(coarser) Wilson loop observables around these effective plaquettes.
Fig. 6 Choice of fusion tree for coarse graining. The left side shows a fusion tree for two glued 3d
cubes. Each end represents an elementary plaquette. The shown fusion tree directly fuses pairs of
elementary plaquettes (green and red) into coarse plaquettes.
[91] details the construction of a decorated tensor network algorithm for 3d lattice
gauge theories with underlying quantum group SU(2)𝑘 symmetry. As outlined the
algorithm allows access to coarse grained Wilson loops. One application is a test
of the area law for Wilson loop operators in the strong coupling regime [91]. The
algorithm allows us to identify strong and a weak coupling regimes and the study of
how the critical coupling changes as function of the quantum group level 𝑘 [91].
In a nutshell, TNRG based coarse graining algorithms are a concrete numerical realization of the consistent boundary formulation implemented and tested for 2D spin
net models and 3D models with local Abelian and (q-deformed) non-Abelian gauge
symmetry. Embedding maps are derived directly from the amplitudes and define effective coarse degrees of freedom from fine ones depending on their relevance to the
dynamics. Strong arguments for TNRG methods are their robust ability to identify
different phases of the theory, exploration of the system near phase transitions and
24 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
their applicability to models with (complex) oscillatory amplitudes. Models with
local gauge symmetries require special care, due to redundant local variables as well
as the instability of the spin network basis under coarse graining. The fusion basis
in 3d is an intriguing solution to these problems, as it is stable under coarse graining
and allows us access to coarse (Wilson loop) observables.
Beyond the development of (decorated) tensor network methods for 4D spin
foams and lattice gauge theories, spin foams pose additional challenges. Efficient
algorithms for evaluating spin foam amplitudes and summing over (fine) degrees of
freedom are indispensable. Thanks to progress over the last few years [92, 93, 71,
94, 95, 96, 97, 98], it is hopefully only a question of time until coarse graining of
full 4D spin foams can be tackled. So far, such explorations were only possible by
significantly restricting spin foam configurations, which we will detail below.
7 Restricted spin foam models
The main idea of restricted spin foam models is to define a subset of the full spin
foam path integral. To develop an iterable coarse graining method, it is convenient
to choose a 2-complex more general than a triangulation, e.g. one with hypercubic combinatorics. An extension of the Riemannian EPRL model [85] to general
2-complexes was defined in [99]. Instead of summing over all possible shapes of
polyhedra, encoded as intertwiners, only specific ones are allowed, typically given
by coherent Livine-Speziale intertwiners [100] peaked on the shape of a classical
polyhedron, e.g. a cuboid. Depending on the polyhedron at hand, additional restrictions on the areas of the faces might arise, which furthermore reduce the number of
summations in the path integral. In this case, polyhedral restrictions were proposed
in [101, 102, 103, 104]. Here we will focus on cuboids [101] and frusta [102, 103]
as these were investigated in the context of renormalization. Cuboids are the 3D
analogue of rectangles, where all angles between faces are rectangular and the areas
of opposite faces must agree. Eight cuboids are then combined into a hypercuboid,
which describes flat space-time with metric discontinuities and torsion [101]. Frusta
on the other hand are 3D generalizations of trapezoids and can be seen as a generalization of the cuboid case. In 4D, two cubes and six frusta form a hyperfrustum,
which describes the transition from a cube to a cube of a different size. In fig. 7
we show illustrate the 3D boundary of a hyperfrustum. Therefore this model can be
understood as a potential cosmological subsector of spin foam models describing
the expansion / contraction of 3D cubulations [102].
The second vital ingredient is the semi-classical approximation of the spin foam
amplitudes, in particular the vertex amplitudes. These are hard to compute in the
quantum regime, even more so for hypercubic 2-complexes [105]: the vertex amplitude is defined as a contraction of more intertwiners compared to a 4-simplex and
these intertwiners are of a higher valence. The increase in numerical costs is drastic,
which makes it impossible to explore the amplitude beyond small spins. While further numerical optimizations are possible, approximating the full vertex amplitude
Spin foams, Refinement limit and Renormalization 25
Fig. 7 The 3d boundary of a
hyperfrustum: Two 3D cubes
of different size are connected
to each other via six 3D frusta,
generalizations of trapezoids.
by its semi-classical approximation is indispensable to study coarse graining. The
derivation of a semi-classical formula via stationary phase analysis is completely
analogous to the 4-simplex case [10, 11]. Thanks to using fixed coherent intertwiners, it is straightforward to derive a closed formula for the asymptotic expression
of the vertex amplitude. To summarize, intertwiner restrictions and the asymptotic
formula for spin foam amplitudes provide readily computable amplitudes as well as
restrictions on the configurations to sum over. These drastic simplifications make
spin foam model simulations on large 2-complexes with multiple vertices accessible.
After this basic outline on the definition of the model, let us briefly explain the
coarse graining method as it uses the ideas of the consistent boundary formulation,
yet employs further approximations to derive a renormalization group flow. Again,
embedding maps are used to relate boundary Hilbert spaces, e.g. the one of a subdivided hypercuboid to the Hilbert space of a coarse hypercuboid. These embedding
maps are, however, not dynamical, and instead geometrically motivated. Take again
the example of a hypercuboid: a refined hypercuboid, consisting of 16 hypercuboids,
gives rise to a coarse hypercuboid, whose square areas are given by the total area
of the subdivided squares. Hence, a coarse hypercuboid amplitude is defined as a
superposition of all refined amplitudes giving rise to this coarse geometry.
In contrast to TNRG methods, the amplitude itself is not used to derive the renormalization group flow; instead we compare expectation values of observables for
a coarse and fine 2-complex while keeping the boundary data fixed, such that we
represent the same transition in both cases. These expectation values are computed
by numerical integration techniques [106]. For the results to agree and the theory
to give consistent predictions, we must adapt the parameters in the coarse and fine
cases. If the expectation values (approximately) match, the coarse amplitude can
be understood as the effective description of the fine one, which defines a renormalization group flow of the amplitudes projected onto the original parametrization
of the amplitude. Because of this projection, this method washes out details of the
renormalized amplitude. Therefore, as for other renormalization methods, we obtain a flow under certain assumptions and truncations, which necessarily must to be
eventually lifted to check its viability.
For the renormalization group flow studied for cuboids [44, 107] and frusta [108],
one parameter plays a crucial role, the exponent of the face amplitude. It is added by
hand to reflect an ambiguity in the definition of the EPRL model14 without changing
14 This ambiguity can be fixed by demanding invariance of the face amplitude under subdivisions
of the faces [109].
26 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
the overall form of the amplitude, and can be seen as a modification of the path
integral measure. In the cuboid case, the face amplitude can be translated into (a
certain power of) the volume of a hypercuboid. A similar path integral measure has
been discussed in quantum Regge calculus [110]. This exponent has a strong effect
on the scaling behavior of the amplitude affecting in the renormalization group flow:
for both cuboids and frusta indications for a UV-attractive fixed point were found,
which indicates a second order phase transition. Indeed, this might be related to a
restoration of (an Abelian subgroup of) diffeomorphisms. Furthermore, in the frusta
setting the parameter space included gravitational and cosmological constants, which
might be related to UV-repulsive directions (for the transitions considered). Further
research, in particular lifting of the assumptions mentioned above, is necessary to
show whether these results are robust.
In addition to coarse graining calculations, the restricted spin foam models additionally opened the door towards exploring observables on such quantum spacetimes, e.g. the spectral dimension [111] and spin foam matter systems [112]. However, while these first insights are valuable, the restrictions on the spin foam path
integral must eventually be lifted. Unfortunately, the large numerical costs in the
quantum regime [105] are an obstacle, which is less pronounced for triangulations.
An interesting approach, which picks up the idea to utilize the semi-classical approximation of the vertex amplitude while barely restricting the path integral are
effective spin foam models.
8 Effective spin foam models and their refinement limit
The various methods for determining the renormalization flow via iterative coarse
graining and refining require some control on the dynamics of the underlying discrete theory. Spin foam models on the other hand have complex and complicated
amplitudes, making the assessment of spin foam dynamics difficult even for quite
coarse triangulations. Although there have been recent improvements of numerical
techniques for spin foams [97, 71, 92, 93, 113], the amount of numerical resources
required remains challenging.
Recently, a new family of gravitational spin foam models, which go by the name
‘effective spin foams’, have been constructed in [94, 95, 114]. These new models
have numerically accessible amplitudes with a transparent structure, while keeping
the universal dynamical properties of spin foams. This has allowed unprecedented
computations of expectation values [95] and surprising insights into the dynamics
of the refinement limit [115]. In what follows, we discuss effective spin foams and
their (perturbative) refinement limit.
Like all spin foam models, effective spin foams are path integrals over quantum
geometries, derived from loop quantum gravity, and associated to triangulations.
Such geometries can be labelled by the discrete eigenvalues for the areas in the
triangulation. One has furthermore so-called intertwiner labels encoding the quantum
shape of the tetrahedra [6]. In effective spin foams these are assumed to be integrated
Spin foams, Refinement limit and Renormalization 27
out for the bulk tetrahedra. This does reduce the number of degrees of freedom
considerably and provides one reason for the numerical efficiency of the models.
Spin foam construction is based on an extended configuration space, which is
shared by a topological field theory. The latter fact allows an exact quantization
of this extended configuration space [5]. To obtain gravity one has to implement
simplicity constraints, which reduce the extended configuration space to the one of
(length) metric degrees of freedom. Part of these simplicity constraints are, however,
second class [116, 5]. This prevents a sharp implementation of this part of the
constraints, which is therefore imposed only weakly, but as strongly as allowed by
the non-commutativity of the constraints. This non-commutativity is parametrized
by the Barbero-Immirzi parameter [117, 118], which acts therefore as anomaly
parameter, controlling fluctuations away from (length) metricity [119].
As mentioned above, in effective spin foams the bulk intertwiner degrees of
freedom are integrated out. This leaves us with the second class part of the constraints
in terms of the area variables only.15 The constraints can be localized to pairs of
neighbouring 4-simplices, and can thus be associated to the tetrahedra shared by
these pairs. For each pair they force the area variables associated to its 16 triangles
to arise from a consistent length assignment to its 14 edges. Weak implementation
of these constraints leads to Gaussian factors 𝐺𝜏, whose variances are determined
by the anomaly.
These Gaussian factors make up one part of the effective spin foam amplitudes.
The other part is given by the exponential16 of the Area Regge action 𝑆𝐴. In summary,
the effective spin foam amplitudes take the simple form
𝑍 =
∑︁
{𝑎}
𝜇(𝑎) 𝑒
𝚤𝑆𝐴 (𝑎) Ö
𝜏
𝐺𝜏 (𝑎) (20)
where 𝜇(𝑎) is a measure factor to be fixed, for example, by demanding discretization
invariance [32].
Similar to the construction of previous spin foam models from gauge theoretic
topological quantum field theories, effective spin foams can be motivated from higher
gauge theory, where the exponential of the Regge action appears directly (and not
only as semi-classical limit) as an amplitude of a related topological quantum field
theory [122, 123, 124]. Note that the EPRL/FK models [85, 125] can be cast into a
form similar to (20), that is as state-sums of products of oscillating vertex amplitudes
and products of terms enforcing gluing conditions between vertices [126].
The numerical accessibility of effective spin foams has been leveraged to elucidate
the so-called flatness problem [127, 128]. Their transparent form of the dynamics
has allowed a perturbative analysis of the refinement limit [115]. In the following,
we will shortly review these results.
15 That the constraints are second class follows also from the discreteness of the area spectra and
the polynomial nature of the constraints. In terms of the area eigenvalues, the constraints appear as
diophantine equations, which have too few solutions to allow for a semi-classical regime [94].
16 Other choices, like the cosine of the Regge action, which implements a summation over orientations of the 4-simplices, are also possible [120, 121]
28 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
8.1 Discrete gravity dynamics from semi-classical limit
The study of the semi-classical limit of spin foams [8, 10, 11, 129], i.e., of the
limit ℏ → 017, has revealed that configurations with non-vanishing curvature are
suppressed [128]. This suggested that spin foams might not lead to general relativity,
and became known as ‘flatness problem’ [127, 128, 130, 131, 132, 71].
Although the flatness problem has been first identified for EPRL/FK models, it
has been shown, that it is a generic18 feature for path integrals with weakly imposed
constraints [94, 95]. As the need for weakly imposed constraints follows from the
discreteness of the area spectra [94], one has to expect a version of the flatness
problem for all models with discrete (and approximately equidistant) area spectra.
But with the insight that the flatness problem results from an anomalous constraint
algebra, arises a resolution, namely that together with the ℏ → 0 limit, one also has
to take the anomaly parameter, thus the Barbero-Immirzi parameter, to be small
[133, 95]. Now, as the Barbero-Immirzi parameter does controls the spectral gap for
spatial areas [45, 134, 135], one would like to know, how small the Barbero-Immirzi
parameter has to be, in order to allow for a semi-classical regime with gravitational
equations of motion.
The computational advantages of effective spin foams allowed the first explicit
computation [95] of geometric expectation values for a triangulation, sufficiently
large to test the equations of motion. The results have shown that (effective) spin
foams do implement a discrete version of the Einstein equations. The range of
allowed parameters is larger than suggested by simple scaling arguments [133, 95],
and includes, even for large curvature of the classical solutions, Barbero-Immirzi
parameters as large as ∼ 0.1 − 0.2. This range includes values, which are suggested
by black hole state counting [136, 137, 138, 139].
This has resolved the flatness problem for small triangulations. One might however
ask, whether the flatness problem reappears for triangulations with many building
blocks. Considering larger and larger triangulations, we have more and more degrees
of freedom describing fluctuations away from length metric configurations. These
might turn out to dominate in the refinement limit.
8.2 The perturbative refinement limit of spin foams
Ignoring the measure term, we can extract from the effective spin foam amplitude
(20) an action
𝑆 = 𝑆𝐴(𝑎) − 𝚤
∑︁
𝜏
ln 𝐺𝜏 (𝑎) . (21)
17 For spin foams, this is the limit of large areas associated to the triangles in the triangulation.
18 A second more technical requirement is that the action is not stationary along the gradient of
the constraints. Thus, examples where second class constraints are used for gauge fixing constant
directions in the action avoid this problem.
Spin foams, Refinement limit and Renormalization 29
The works [140, 115] assume that one can apply the background field method to
effective spin foams, and therefore considers an expansion of the action (21) around
a flat solution. More precisely, one considers triangulations with the symmetries of
the hypercubical lattice, embedded into flat space. This embedding of a hypercubical
lattice comes with two parameters, namely the lattice constant (defined by the background lengths of the edges of the hypercubes), and the number 𝑁
4 of hypercubes in
the lattice. Choosing 𝑁 large, we can consider fluctuations with a large wavelength
as compared to the lattice constant. Truncating the action to quadratic order in the
fluctuations, we can apply a lattice Fourier transform, and fluctuations of different
wavelengths will not interact with each other.
In the refinement (or continuum) limit we consider the dynamics at wavelengths
much larger than the lattice constant. Here it is important to identify terms in the
action, which have a homogeneous scaling in the lattice constant. Such terms can be
identified after applying a variable transformation to a set of variables that describe
an area metric. An area metric [141] measures the areas of parallelograms in the
tangent space. It has 20 components as compared to the 10 components of the length
metric. One can however define a length metric from an area metric [142], and thus
split the area metric into length metric and non-length-metric degrees of freedom.
The action for the length metric degrees of freedom is of zeroth order in the lattice
constant and provides the dominant part in the continuum limit. This action agrees
with the linearized Einstein-Hilbert action. Integrating out the non-length-metric
degrees of freedom, one finds a subleading correction (at quadratic order in the
lattice constant) to the Einstein-Hilbert action [115]. This correction is given by the
square of the (linearized) Weyl curvature, and arises because of the extension of the
configuration space from length to area variables.
This behaviour is explained by the fact that the length metric degrees of freedom
are massless (the part of the action quadratic in these variables is also quadratic in
derivatives), whereas the non-length-metric degrees of freedom come with a mass,
determined by the lattice constant. Thus, these non-length-metric degrees of freedom
essentially localize onto regions with size of a few lattice constants. Surprisingly, the
dynamics of the Area Regge action itself provides such mass terms — one actually
does not need the constraint terms in (21). Adding these constraint terms, one does
affect the mass terms, but it does not change the structure of the results [140].
As the various spin foam models differ in the details of their constraint implementation, these results hint at a universality mechanism that arises in the continuum
limit. This is confirmed by an analysis that starts directly with the continuum field
theory, underlying spin foam construction, namely the Plebanski action [7]. The
weak implementation of the constraints can be modelled by a modified Plebanski
action [143, 144], where the constraints are replaced by mass terms. Using this approach one can model the extension of the length metric configuration space to an
area metric configuration space [142]. Integrating out the non-length-metric degrees
of freedom one finds again the Einstein-Hilbert action with a correction, given by
the square of the Weyl curvature [142].
To summarize, effective spin foams have in particular allowed to probe the aspects
of spin foam dynamics, which arise from the extension of the configuration space
30 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
of length (metric) variables. Applying a ‘naive’ semi-classical limit ℏ → 0, this
extension leads to the so-called flatness problem. This issue can be resolved by
recognizing that the Barbero-Immirzi parameter is an anomaly parameter and has
to be chosen to scale with ℏ for a proper semi-classical limit. Explicit computations
of expectation values in effective spin foams have identified semi-classical regimes
with a gravitational dynamics, allowing for finite small values of ℏ and the BarberoImmirzi parameter [95]. One can furthermore consider a perturbative continuum
limit [140, 115]. This reveals that all the non-length metric degrees are massive,
whereas the length metric degrees of freedom are massless. Thus, in the continuum
limit, the non-length-metric degrees of freedom are suppressed. This provides a
mechanism for resolving the flatness problem in the continuum limit, which works
for arbitrary values of the Barbero-Immirzi parameter.
The lattice techniques developed in [140, 115] may also allow to extract a renormalization flow for the perturbative effective action, along the lines of [25].
9 Concluding remarks
Gravitational spin foams are defined on triangulations, which act as regulator in their
path integral construction. This makes spin foams regulator (that is triangulation)
dependent. It furthermore breaks diffeomorphism symmetry and introduces many
unwanted ambiguities. We have argued that all these issues can be resolved, if one
constructs improved and perfect actions. Such actions lead however to non-local
couplings, which are difficult to handle in particular for the spin foam framework.
Non-local couplings are avoided in the consistent boundary formalism. It provides
a renormalization framework that serves to construct consistent (that is regulator
independent) amplitudes in background independent theories such as spin foams,
for spacetime regions with more and more complex boundary data. To implement
this in practice one has to choose truncations. Importantly the consistent boundary
framework allows to identify truncations that are adapted to the dynamics such that
they minimize the induced error for the evaluation of the partition function. Tensor
network coarse graining provides concrete algorithms that can be used to implement
the consistent boundary framework. Originally constructed for 2D systems, they
needed to be improved and modified to allow applications to higher dimensional
systems with gauge symmetries. In particular, decorated tensor networks have been
successfully applied to 3D non-Abelian lattice gauge systems, emulating spin foams.
Applying such coarse graining algorithms to the 4D gravitational spin foam
models remains an enormous computational challenge. This is in no small part due
to the complexity of the spin foam amplitudes. We presented two approaches that
lead to a simplification of the amplitudes (which can also be combined). Restricted
spin foams combine a symmetry reduction of degrees of freedom with semi-classical
approximations. This has allowed to derive a renormalization flow, which illustrated
the restoration of a partial set of diffeomorphism symmetries at the fixed point.
Effective spin foams are much more accessible to numerical computations than
Spin foams, Refinement limit and Renormalization 31
traditional models and offer a transparent encoding of the dynamics. These features
can be leveraged to show that the flatness problem, which seemed to endanger a
suitable semi-classical limit for spin foams, can be resolved both on the discrete
level and in the refinement limit.
In particular, effective spin foams allowed for a perturbative refinement limit. This
is described by the Einstein-Hilbert action and a Weyl squared curvature term. The
latter arises from a key feature of spin foams, namely the extension of the underlying
configuration space from length to area metrics. Although this extension is forced
from the discrete area spectra of loop quantum gravity, we should note that the found
action does not capture directly the effects resulting from these discrete spectra.
In closing, we remark that many questions about the non-perturbative refinement
limit remain open. Spin foams feature many degenerate configurations, e.g. socalled vector geometries [10, 11, 92, 93], that might turn out to dominate in the
limit. This holds even more so for Lorentzian signature models [145, 146, 147]. In
addition, Lorentzian models can also feature topology change, e.g. generation of
baby universes [114, 96]. Luckily, effective spin foams allow for an easier control of
such configurations.
Many non-perturbative (Euclidean) lattice approaches suffer from the conformal
factor problem [13]. This leads, in e.g. Regge calculus, to an abundance of spike
configurations [148], that is vertices, where all adjacent edges have (arbitrarily) large
lengths. A related problem for spin foams are bubble divergences [149, 150, 151,
152, 153]. To achieve a suitable non-perturbative refinement limit, it will be essential
to control such divergences. A first step would be to show that spike configurations
can be dealt with in Lorentzian quantum Regge calculus.
Acknowledgements BD and SSt appreciate deeply many discussions and collaborations with Benjamin Bahr on the topics discussed here. Research at Perimeter Institute is supported in part by the
Government of Canada through the Department of Innovation, Science and Economic Development
Canada and by the Province of Ontario through the Ministry of Colleges and Universities. SKA is
supported by the Alexander von Humboldt foundation. SSt gratefully acknowledges support by the
Deutsche Forschungsgemeinschaft (DFG, German Research Foundation) - Projektnummer/projectnumber 422809950.
References
1. T. Regge, “General relativity without coordinates,” Nuovo Cim. 19 (1961) 558–571.
2. J. W. Barrett, M. Rocek, and R. M. Williams, “A Note on area variables in Regge calculus,”
Class. Quant. Grav. 16 (1999) 1373–1376, arXiv:gr-qc/9710056.
3. B. Dittrich and S. Speziale, “Area-angle variables for general relativity,” New J. Phys. 10
(2008) 083006, arXiv:0802.0864 [gr-qc].
4. J. C. Baez, “An Introduction to spin foam models of quantum gravity and BF theory,” Lect.
Notes Phys. 543 (2000) 25–94, arXiv:gr-qc/9905087.
5. A. Perez, “The Spin Foam Approach to Quantum Gravity,” Living Rev. Rel. 16 (2013) 3,
arXiv:1205.2019 [gr-qc].
6. J. C. Baez and J. W. Barrett, “The Quantum tetrahedron in three-dimensions and
four-dimensions,” Adv. Theor. Math. Phys. 3 (1999) 815–850, arXiv:gr-qc/9903060.
32 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
7. J. F. Plebanski, “On the separation of Einsteinian substructures,” J. Math. Phys. 18 (1977)
2511–2520.
8. J. W. Barrett and R. M. Williams, “The Asymptotics of an amplitude for the four simplex,”
Adv. Theor. Math. Phys. 3 (1999) 209–215, arXiv:gr-qc/9809032.
9. J. C. Baez, J. D. Christensen, and G. Egan, “Asymptotics of 10j symbols,” Class. Quant.
Grav. 19 (2002) 6489, arXiv:gr-qc/0208010.
10. F. Conrady and L. Freidel, “On the semiclassical limit of 4d spin foam models,” Phys. Rev.
D 78 (2008) 104023, arXiv:0809.2280 [gr-qc].
11. J. W. Barrett, R. Dowdall, W. J. Fairbairn, H. Gomes, and F. Hellmann, “Asymptotic
analysis of the EPRL four-simplex amplitude,” J. Math. Phys. 50 (2009) 112504,
arXiv:0902.1170 [gr-qc].
12. M. Rocek and R. M. Williams, “Quantum Regge Calculus,” Phys. Lett. B 104 (1981) 31.
13. R. Loll, “Discrete approaches to quantum gravity in four-dimensions,” Living Rev. Rel. 1
(1998) 13, arXiv:gr-qc/9805049.
14. H. W. Hamber and R. M. Williams, “Gauge invariance in simplicial gravity,” Nucl. Phys. B
487 (1997) 345–408, arXiv:hep-th/9607153.
15. P. A. Morse, “Approximate diffeomorphism invariance in near flat simplicial geometries,”.
16. B. Dittrich, “Diffeomorphism symmetry in quantum gravity models,” Adv. Sci. Lett. 2 (10,
2008) 151, arXiv:0810.3594 [gr-qc].
17. B. Bahr and B. Dittrich, “(Broken) Gauge Symmetries and Constraints in Regge Calculus,”
Class. Quant. Grav. 26 (2009) 225011, arXiv:0905.1670 [gr-qc].
18. S. K. Asante, B. Dittrich, and H. M. Haggard, “The Degrees of Freedom of Area Regge
Calculus: Dynamics, Non-metricity, and Broken Diffeomorphisms,” Class. Quant. Grav. 35
no. 13, (2018) 135009, arXiv:1802.09551 [gr-qc].
19. B. Bahr and B. Dittrich, “Breaking and restoring of diffeomorphism symmetry in discrete
gravity,” AIP Conf. Proc. 1196 no. 1, (2009) 10, arXiv:0909.5688 [gr-qc].
20. B. Bahr, B. Dittrich, and S. Steinhaus, “Perfect discretization of reparametrization invariant
path integrals,” Phys. Rev. D 83 (2011) 105026, arXiv:1101.4775 [gr-qc].
21. J. E. Marsden and M. West, “Discrete mechanics and variational integrators,” Acta
Numerica 10 (2001) 357–514.
22. P. Hasenfratz and F. Niedermayer, “Perfect lattice action for asymptotically free theories,”
Nucl. Phys. B 414 (1994) 785–814, arXiv:hep-lat/9308004.
23. B. Bahr and B. Dittrich, “Improved and Perfect Actions in Discrete Gravity,” Phys. Rev. D
80 (2009) 124030, arXiv:0907.4323 [gr-qc].
24. W. Bietenholz and U. J. Wiese, “Perfect lattice actions for quarks and gluons,” Nucl. Phys. B
464 (1996) 319–352, arXiv:hep-lat/9510026.
25. B. Bahr, B. Dittrich, and S. He, “Coarse graining free theories with gauge symmetries: the
linearized case,” New J. Phys. 13 (2011) 045009, arXiv:1011.3667 [gr-qc].
26. S. K. Asante and B. Dittrich, “Perfect discretizations as a gateway to one-loop partition
functions for 4D gravity,” JHEP 05 (2022) 172, arXiv:2112.03307 [gr-qc].
27. W. Bietenholz, “Perfect actions for scalar theories,” Nucl. Phys. B Proc. Suppl. 63 (1998)
901–903, arXiv:hep-lat/9709117.
28. T. Lang, K. Liegener, and T. Thiemann, “Hamiltonian renormalisation I: derivation from
Osterwalder–Schrader reconstruction,” Class. Quant. Grav. 35 no. 24, (2018) 245011,
arXiv:1711.05685 [gr-qc].
29. T. Lang, K. Liegener, and T. Thiemann, “Hamiltonian Renormalisation II. Renormalisation
Flow of 1+1 dimensional free scalar fields: Derivation,” Class. Quant. Grav. 35 no. 24,
(2018) 245012, arXiv:1711.06727 [gr-qc].
30. T. Lang, K. Liegener, and T. Thiemann, “Hamiltonian renormalization III. Renormalisation
flow of 1 + 1 dimensional free scalar fields: properties,” Class. Quant. Grav. 35 no. 24,
(2018) 245013, arXiv:1711.05688 [gr-qc].
31. T. Lang, K. Liegener, and T. Thiemann, “Hamiltonian renormalisation IV. Renormalisation
flow of D + 1 dimensional free scalar fields and rotation invariance,” Class. Quant. Grav. 35
no. 24, (2018) 245014, arXiv:1711.05695 [gr-qc].
Spin foams, Refinement limit and Renormalization 33
32. B. Dittrich and S. Steinhaus, “Path integral measure and triangulation independence in
discrete gravity,” Phys. Rev. D 85 (2012) 044032, arXiv:1110.6866 [gr-qc].
33. B. Dittrich, W. Kamiński, and S. Steinhaus, “Discretization independence implies
non-locality in 4D discrete quantum gravity,” Class. Quant. Grav. 31 no. 24, (2014) 245009,
arXiv:1404.5288 [gr-qc].
34. B. Dittrich, “How to construct diffeomorphism symmetry on the lattice,” PoS QGQGS2011
(2011) 012, arXiv:1201.3840 [gr-qc].
35. C. Di Bartolo, R. Gambini, and J. Pullin, “Canonical quantization of constrained theories on
discrete space-time lattices,” Class. Quant. Grav. 19 (2002) 5275–5296,
arXiv:gr-qc/0205123.
36. R. Gambini and J. Pullin, “Canonical quantization of general relativity in discrete
space-times,” Phys. Rev. Lett. 90 (2003) 021301, arXiv:gr-qc/0206055.
37. C. Di Bartolo, R. Gambini, R. Porto, and J. Pullin, “Dirac-like approach for consistent
discretizations of classical constrained theories,” J. Math. Phys. 46 (2005) 012901,
arXiv:gr-qc/0405131.
38. B. Dittrich and P. A. Hohn, “Canonical simplicial gravity,” Class. Quant. Grav. 29 (2012)
115009, arXiv:1108.1974 [gr-qc].
39. B. Dittrich and P. A. Hoehn, “Constraint analysis for variational discrete systems,” J. Math.
Phys. 54 (2013) 093505, arXiv:1303.4294 [math-ph].
40. B. Dittrich and P. A. Hohn, “From covariant to canonical formulations of discrete gravity,”
Class. Quant. Grav. 27 (2010) 155001, arXiv:0912.1817 [gr-qc].
41. V. Bonzom and B. Dittrich, “Dirac’s discrete hypersurface deformation algebras,” Class.
Quant. Grav. 30 (2013) 205013, arXiv:1304.5983 [gr-qc].
42. P. A. Höhn, “Quantization of systems with temporally varying discretization I: Evolving
Hilbert spaces,” J. Math. Phys. 55 (2014) 083508, arXiv:1401.6062 [gr-qc].
43. M. Reuter and F. Saueressig, Quantum Gravity and the Functional Renormalization Group:
The Road towards Asymptotic Safety. Cambridge University Press, 1, 2019.
44. B. Bahr and S. Steinhaus, “Numerical evidence for a phase transition in 4d spin foam
quantum gravity,” Phys. Rev. Lett. 117 no. 14, (2016) 141302, arXiv:1605.07649
[gr-qc].
45. C. Rovelli and L. Smolin, “Discreteness of area and volume in quantum gravity,” Nucl.
Phys. B 442 (1995) 593–622, arXiv:gr-qc/9411005. [Erratum: Nucl.Phys.B 456,
753–754 (1995)].
46. C. Rovelli, “Discretizing parametrized systems: The Magic of Ditt-invariance,”
arXiv:1107.2310 [hep-lat].
47. R. Oeckl, “A ’General boundary’ formulation for quantum mechanics and quantum gravity,”
Phys. Lett. B 575 (2003) 318–324, arXiv:hep-th/0306025.
48. R. Oeckl, “General boundary quantum field theory: Foundations and probability
interpretation,” Adv. Theor. Math. Phys. 12 no. 2, (2008) 319–352,
arXiv:hep-th/0509122.
49. B. Dittrich, “From the discrete to the continuous: Towards a cylindrically consistent
dynamics,” New J. Phys. 14 (2012) 123004, arXiv:1205.6127 [gr-qc].
50. B. Dittrich, The continuum limit of loop quantum gravity - a framework for solving the
theory, pp. 153–179. 2017. arXiv:1409.1450 [gr-qc].
51. A. Ashtekar and C. Isham, “Representations of the holonomy algebras of gravity and
nonAbelian gauge theories,” Class.Quant.Grav. 9 (1992) 1433–1468,
arXiv:hep-th/9202053 [hep-th].
52. A. Ashtekar and J. Lewandowski, “Projective techniques and functional integration for
gauge theories,” J.Math.Phys. 36 (1995) 2170–2191, arXiv:gr-qc/9411046 [gr-qc].
53. T. Thiemann, Modern Canonical Quantum General Relativity. Cambridge University Press,
Cambridge, 2008.
54. B. Dittrich and M. Geiller, “A new vacuum for Loop Quantum Gravity,” Class. Quant.
Grav. 32 no. 11, (2015) 112001, arXiv:1401.6441 [gr-qc].
55. B. Bahr, B. Dittrich, and M. Geiller, “A new realization of quantum geometry,”
arXiv:1506.08571 [gr-qc].
34 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
56. B. Dittrich and M. Geiller, “Quantum gravity kinematics from extended TQFTs,” New J.
Phys. 19 no. 1, (2017) 013003, arXiv:1604.05195 [hep-th].
57. T. Thiemann, “Quantum spin dynamics (QSD): 7. Symplectic structures and continuum
lattice formulations of gauge field theories,” Class. Quant. Grav. 18 (2001) 3293–3338,
arXiv:hep-th/0005232.
58. B. Dittrich and M. Geiller, “Flux formulation of loop quantum gravity: Classical
framework,” Class. Quant. Grav. 32 no. 13, (2015) 135016, arXiv:1412.3752 [gr-qc].
59. B. Dittrich and S. Steinhaus, “Time evolution as refining, coarse graining and entangling,”
New J. Phys. 16 (2014) 123041, arXiv:1311.7565 [gr-qc].
60. M. Levin and C. P. Nave, “Tensor renormalization group approach to 2d classical lattice
models,” Phys. Rev. Lett. 99 (2007) 120601, arXiv:cond-mat/0611687 [cond-mat].
61. S. R. White, “Density matrix formulation for quantum renormalization groups,” Phys. Rev.
Lett. 69 (1992) 2863–2866.
62. R. Orus, “Exploring corner transfer matrices and corner tensors for the classical simulation
of quantum lattice systems,” Phys. Rev. B 85 (2012) 205117, arXiv:1112.4101
[cond-mat.str-el].
63. G. Vidal, “Entanglement Renormalization,” Phys.Rev.Lett. 99 no. 22, (2007) 220405,
arXiv:cond-mat/0512165 [cond-mat].
64. G. Vidal, “Class of Quantum Many-Body States That Can Be Efficiently Simulated,”
Phys.Rev.Lett. 101 (2008) 110501.
65. Z.-C. Gu and X.-G. Wen, “Tensor-Entanglement-Filtering Renormalization Approach and
Symmetry Protected Topological Order,” Phys. Rev. B 80 (2009) 155131,
arXiv:0903.1069 [cond-mat.str-el].
66. G. Evenbly and G. Vidal, “Tensor network renormalization,” Phys. Rev. Lett. 115 (Oct,
2015) 180405. https://link.aps.org/doi/10.1103/PhysRevLett.115.180405.
67. M. Hauru, C. Delcamp, and S. Mizera, “Renormalization of tensor networks using graph
independent local truncations,” Phys. Rev. B 97 no. 4, (2018) 045111, arXiv:1709.07460
[cond-mat.str-el].
68. B. Dittrich, F. C. Eckert, and M. Martin-Benito, “Coarse graining methods for spin net and
spin foam models,” New J. Phys. 14 (2012) 035008, arXiv:1109.4927 [gr-qc].
69. B. Dittrich, S. Mizera, and S. Steinhaus, “Decorated tensor network renormalization for
lattice gauge theories and spin foam models,” New J. Phys. 18 no. 5, (2016) 053009,
arXiv:1409.2407 [gr-qc].
70. E. Efrati, Z. Wang, A. Kolan, and L. P. Kadanoff, “Real-space renormalization in statistical
mechanics,” Rev. Mod. Phys. 86 (May, 2014) 647–667, arXiv:1301.6323
[cond-mat.stat-mech].
https://link.aps.org/doi/10.1103/RevModPhys.86.647.
71. F. Gozzini, “A high-performance code for EPRL spin foam amplitudes,” Class. Quant.
Grav. 38 no. 22, (2021) 225010, arXiv:2107.13952 [gr-qc].
72. M. Han, “4-dimensional Spin-foam Model with Quantum Lorentz Group,” J. Math. Phys.
52 (2011) 072501, arXiv:1012.4216 [gr-qc].
73. W. J. Fairbairn and C. Meusburger, “Quantum deformation of two four-dimensional spin
foam models,” J. Math. Phys. 53 (2012) 022501, arXiv:1012.4784 [gr-qc].
74. H. M. Haggard, M. Han, and A. Riello, “Encoding Curved Tetrahedra in Face Holonomies:
Phase Space of Shapes from Group-Valued Moment Maps,” Annales Henri Poincare 17
no. 8, (2016) 2001–2048, arXiv:1506.03053 [math-ph].
75. H. M. Haggard, M. Han, W. Kamiński, and A. Riello, “Four-dimensional Quantum Gravity
with a Cosmological Constant from Three-dimensional Holomorphic Blocks,” Phys. Lett. B
752 (2016) 258–262, arXiv:1509.00458 [hep-th].
76. M. Han, “Four-dimensional spinfoam quantum gravity with a cosmological constant:
Finiteness and semiclassical limit,” Phys. Rev. D 104 no. 10, (2021) 104035,
arXiv:2109.00034 [gr-qc].
77. V. Turaev and O. Viro, “State sum invariants of 3 manifolds and quantum 6j symbols,”
Topology 31 (1992) 865–902.
Spin foams, Refinement limit and Renormalization 35
78. L. C. Biedenharn and M. A. Lohe, Quantum Group Symmetries and q-Tensor Algebras.
World Scientific, Singapore, 1995.
79. B. Dittrich, M. Martin-Benito, and S. Steinhaus, “Quantum group spin nets: refinement limit
and relation to spin foams,” Phys. Rev. D 90 (2014) 024058, arXiv:1312.0905 [gr-qc].
80. B. Dittrich and W. Kaminski, “Topological lattice field theories from intertwiner dynamics,”
arXiv:1311.1798 [gr-qc].
81. B. Dittrich, E. Schnetter, C. J. Seth, and S. Steinhaus, “Coarse graining flow of spin foam
intertwiners,” Phys. Rev. D 94 no. 12, (2016) 124050, arXiv:1609.02429 [gr-qc].
82. B. Bahr, B. Dittrich, and J. P. Ryan, “Spin foam models with finite groups,” J. Grav. 2013
(2013) 549824, arXiv:1103.6264 [gr-qc].
83. B. Dittrich, M. Martín-Benito, and E. Schnetter, “Coarse graining of spin net models:
dynamics of intertwiners,” New J. Phys. 15 (2013) 103004, arXiv:1306.2987 [gr-qc].
84. J. W. Barrett and L. Crane, “Relativistic spin networks and quantum gravity,” J. Math. Phys.
39 (1998) 3296–3302, arXiv:gr-qc/9709028.
85. J. Engle, E. Livine, R. Pereira, and C. Rovelli, “LQG vertex with finite Immirzi parameter,”
Nucl. Phys. B 799 (2008) 136–149, arXiv:0711.0146 [gr-qc].
86. S. Steinhaus, “Coarse Graining Spin Foam Quantum Gravity—A Review,” Front. in Phys. 8
(2020) 295, arXiv:2007.01315 [gr-qc].
87. C. Delcamp and B. Dittrich, “Towards a phase diagram for spin foams,” Class. Quant. Grav.
34 no. 22, (2017) 225006, arXiv:1612.04506 [gr-qc].
88. E. R. Livine, “Deformation Operators of Spin Networks and Coarse-Graining,” Class.
Quant. Grav. 31 (2014) 075004, arXiv:1310.3362 [gr-qc].
89. E. R. Livine, “From Coarse-Graining to Holography in Loop Quantum Gravity,” EPL 123
no. 1, (2018) 10001, arXiv:1704.04067 [gr-qc].
90. C. Delcamp, B. Dittrich, and A. Riello, “Fusion basis for lattice gauge theory and loop
quantum gravity,” JHEP 02 (2017) 061, arXiv:1607.08881 [hep-th].
91. W. J. Cunningham, B. Dittrich, and S. Steinhaus, “Tensor Network Renormalization with
Fusion Charges—Applications to 3D Lattice Gauge Theory,” Universe 6 no. 7, (2020) 97,
arXiv:2002.10472 [hep-th].
92. P. Donà, M. Fanizza, G. Sarno, and S. Speziale, “SU(2) graph invariants, Regge actions and
polytopes,” Class. Quant. Grav. 35 no. 4, (2018) 045011, arXiv:1708.01727 [gr-qc].
93. P. Donà, M. Fanizza, G. Sarno, and S. Speziale, “Numerical study of the Lorentzian
Engle-Pereira-Rovelli-Livine spin foam amplitude,” Phys. Rev. D 100 no. 10, (2019)
106003, arXiv:1903.12624 [gr-qc].
94. S. K. Asante, B. Dittrich, and H. M. Haggard, “Effective Spin Foam Models for
Four-Dimensional Quantum Gravity,” Phys. Rev. Lett. 125 no. 23, (2020) 231301,
arXiv:2004.07013 [gr-qc].
95. S. K. Asante, B. Dittrich, and H. M. Haggard, “Discrete gravity dynamics from effective
spin foams,” Class. Quant. Grav. 38 no. 14, (2021) 145023, arXiv:2011.14468 [gr-qc].
96. S. K. Asante, B. Dittrich, and J. Padua-Argüelles, “Complex actions and causality violations:
Applications to Lorentzian quantum cosmology,” arXiv:2112.15387 [gr-qc].
97. M. Han, Z. Huang, H. Liu, D. Qu, and Y. Wan, “Spinfoam on a Lefschetz thimble: Markov
chain Monte Carlo computation of a Lorentzian spinfoam propagator,” Phys. Rev. D 103
no. 8, (2021) 084026, arXiv:2012.11515 [gr-qc].
98. M. Han, Z. Huang, H. Liu, and D. Qu, “Complex critical points and curved geometries in
four-dimensional Lorentzian spinfoam quantum gravity,” Phys. Rev. D 106 no. 4, (2022)
044005, arXiv:2110.10670 [gr-qc].
99. W. Kaminski, M. Kisielowski, and J. Lewandowski, “Spin-Foams for All Loop Quantum
Gravity,” Class. Quant. Grav. 27 (2010) 095006, arXiv:0909.0939 [gr-qc]. [Erratum:
Class.Quant.Grav. 29, 049502 (2012)].
100. E. R. Livine and S. Speziale, “A New spinfoam vertex for quantum gravity,” Phys. Rev. D 76
(2007) 084028, arXiv:0705.0674 [gr-qc].
101. B. Bahr and S. Steinhaus, “Investigation of the Spinfoam Path integral with Quantum Cuboid
Intertwiners,” Phys. Rev. D 93 no. 10, (2016) 104029, arXiv:1508.07961 [gr-qc].
36 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
102. B. Bahr, S. Klöser, and G. Rabuffo, “Towards a Cosmological subsector of Spin Foam
Quantum Gravity,” Phys. Rev. D 96 no. 8, (2017) 086009, arXiv:1704.03691 [gr-qc].
103. B. Bahr and G. Rabuffo, “Deformation of the Engle-Livine-Pereira-Rovelli spin foam model
by a cosmological constant,” Phys. Rev. D 97 no. 8, (2018) 086010, arXiv:1803.01838
[gr-qc].
104. M. Assanioussi and B. Bahr, “Hopf link volume simplicity constraints in spin foam models,”
Class. Quant. Grav. 37 no. 20, (2020) 205003, arXiv:2005.12004 [gr-qc].
105. C. Allen, F. Girelli, and S. Steinhaus, “Numerical evaluation of spin foam amplitudes
beyond simplices,” Phys. Rev. D 105 no. 6, (2022) 066003, arXiv:2201.09902 [gr-qc].
106. T. Hahn, “CUBA: A Library for multidimensional numerical integration,” Comput. Phys.
Commun. 168 (2005) 78–95, arXiv:hep-ph/0404043.
107. B. Bahr and S. Steinhaus, “Hypercuboidal renormalization in spin foam quantum gravity,”
Phys. Rev. D 95 no. 12, (2017) 126006, arXiv:1701.02311 [gr-qc].
108. B. Bahr, G. Rabuffo, and S. Steinhaus, “Renormalization of symmetry restricted spin foam
models with curvature in the asymptotic regime,” Phys. Rev. D 98 no. 10, (2018) 106026,
arXiv:1804.00023 [gr-qc].
109. E. Bianchi, D. Regoli, and C. Rovelli, “Face amplitude of spinfoam quantum gravity,” Class.
Quant. Grav. 27 (2010) 185009, arXiv:1005.0764 [gr-qc].
110. H. W. Hamber and R. M. Williams, “On the measure in simplicial gravity,” Phys. Rev. D 59
(1999) 064014, arXiv:hep-th/9708019.
111. S. Steinhaus and J. Thürigen, “Emergence of Spacetime in a restricted Spin-foam model,”
Phys. Rev. D 98 no. 2, (2018) 026013, arXiv:1803.10289 [gr-qc].
112. M. Ali and S. Steinhaus, “Towards ”matter matters” in spin foam quantum gravity,”
arXiv:2206.04076 [gr-qc].
113. P. Dona and G. Sarno, “Numerical methods for EPRL spin foam transition amplitudes and
Lorentzian recoupling theory,” Gen. Rel. Grav. 50 (2018) 127, arXiv:1807.03066
[gr-qc].
114. S. K. Asante, B. Dittrich, and J. Padua-Arguelles, “Effective spin foam models for
Lorentzian quantum gravity,” Class. Quant. Grav. 38 no. 19, (2021) 195002,
arXiv:2104.00485 [gr-qc].
115. B. Dittrich and A. Kogios, “From spin foams to area metric dynamics to gravitons,”
arXiv:2203.02409 [gr-qc].
116. B. Dittrich and J. P. Ryan, “Phase space descriptions for simplicial 4d geometries,” Class.
Quant. Grav. 28 (2011) 065006, arXiv:0807.2806 [gr-qc].
117. J. F. Barbero G., “A Real polynomial formulation of general relativity in terms of
connections,” Phys. Rev. D 49 (1994) 6935–6938, arXiv:gr-qc/9311019.
118. G. Immirzi, “The Reality conditions for the new canonical variables of general relativity,”
Class. Quant. Grav. 10 (1993) 2347–2352, arXiv:hep-th/9202071.
119. B. Dittrich and J. P. Ryan, “On the role of the Barbero-Immirzi parameter in discrete
quantum gravity,” Class. Quant. Grav. 30 (2013) 095015, arXiv:1209.4892 [gr-qc].
120. M. Christodoulou, M. Langvik, A. Riello, C. Roken, and C. Rovelli, “Divergences and
Orientation in Spinfoams,” Class. Quant. Grav. 30 (2013) 055009, arXiv:1207.5156
[gr-qc].
121. J. Engle, “Proposed proper Engle-Pereira-Rovelli-Livine vertex amplitude,” Phys. Rev. D 87
no. 8, (2013) 084048, arXiv:1111.2865 [gr-qc].
122. A. Baratin and L. Freidel, “A 2-categorical state sum model,” J. Math. Phys. 56 no. 1,
(2015) 011705, arXiv:1409.3526 [math.QA].
123. A. Mikovic and M. Vojinovic, “Poincare 2-group and quantum gravity,” Class. Quant. Grav.
29 (2012) 165003, arXiv:1110.4694 [gr-qc].
124. S. K. Asante, B. Dittrich, F. Girelli, A. Riello, and P. Tsimiklis, “Quantum geometry from
higher gauge theory,” Class. Quant. Grav. 37 no. 20, (2020) 205001, arXiv:1908.05970
[gr-qc].
125. L. Freidel and K. Krasnov, “A New Spin Foam Model for 4d Gravity,” Class. Quant. Grav.
25 (2008) 125018, arXiv:0708.1595 [gr-qc].
Spin foams, Refinement limit and Renormalization 37
126. S. K. Asante, J. D. Simão, and S. Steinhaus, “Spin-foams as semi-classical vertices: gluing
constraints and a hybrid algorithm,” arXiv:2206.13540 [gr-qc].
127. V. Bonzom, “Spin foam models for quantum gravity from lattice path integrals,” Phys. Rev.
D 80 (2009) 064028, arXiv:0905.1501 [gr-qc].
128. F. Hellmann and W. Kaminski, “Holonomy spin foam models: Asymptotic geometry of the
partition function,” JHEP 10 (2013) 165, arXiv:1307.1679 [gr-qc].
129. M. Han and M. Zhang, “Asymptotics of Spinfoam Amplitude on Simplicial Manifold:
Lorentzian Theory,” Class. Quant. Grav. 30 (2013) 165012, arXiv:1109.0499 [gr-qc].
130. J. S. Engle, W. Kaminski, and J. R. Oliveira, “Addendum to ‘EPRL/FK asymptotics and the
flatness problem’,” arXiv:2012.14822 [gr-qc]. [Addendum: Class.Quant.Grav. 38,
119401 (2021)].
131. J. R. Oliveira, “EPRL/FK Asymptotics and the Flatness Problem,” Class. Quant. Grav. 35
no. 9, (2018) 095003, arXiv:1704.04817 [gr-qc].
132. P. Donà, F. Gozzini, and G. Sarno, “Numerical analysis of spin foam dynamics and the
flatness problem,” Phys. Rev. D 102 no. 10, (2020) 106003, arXiv:2004.12911 [gr-qc].
133. M. Han, “Semiclassical Analysis of Spinfoam Model with a Small Barbero-Immirzi
Parameter,” Phys. Rev. D 88 (2013) 044051, arXiv:1304.5628 [gr-qc].
134. A. Ashtekar and J. Lewandowski, “Quantum theory of geometry. 1: Area operators,” Class.
Quant. Grav. 14 (1997) A55–A82, arXiv:gr-qc/9602046.
135. W. Wieland, “Fock representation of gravitational boundary modes and the discreteness of
the area spectrum,” Annales Henri Poincare 18 no. 11, (2017) 3695–3717,
arXiv:1706.00479 [gr-qc].
136. A. Ashtekar, J. Baez, A. Corichi, and K. Krasnov, “Quantum geometry and black hole
entropy,” Phys. Rev. Lett. 80 (1998) 904–907, arXiv:gr-qc/9710007.
137. I. Agullo, J. F. Barbero G., J. Diaz-Polo, E. Fernandez-Borja, and E. J. S. Villasenor, “Black
hole state counting in LQG: A Number theoretical approach,” Phys. Rev. Lett. 100 (2008)
211301, arXiv:0802.4077 [gr-qc].
138. J. Engle, K. Noui, A. Perez, and D. Pranzetti, “The SU(2) Black Hole entropy revisited,”
JHEP 05 (2011) 016, arXiv:1103.2723 [gr-qc].
139. J. F. Barbero G. and A. Perez, Quantum Geometry and Black Holes, pp. 241–279. WSP,
2017. arXiv:1501.02963 [gr-qc].
140. B. Dittrich, “Modified Graviton Dynamics From Spin Foams: The Area Regge Action,”
arXiv:2105.10808 [gr-qc].
141. F. P. Schuller and M. N. R. Wohlfarth, “Geometry of manifolds with area metric:
multi-metric backgrounds,” Nucl. Phys. B 747 (2006) 398–422, arXiv:hep-th/0508170.
142. J. N. Borissova and B. Dittrich, “Towards effective actions for the continuum limit of spin
foams,” arXiv:2207.03307 [gr-qc].
143. K. Krasnov, “Plebanski gravity without the simplicity constraints,” Class. Quant. Grav. 26
(2009) 055002, arXiv:0811.3147 [gr-qc].
144. K. Krasnov, “Gravity as BF theory plus potential,” Int. J. Mod. Phys. A 24 (2009)
2776–2782, arXiv:0907.4064 [gr-qc].
145. W. Kaminski, M. Kisielowski, and H. Sahlmann, “Asymptotic analysis of the EPRL model
with timelike tetrahedra,” Class. Quant. Grav. 35 no. 13, (2018) 135012,
arXiv:1705.02862 [gr-qc].
146. H. Liu and M. Han, “Asymptotic analysis of spin foam amplitude with timelike triangles,”
Phys. Rev. D 99 no. 8, (2019) 084040, arXiv:1810.09042 [gr-qc].
147. J. D. Simão and S. Steinhaus, “Asymptotic analysis of spin-foams with timelike faces in a
new parametrization,” Phys. Rev. D 104 no. 12, (2021) 126001, arXiv:2106.15635
[gr-qc].
148. J. Ambjorn, J. L. Nielsen, J. Rolf, and G. K. Savvidy, “Spikes in quantum Regge calculus,”
Class. Quant. Grav. 14 (1997) 3225–3241, arXiv:gr-qc/9704079.
149. C. Perini, C. Rovelli, and S. Speziale, “Self-energy and vertex radiative corrections in
LQG,” Phys. Lett. B 682 (2009) 78–84, arXiv:0810.1714 [gr-qc].
38 Seth K. Asante, Bianca Dittrich and Sebastian Steinhaus
150. A. Riello, “Self-energy of the Lorentzian Engle-Pereira-Rovelli-Livine and Freidel-Krasnov
model of quantum gravity,” Phys. Rev. D 88 no. 2, (2013) 024011, arXiv:1302.1781
[gr-qc].
151. V. Bonzom and B. Dittrich, “Bubble divergences and gauge symmetries in spin foams,”
Phys. Rev. D 88 (2013) 124021, arXiv:1304.6632 [gr-qc].
152. L.-Q. Chen, “Bulk amplitude and degree of divergence in 4d spin foams,” Phys. Rev. D 94
no. 10, (2016) 104025, arXiv:1602.01825 [gr-qc].
153. P. Donà, “Infrared divergences in the EPRL-FK Spin Foam model,” Class. Quant. Grav. 35
no. 17, (2018) 175019, arXiv:1803.00835 [gr-qc].