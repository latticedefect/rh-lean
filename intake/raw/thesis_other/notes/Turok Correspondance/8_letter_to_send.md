# A finite model alongside the CPT-symmetric program

## A note to Neil, Latham, Franz, Sam and Maegan

Neil, thank you for encouraging me to send the work, including its more speculative parts. As promised, I spent the long weekend reviewing my thesis and assembling this account around your group's research, with supporting calculations in the accompanying notebooks. The aim is to present the relevant results in the context of the questions you are pursuing, rather than send the thesis in full. Several connections also involve Sean Hartnoll's work and, more narrowly, Nima Arkani-Hamed's.

Latham, I included you because I drew on and cited your quasicrystal work early in the thesis, well before this recent reading of Neil's papers. Your joint work with Neil connects that earlier influence to the questions discussed here.

This is a working account, not a finished paper, and I have continued checking and extending it since the initial review. Running my business limits the time available, so some outstanding checks reflect time constraints rather than unfamiliarity with the methods involved. The chemical-potential material is recent: I had set that line of work aside and returned to it while drafting this note.

I use AI to assist with calculations and exposition, and you will probably notice its influence on the writing. I have a mixed relationship with it: it can be remarkably useful, but I have also had to correct elementary errors, variables and assumptions introduced without justification, and summaries that lose the substance of an argument. Its assistance is not a substitute for checking the work.

My background is in chemistry rather than formal training in physics. I recognize some of the conventions and best practices I depart from, though there are likely others I have missed. Throughout, I have tried to make the assumptions explicit and work back to the underlying principles.

The central hypothesis has changed relatively little. Initially, I imagined Kerr–Newman black holes self-assembling into a quasicrystalline structure from which spacetime emerged. That picture proved difficult to establish, and I moved toward higher-dimensional rotating black holes because their geometry offered a more tractable mathematical basis. I still keep the original possibility in mind.

I would value a frank assessment of whether any of these connections are interesting beyond coincidence, where the argument breaks, and whether further work is worthwhile. I would be equally interested if a particular result suggests something useful for your research, independently of the wider construction. I am still putting the pieces together.

The gravity and sheet constructions are very fresh: much of this material took shape while I was drafting and revising the note, and it has had less time for scrutiny than the older thesis material. Appendix B records the supporting calculations, reruns and their separate check counts. Reproducing those results under the stated assumptions is not an independent review of every derivation. The effective phase free energy is explicit; its microscopic couplings, the spacetime boundary action and the lift to charge conjugation and time reversal (CT) remain work in progress.

## The route through the note

For a focused first reading, §§1–2 introduce the finite model, §3 gives the interacting-square candidate, and §§5–6 develop the boundary, floor and sheet comparisons. Section 11 collects the main questions. The remaining sections supply the geometric and arithmetic background and the numerical tests; they can be read according to which connection interests you.

The note begins with your scalar-field question. Section 1 introduces the proposed rotating substrate and its finite operator; §§2–3 develop the state space, ghost-parity comparison, explicit auxiliary-square interaction, and the separate two-cell chain from the Brandt golden sector through the Born and Ward squares to prism-cell colour transport. Section 4 asks how the field counts and finite boundary covariance might connect to your cosmology.

Sections 5–6 take that boundary question further: first through the elliptic scale factor and Hartnoll's singularity constructions, then through the finite-floor model and the proposed energy-to-compression mechanism. Section 6 follows the sourced-flow tests and the distinction between light trapping and lattice failure into the tetrahedral sheet, its phase free energy and candidate field equations. Their interpretation as spacetime dynamics remains open.

Sections 7–8 return to the geometric and arithmetic choices behind the model: Latham's quasicrystals and triality, the rotating-cell connection to spinning amplitudes, and the selection of level 167 and the proposed particle levels. Section 9 connects Heegner heights and chemical potentials to the mass equation. Section 10 brings these ingredients into the coupling, digit-selection, mass and magnetic-moment calculations, distinguishing their inputs from their results and setting out the cosmological comparisons.

Section 11 draws together the questions I would most value your help with, especially the interacting square and the boundary-and-floor construction. The appendices retain the full question list, calculation guide and references.

The accompanying [thesis-relation report](../../OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md) has its own numbering: its §§12–15 contain the gravity-channel and projection tests, golden-depth scaling, and tetrahedral compression and sheet construction. Those later developments are integrated into §6 here; the letter itself has eleven numbered sections.

The distinction throughout is between **[T]** a theorem or algebraic identity, **[C]** a computation, **[I]** a physical interpretation, and **[open]** an unfinished step. A theorem about the finite object does not by itself establish its physical interpretation. The notebook references identify the calculations behind each section.

## 1. The scalar-field theory as a point of contact

Your recent paper, *[On divergences in a four-derivative scalar field theory](#ref-anderson2026)*, provides a natural starting point for this account. In §5, you explain the preservation of the perfect-square Lagrangian under renormalisation through the diffeomorphism Ward identity of conformally flat quadratic gravity. You then ask whether a gravitational symmetry can protect a structural property of other theories formulated in flat spacetime.

The connection I want to explore is broader than the square alone. Your work brings the continuation through the bang, matter content and quantisation into a common cosmological picture. The CPT continuation constrains boundary data, while the dimension-zero fields address anomaly cancellation and the interacting four-derivative theory raises the question of what protects its structure. My thesis approaches these questions from a proposed microscopic substrate. I will first introduce the rotating cell and the geometric and arithmetic choices that lead to its candidate finite state space. That makes it possible to distinguish what the finite model supplies from what a field theory would still require.

### Why start with rotating cells?

Chapter 4 begins with the physical object, not the matrix: an extremal, equal-spin Myers–Perry black hole in eight spacetime dimensions, used as the rotating geometry of the proposed substrate. Myers–Perry is the higher-dimensional generalisation of Kerr. In eight dimensions the spatial rotation group is $SO(7)$, whose rank is three, so the solution has three independent rotation planes. Setting their rotation parameters equal enhances the rotational symmetry to $U(3)$, with non-abelian part $SU(3)$. This is the geometric motivation for the thesis's colour interpretation; identifying that isometry with a dynamical QCD gauge symmetry is a further step. **[T for the geometry; I for colour]**

The extremality condition supplies the first selection test. In the chapter's convention the eight-dimensional equal-spin horizon polynomial is

$$
X(r)=(r^2+a^2)^3-2Mr.
$$

A double root at $r_0$ requires $X(r_0)=X'(r_0)=0$. Eliminating the mass parameter gives $a^2=5r_0^2$, hence

$$
\frac{r_0}{a}=\frac1{\sqrt5}
=\frac1{\varphi+\varphi^{-1}},
\qquad \varphi=\frac{1+\sqrt5}{2}.
$$

For the even-dimensional equal-spin family this ratio is $1/\sqrt{d-3}$, so demanding precisely $1/\sqrt5$ selects $d=8$. The point is to connect the rotating cell to the golden geometry of the $E_8\to H_4$ fold, rather than introduce $\varphi$ only when it appears in a mass formula. The demand for that match is a model condition; the extremality calculation then fixes the dimension within that family. The three rotation planes are not, by themselves, a quantisation of their angular momenta. **[T, C; I for the selection criterion]**

The physical motivation is twofold. Extremality gives zero Hawking temperature, while the minimally coupled spinning-amplitude results connect Kerr multipoles to particle observables. Together they suggest a persistent rotating constituent with a possible particle interpretation. Complete stability and the extension of the four-dimensional amplitude results to eight dimensions remain separate questions. The thesis uses the ordinary four-dimensional BPT scaffold in the cell's $3+1$ projected sector; it does not claim that those radii are timelike geodesics of the unprojected eight-dimensional metric. The $E_8\to H_4$ projection, complex-time Brandt factors and Wick-continued projected moments are computed, while their realization as the physical orbital dynamics remains an identification. A separate real-Lorentzian $D=8$ control is therefore outside that projected claim. The thesis places these cells in an $E_8$ lattice and uses dimensional compression and jitterbug motion to describe how a lower-dimensional spatial structure might emerge. **[C for the projections and control; I/open for the physical projected dynamics and cell interpretation]**

To connect the higher-dimensional constituent to a proposed spatial cell, the thesis uses the twelve nearest-neighbour directions of the FCC lattice, arranged as a cuboctahedron. Their unit vectors obey

$$
\sum_{i=1}^{12}\widehat n_i\widehat n_i^{\mathsf T}=4I_3,
\qquad
\frac{3}{12}\sum_{i=1}^{12}\widehat n_i\widehat n_i^{\mathsf T}=I_3.
$$

With this weighting, the cell's directional quadratic form is exactly $\lVert\mathbf v\rVert^2$, with no preferred axis. This supplies the isotropic spatial part of the thesis's proposed interval $c^2dt^2-\lVert\mathbf v\rVert^2dt^2$. The time term and Lorentzian sign are additional physical ingredients: the tight-frame identity alone neither derives Minkowski spacetime nor selects three dimensions. What it offers alongside your thermodynamic account of a flat background is a specific local geometry on which to test that interpretation. **[T, C for the frame; I for the metric]**

The amplitudes comparison also leaves a small arithmetic clue. For the thesis's spin assignment $S=3$, the combinations $2S=6$ and $4S=12$ coincide with the order-six lift of the isotropic modular corner's rotation and the order of the abelianisation of $SL(2,\mathbb Z)$. The interest is their occurrence at the same corner later used in the cosmological comparison, not an identification of an amplitude with a group order. Section 8 develops the rotating-cell calculation and the limitations of transferring four-dimensional amplitude arguments to it. **[C; I]**

### What evolves, and what carries mass?

In this picture, the substrate's geometry evolves along with its excitations. Chapter 4 proposes a descent from the rootless 24-dimensional Leech phase, through a sixteen-dimensional lattice phase and the eight-dimensional $E_8$ cell, to the observed lower-dimensional structure. I identify electromagnetism with the cell's breathing/shear resonance through the cuboctahedral, icosahedral and octahedral configurations, rather than with any one static polyhedron. Gravitational loading may compress or constrain the structure carrying that resonance; it is not the resonance itself. The constituent Kerr involution is a third ingredient, whose coupling to the collective oscillation must be specified. This is the motivation for letting the graph weights evolve later in the note: the interaction geometry is part of the dynamics, not merely a fixed stage for the fields. Lattice classification alone does not supply that evolution. Section 6 develops the finite flow and effective packing models, keeping their relation to the full dimensional descent explicit. **[I; open for the dynamical derivation]**

Mass belongs to the excitations of this interacting system. In Chapter 4's picture, a balanced, coherent mode propagates without a compression defect; a persistent imbalance or trapped deformation carries an excitation energy, interpreted as mass. “Colour defect” here names a failure of the cell's internal balance, not necessarily a net QCD colour charge: the proposed lepton excitation is colour-neutral. The Brandt transitions are intended to describe the internal changes available to the constituents, while the hopping and self-consistency equations determine the proposed excitation's response to its surroundings. This is why a lepton mass is not simply assigned to one classical Kerr mass parameter or one black-hole area level. **[I]**

The proposed confinement mechanism is phase closure. My working physical picture is that balanced lattice-phase closure permits coherent propagation, while a defect can retain an internal twist and close back on itself as a trapped, toroidal excitation. I interpret the resulting rest-frame energy as rest mass. The toroidal shape refers to the excitation's self-closure, not to the Kerr constituent's involution. This is a physical hypothesis, not yet a derivation of a photon or lepton state. **[I]**

There is a mathematical foothold for this distinction: the full braid can return its strands to their original ordering while retaining a nontrivial central twist. Chapter 4's [photon–lepton braid follow-up](notebooks/169_colour_cycle_singlet_and_braid.md) records that calculation and its limitations. The colour cycle, retained braid twist and physical spinor return must be distinguished; a winding angle alone establishes neither colour neutrality nor spin. The next step is to represent the braid on the candidate states and determine their colour transformation, spatial-rotation behaviour and energy. The constant zero mode developed below supplies a separate exact result, not the missing particle identification. **[T, C for the finite structures; open for their physical matching]**

![Proposed propagation and excitation self-closure, followed by a separate six-crossing braid whose strand labels return to their initial order.](figures/figure_01_phase_closure.png)

*Figure 1. Two physical proposals and their distinct algebraic foothold. A: balanced lattice-phase closure permits coherent propagation. B: a closure defect is proposed to retain internal imbalance as the excitation returns to itself. The loop denotes the excitation's proposed path, not the Kerr constituent's shape or its involution. C: the six positive crossings of $(\sigma_1\sigma_2)^3=\Delta^2$ return the three strand labels to their starting order while retaining a nontrivial central braid twist, as checked in notebook 169. The braid is drawn open with fixed endpoints; it is not a particle orbit or a specified physical winding angle. Prism symbols and the upper paths are schematic. Connecting the braid to colour, spin, confinement and mass requires the additional state construction discussed here.*

That distinction also matters for scale. The black-hole parameters, the lattice spacing and the measured particle masses are different quantities. Chapter 4 uses a pion-anchored length in its composite-cell discussion and leaves the interpretation of the corresponding per-constituent energy open. The matrix itself has dimensionless entries; converting its dynamics into physical energies and lengths requires the additional normalisation and matching conditions of the mass construction. The rotating geometry motivates the constituents, but does not by itself supply that conversion.

### Why fifteen states, and why elliptic curves?

The geometric construction still needs an internal dynamics. Chapter 4 supplies a candidate state count by treating the eight-real-dimensional lattice space as $\mathbb C^4$. Its auxiliary unit sphere has the Hopf fibration $S^1\to S^7\to\mathbb{CP}^3$. The first nonconstant scalar Laplace eigenspace of the standard $\mathbb{CP}^3$ geometry has dimension fifteen, the adjoint dimension of $SU(4)$; under $U(3)$ it branches as $1+8+3+\overline3$. This suggests one distinguished state and fourteen others. The singlet here is invariant under $U(3)$ but still belongs to the nonconstant eigenspace: it is not the constant function on $\mathbb{CP}^3$. Identifying it with the Brandt constant mode below therefore requires a map between the two constructions, not just the matching $1+14$ count. The chapter also distinguishes this ambient construction from the actual eight-dimensional black-hole horizon, which is six-dimensional and topologically $S^6$. Matching the ambient modes to physical internal states remains the proposed bridge, not a horizon-spectrum identity. **[T for the geometric counts; I for the state identification]**

Section 4.1.7 makes the many-body reading explicit: a primon is a composite of fifteen Kerr-like constituents, and the fifteen-state operator describes its internal transitions. It is not simply a single classical black hole renamed as a matrix. The $E_8$ packing offers a second way to organise that count: its 240 roots admit the tested partition into fifteen blocks of sixteen. Crucially, §4.1.8b also tests whether the inter-block adjacency is already the Brandt interaction. It is not: the block coupling is uniform, whereas the Brandt matrix has a non-uniform pattern of loops and transitions. Geometry supplies the proposed organisation of the states; arithmetic must supply the interaction. **[C for the partition and comparison; I for the constituent reading]**

Elliptic curves enter through the orbital interpretation in §4.1.8. Elliptic descriptions of Kerr motion motivate representing a constituent's orbital data by a genus-one curve, with an isogeny representing an allowed change of that data. Supersingular curves add the noncommutative structure the thesis seeks: over the algebraic closure in characteristic $p$, their endomorphism algebras are quaternionic. I relate that structure to the rotating cell's ergosphere. The attractor comparison provides a second motivation for considering CM moduli and their reductions.

This is the proposed passage from rotating geometry to arithmetic. Its physical content still has to be established: why these orbital states should be supersingular, why the elementary transition should be a degree-two isogeny, and how far the BPS attractor picture extends to the Myers–Perry cell. Stating those assumptions is important because the matrix construction that follows is exact once the state space and transition rule have been chosen. **[I]**

Once the supersingular state space is chosen, the mathematical construction is precise. Deuring's correspondence relates its curve classes to ideal classes of a maximal order in the definite quaternion algebra ramified at $p$ and infinity. Counting degree-two isogenies between those classes gives the Brandt matrix $B_2(p)$. This supplies an explicit transition rule instead of assigning arbitrary couplings to the fifteen states.

### Why the level is 167

The state count narrows the arithmetic choice immediately. Fifteen supersingular classes give fourteen cuspidal modes; the prime levels with that class count are 167, 173 and 181. Requiring both distinguished CM curves, $j=1728$ and $j=0$, to reduce supersingularly imposes $p\equiv11\pmod{12}$, selecting 167 among those candidates. The same two modular corners return in the cosmological comparison later in the note, so this choice connects the substrate's state count to that discussion.

The fuller arithmetic comparison brings together six conditions:

| Requirement | At level 167 | Role in the construction |
|---|---|---|
| Both special CM curves are supersingular | $167\equiv11\pmod{12}$ | Retains the Gaussian and Eisenstein configurations |
| Imaginary-quadratic class number | $h(\mathbb Q(\sqrt{-167}))=11$ | Matches the eleven-spin count of the 24-dimensional rung |
| Golden quadratic in the spectrum | $T^2+T-1$ | Carries the same golden field as the cell and fold |
| Remaining cuspidal factor | Degree twelve, irreducible, Galois group $S_{12}$ | Keeps the twelve-dimensional complement as one arithmetic orbit |
| Modular-curve genus | $g(X_0(167))=14$ | Gives fourteen cusp forms beside the constant mode |
| Sixth framework walk quantity | $N_{B_6}=144=12^2$ | Matches the substrate's squared coordination count |

The last quantity is the framework's defined walk invariant, not the raw matrix trace $\operatorname{Tr}B^6$. It takes the values $144,159,141$ at the three fifteen-class candidates. The nearby prime 163 fails the comparison: it has fourteen rather than fifteen supersingular classes, no golden quadratic, and imaginary-quadratic class number one. These checks explain why the thesis uses 167 rather than an arbitrary prime. They are not six independent derivations from the Einstein equations; their physical premises, and the choice of isogeny degree two, remain part of the model. Section 8 returns to the wider level comparisons. **[T, C for the arithmetic; I for the selection criteria]**

### From the chosen interaction to a field theory

We therefore arrive at $B=B_2(167)$ through the proposed rotating geometry, its internal state count and the arithmetic requirements on the transitions. This operator was already part of the thesis's substrate and mass construction before I read your scalar paper; it was not assembled to reproduce that theory. The new sheet comparisons reuse that same operator. My physical interpretation is that level 167 labels the resonant vacuum structure—the lattice's underlying “hum”—while its operator spectrum supplies candidate internal modes and the coupling calculation probes their response. The prime is not itself a frequency. A cell action must still select this operator and relate its dimensionless spectrum to physical evolution. **[I, open]**

For a curve in odd characteristic there are three order-two subgroups, hence three outgoing degree-two isogenies counted with multiplicity. That is why every row of $B$ sums to three—not because the row sum was adjusted to imitate the three rotation planes. Consequently,

$$
B\mathbf1=3\mathbf1,
\qquad P=B/3,
\qquad H=3I-B,
\qquad H\mathbf1=H^2\mathbf1=0.
$$

These equations explain the initial attraction of the comparison. The same counting operation gives a probability-conserving walk, a Laplacian with an exact constant mode, and a squared Laplacian that is the candidate finite four-derivative kinetic operator. The thesis interprets the constant mode as the photon. Reversibility comes from the additional Brandt mass-weight identity; it is not a consequence of the row sum alone. With that weighted structure in place, the spectrum also supplies an indefinite form of signature $(8,7)$ and a ghost-parity operator, while a separate involution selects the two-dimensional golden sector. **[T, C; I for the field identifications]**

The attraction is that the transition rule, candidate kinetic operator and proposed state-space structures come from the same finite data. That makes their compatibility something we can calculate. It does not turn stochastic normalisation into the Born rule or a constant zero mode into a gravitational Ward identity. Bateman–Turok's hidden ghost parity gives a specific test at the level of observables; Section 2 develops the weighted adjoints and transition examples needed for that comparison, keeping ghost parity, sheet exchange and time reversal distinct.

Your interacting square poses the harder test. A row identity protects a free constant mode; your Ward identity relates kinetic, cubic and quartic counterterms. The thesis has finite differences, a hopping kernel, determinant actions and a flow of graph weights. Section 3 also gives an explicit finite auxiliary-square action. The question is whether a common geometry–field construction selects its normalisations and protects the interaction, rather than merely allowing us to write it down.

The flow's tendency to select a constant-curvature core is why I considered it a possible geometric parent. Section 3 tests that idea through the actual vertices and the higher difference terms that obstruct a literal use of the continuum exponential chain rule. It also examines double copy as an alternative source of the interaction. In either route, the target is the conformal-factor sector and its protecting symmetry—not a formal square alone.

### Why Hartnoll enters the same construction

There is a second, more explicit bridge from this finite object to cosmology. At an unramified Hecke prime $q$, its quadratic determinant pencil factors as

$$
D_q(u)=\det\!\left(I-uT_q+qu^2I\right)
=(1-u)(1-qu)\prod_{a=1}^{14}
\left(1-a_a(q)u+qu^2\right),
$$

where the product runs over the fourteen cuspidal eigenlines, including the separate embeddings of a newform's coefficient field. The first two factors come from the constant eigenvalue $q+1$. Each remaining quadratic is an inverse local Euler factor. Setting $v=\sqrt q\,u$ gives

$$
1-a_a(q)u+qu^2
=1-2v\cos\theta_{a,q}+v^2,
\qquad 2\cos\theta_{a,q}=\frac{a_a(q)}{\sqrt q}.
$$

This is the charged-pair polynomial in the Hartnoll–Yang conformal primon-gas comparison. The operator already used for the mass construction therefore supplies the local factors to which the chemical-potential language applies. That is why I returned to this line of work while drafting the note. The equality is local and algebraic: a determinant at one Hecke prime is not the global Euler product, nor does it by itself establish a graph-zeta or path-integral identity. **[T; I for the thermodynamic interpretation]**

There is also a consequential difference. Hartnoll–Yang use weight-zero Maass forms for the modular billiard and assume the relevant Ramanujan bound. Here the cusp forms are holomorphic of weight two, and Deligne gives $|a_a(q)|\leq2\sqrt q$, so the local angles are real. The golden pair's coefficients can moreover be computed in $\mathbb Q(\sqrt5)$. This supplies an exactly controlled arithmetic counterpart of the oscillator factor, not a proof that the two spectra describe the same system.

Nor are the underlying geometries interchangeable: Hartnoll's four-dimensional vacuum billiard uses the modular domain, Latham's Lorentzian construction uses $II_{9,1}$, and the thesis starts from $E_8$, with $II_{9,1}=E_8\oplus II_{1,1}$ providing a separate lattice connection. The subsequent sections follow these bridges individually. The cosmological comparison returns to the modular corners and their boundary conditions; the mass comparison follows the golden sector through Heegner heights into these local factors. That is the route by which the scalar question opens into the rest of the note.

*Substrate sources: Chapter 4 §§4.1.2–4.1.4, 4.1.7–4.1.9, 4.6.1, 4.6.3 and 4.7, including the ambient/horizon distinction in §4.1.4c and the inter-block test in §4.1.8b. Level comparison: original letter §5 and notebooks 06–08 and 157. Notebooks 42, 68 and 112 support the frame, local-factor and modular-order comparisons; §§2–3 give the state-space and interaction calculations.*

## 2. The Brandt–Hecke operator and its state space

With the finite state space chosen, the comparison turns on three questions: what is the field, what generates its evolution, and how are probabilities defined? Here a field is a function on fifteen arithmetic classes. The isogeny-counting operator acts on those functions, supplies the proposed kinetic term and separates the sectors used in the mirror and mass constructions. I will establish the weighted state space first, then its symmetries and observables, before returning to the physical interpretations.

The object is the Brandt matrix

$$
B=B_2(167),
$$

acting on the fifteen supersingular elliptic-curve classes in characteristic 167. Its nonnegative integer entries count degree-2 isogenies, and each row sums to three. With column vectors of functions on the classes,

$$
B\mathbf 1=3\mathbf 1,
\qquad
P=\frac{B}{3},
\qquad
H=3I-B.
$$

Thus $P$ is a Markov operator and $H=3(I-P)$ is its graph Laplacian; reversibility follows from the weights below. A constant field has no variation along any isogeny and is therefore annihilated by $H$. The thesis reads this exact zero mode as the photon. Its vanishing eigenvalue comes from the counting identity, not a fitted cancellation, although identifying it with a physical photon requires more than that identity. **[T; I for the photon]**

### The weighted state space

The matrix looks directed because the classes have different automorphism groups. Their mass weights compensate for that asymmetry. They determine both the equilibrium measure of the walk and the inner product in which the operator is self-adjoint, so the weighting must be fixed before discussing amplitudes or adjoints.

In the column-function convention, let $w_i=|\operatorname{Aut}(E_i)|/2$ and

$$
\pi_i=\frac{w_i^{-1}}{\sum_j w_j^{-1}},
\qquad
\Pi=\operatorname{diag}(\pi).
$$

Equivalently, $\pi_i\propto 2/|\operatorname{Aut}(E_i)|$. Detailed balance is

$$
\Pi B=B^{\mathsf T}\Pi.
$$

Writing $L=\Pi^{1/2}$ gives the orthonormal-coordinate representative

$$
S=LBL^{-1}=\Pi^{1/2}B\Pi^{-1/2}=S^{\mathsf T}.
$$

In these same orthonormal coordinates, the Laplacian is

$$
h=LHL^{-1}=3I-S.
$$

Uppercase $H$ and lowercase $h$ are similar, not literally the same matrix. The distinction matters when vectors and projectors are written in a chosen coordinate system, although their spectra agree. **[T, C]**

### Spectrum, protection and the kinetic square

The characteristic polynomial factors as

$$
\det(TI-B)=(T-3)(T^2+T-1)Q_b(T),
$$

where $Q_b$ is irreducible of degree twelve; the previously computed Galois group of this factor is $S_{12}$. The spectrum therefore separates into the constant mode, the golden pair

$$
\left\{\frac1\varphi,-\varphi\right\},
\qquad
\varphi=\frac{1+\sqrt5}{2},
$$

and a twelve-dimensional wild sector. The golden pair consists of two eigenmodes, but not two unrelated arithmetic objects: they are the two real embeddings of one weight-two newform with coefficient field $\mathbb Q(\sqrt5)$. This is why the same pair can later enter both the sheet construction and the mass ladder. **[C; T for the newform interpretation]**

The decomposition can therefore be read as $15=12+(2+1)$: a degree-twelve sector beside the golden pair and constant mode. Section 6 develops a possible geometric counterpart, using the twelve relative edge-amplitude combinations hidden when the cuboctahedron's 24 labelled edges coincide in twelve pairs at the octahedron. I propose comparing those relative combinations with the degree-twelve sector. Equal dimensions motivate the comparison; they do not identify the operators or their physical modes. Nor is this spectral split the same as the flow's twelve retained vertices and three shed vertices: the golden eigenvectors survive on that retained core. **[I, open for the geometric–spectral identification]**

Deligne's bound places every cuspidal eigenvalue in $[-2\sqrt2,2\sqrt2]$, while the row-sum identity fixes the Eisenstein eigenvalue at three. This separates two kinds of protection. The zero mode is protected by an identity; the remaining modes are bounded by an inequality. Their separation gives

$$
\operatorname{gap}(H)\ge 3-2\sqrt2,
\qquad
\operatorname{gap}(H^2)\ge(3-2\sqrt2)^2.
$$

Exact root isolation gives the finite gaps $0.360673320509\ldots$ for $H$ and $0.130085244127\ldots$ for $H^2$. Both have the same unique zero mode. On the golden sector,

$$
\operatorname{Tr}_{\rm golden}H^2
=(3-1/\varphi)^2+(3+\varphi)^2=27.
$$

This is why the square is relevant to the comparison with a four-derivative scalar: it supplies an exact nonnegative finite square, a protected kernel and a distinguished golden contribution. It does not by itself choose the physical propagator. Evolution generated by $h$ and evolution generated by $h^2$ have different dispersions; on the full state space they are not related by a phase and a fixed rescaling of time. A resolvent of $h^2$ also has simple poles in its spectral variable, whereas $(h+\mu I)^{-2}$ has double poles in $\mu$. A squared operator, a squared shifted inverse and a fourth-order spacetime kinetic operator must therefore be kept distinct. **[T, C; I for the field-theory identification]**

The kinetic operator also enters the thesis's existing action construction. Chapter 10 develops a Grassmann determinant action and a Wilson–Dirac hopping kernel, related to $H$ by

$$
I-\kappa B=(1-3\kappa)I+\kappa H.
$$

This separates the hopping kernel into a constant term and a Laplacian term. Chapter 11 considers both Hamiltonian evolution and a proposed $H^2$ quantum-gravity evolution. To compare these with your scalar theory, I need to specify which kinetic operator, causal propagator and observable class belong together. Section 3 addresses the interaction. First, the finite state space lets us examine the observable question directly.

### Why introduce an indefinite form?

The matrix $S$ has eight positive and seven negative eigenvalues. Instead of discarding that sign structure, define

$$
[x,y]=\langle x,Sy\rangle,
\qquad
J=\operatorname{sign}(S),
\qquad
[x,Jy]=\langle x,|S|y\rangle.
$$

The first pairing is nondegenerate with inertia $(8,7)$; the last is positive definite. This makes the finite state space a Pontryagin space $\Pi_7$ with fundamental symmetry $J$. The reason for retaining the indefinite form is not to call negative eigenvalues negative probabilities or negative energies. It is to have, on the actual arithmetic state space, the same mathematical question raised by the hidden-ghost construction: which observables preserve positivity when the natural pairing is indefinite?

The comparison is close but not an identification. Here $J$ is a spectral function of $S$, so any free evolution generated by $S$, $h$ or $h^2$ commutes with $J$ automatically and preserves the $J$ sectors. In Bateman–Turok, ghost parity is additional structure and positivity for the observable class requires weak ghost symmetry. Our free decoupling is therefore elementary spectral calculus; it does not reproduce their interacting theorem. What it does provide is a finite arena in which the adjoint, the allowed sectors and counterexamples can all be computed exactly. **[T, C; I for the comparison]**

Changing the generator does not change this metric. The negative $J$ directions have positive $h$ and $h^2$ energies. If the indefinite form were instead defined with $h$ or $h^2$, it would be positive semidefinite and degenerate at the protected mode, not a Pontryagin metric. This is the precise reason the metric is defined by $S$ while propagation may be defined by $h$ or $h^2$.

The balance is also worth comparing across the levels used for the vacuum and leptons. After removing the constant mode, the computed positive/negative counts are $(7,7)$ at 167, $(8,8)$ at 197, $(10,12)$ at 263 and $(14,14)$ at 349. At three of these levels the excess positive direction is therefore exactly the constant mode; the muon level is the exception. This gives a reason to investigate the sign balance in an interaction, but not a universal cancellation theorem. **[C]**

That balance originally suggested an argument for a positive effective quartic. Notebook 39 gives positive and negative contributions of approximately $2.5691\times10^{-7}$ and $-1.6368\times10^{-7}$ at $\beta=137.035999084$, but examining the expression shows the limitation:

$$
6\operatorname{Tr}\!\left[B(\beta I-B)^{-4}\right]
=-\frac{d^3}{d\beta^3}\operatorname{Tr}\!\left[B(\beta I-B)^{-1}\right].
$$

This is a resolvent response, not the fourth derivative of the stated determinant action $\Gamma_{\rm eff}(\beta)=-\beta+\log\det(\beta I-B)+122\log\beta$. Its positive sum therefore does not establish the proposed quartic, global vacuum stability or the running of the Higgs coupling. I retain the spectral balance as a result, but not the stability conclusion previously drawn from it. **[C for the numerical split; T for the derivative distinction; open for the interaction]**

### Two independent involutions, and a third operation

The first involution is the Brandt operator at the level prime. In orthonormal coordinates write

$$
U=LB_{167}(167)L^{-1},
\qquad
U^2=I,
\qquad
[U,S]=0.
$$

Its even and odd eigenspaces have dimensions thirteen and two. The odd space is exactly the golden sector. This is the proposed mirror reading: thirteen modes are unchanged by exchanging sheets, while the two golden modes change sign. An involution commuting with the Hecke algebra offers a finite counterpart to a mirror compatible with the dynamics, and an odd sector is the natural place to compare your odd scale factor and tetrad condition. It does not yet locate a mirror surface in spacetime. I call $U$ *sheet parity*, not a complete CPT operation. **[T, C; I for sheet parity]**

On cusp forms these Brandt $U_p$ signs agree with root numbers and are opposite to Fricke signs. The golden newform has root number $-1$, which forces its central value to vanish. In weight-two normalisation the functional equation relates $s$ to $2-s$, with centre $s=1$; the centre becomes $1/2$ only after the unitary shift of the spectral variable. This sign connects sheet parity to the arithmetic used for the heights, without identifying the functional equation with a physical reversal of time.

The second involution is the metric sign $J$. Exact rational congruences give the joint table

| Metric sign | $U$-even | $U$-odd |
|---|---:|---:|
| $J=+1$ | 7 | 1 |
| $J=-1$ | 6 | 1 |

Thus $U$ and $J$ are independent labels: $U$ has a $13/2$ split, whereas $J$ has an $8/7$ split. Both metric signs occur within the golden sector: its two $U$-odd eigenmodes lie on opposite sides of the indefinite metric. This joint decomposition is the precise result underlying the proposed chirality comparison. Atkin–Lehner sheet selection and ghost parity cannot be identified with each other. **[C; I for chirality]**

Galois conjugation is a third operation. It exchanges the two embeddings of $\mathbb Q(\sqrt5)$ and hence $1/\varphi\leftrightarrow-\varphi$. It is neither $U$, which is $-I$ on the whole golden sector, nor $J$, which assigns opposite metric signs there. The $13/2$ decomposition is therefore independent of the two-place Galois exchange.

![Fifteen eigenlines separated into constant, golden and complementary sectors, with aligned sheet-parity and metric-sign labels and their joint multiplicities.](figures/figure_02_state_decompositions.png)

*Figure 2. Three decompositions of the same finite state space. Columns denote eigenlines, not spatial cells, and are ordered schematically within each spectral sector. The factor dimensions are $1+2+12$, the $U$ parity counts are $13+2$, and the $J$ metric-sign counts are $8+7$. Both golden lines are $U$-odd but have opposite $J$ signs. These exact counts do not identify sheet parity, metric sign and Galois conjugation with one another.*

The distinction has a concrete consequence for the mass proposal. The golden newform defines an abelian surface $A_f$ with real multiplication by $\mathbb Z[\varphi]$. For a non-torsion point $P$ on a real-multiplication line, self-adjointness of that multiplication for the height pairing gives

$$
\widehat h(\varphi^nP)=h_1\varphi^{2n}+h_2\varphi^{-2n},
\qquad n\in\mathbb Z.
$$

The thesis's golden mass ladder uses the growing component at one real place; the conjugate component contracts. Thus the motivation is a two-place height, not merely the appearance of $\varphi$ as an eigenvalue. The arithmetic surface is also not your cosmological elliptic curve: its Hilbert modular moduli space has complex dimension two, whereas the elliptic $j$-line has dimension one. Section 9 develops the Heegner construction and the additional assumptions needed to turn a height component into a mass, including the extension from integer powers to real physical depth. **[T for the height decomposition; I for the mass reading]**

Time reversal requires antilinearity. Let $\mathcal K$ denote coordinate-wise complex conjugation in the real orthonormal basis and define

$$
\Theta=U\mathcal K.
$$

Then $\Theta$ is antiunitary, $\Theta^2=I$, and for $A\in\{S,h,h^2\}$,

$$
\Theta A\Theta^{-1}=A,
\qquad
\Theta e^{-itA}\Theta^{-1}=e^{+itA}.
$$

The linear involution $U$ preserves the direction of evolution; it is not the antiunitary $\Theta$. Nor does $\Theta$ implement Galois conjugation: coordinate conjugation fixes $\sqrt5$. The finite $\Theta$ is a candidate time-reversing extension of sheet parity. Calling it physical CPT would additionally require its action on spacetime, local fields, charges, spin/statistics and interactions. **[T, C; I, open for CPT]**

This separates reversibility from the arrow of time. The time/sheet carrier goes
both ways: $\Theta e^{-isA}\Theta^{-1}=e^{+isA}$, and neither sign of $s$ is
preferred by the involution. My proposal is that the **bulk** supplies the
macroscopic ordering. Let $\mathcal W(\tau)$ be the changing packing or edge
geometry. If its compression/Ricci dynamics selects a physical branch with a
monotone functional,
$$
\frac{d}{d\tau}\mathcal M[\mathcal W(\tau)]\ge0,
$$
then $\tau$ orders the slices even while the microscopic carrier reverses or
oscillates. A phase-dressed mirror
$\mathcal U_m(\tau)=R_{\phi(\tau)}\mathcal U_{m,0}R_{-\phi(\tau)}$, with
$\mathcal U_{m,0}^2=I$ and $R_{-\phi}=R_\phi^{-1}$, remains an involution,
$\mathcal U_m(\tau)^2=I$, at every slice. This candidate mirror is distinct from
the fixed metric sign $J$; the conjugation alone does not establish compatibility
with the evolving kinetic operator. Forward motion belongs to the proposed
ordered bulk evolution, not to the involution itself. This is the intended meaning of “time goes
back and forth, while the bulk moves it forward.” The reversal identities are
exact. Which bulk variable is physical, and which entropy, volume or curvature
functional proves its monotonicity, remain open. Monotonicity along a chosen branch
would provide an ordering, but does not by itself select that branch or its time orientation. **[T for the reversal algebra;
I, open for the bulk arrow]**

The more specific proposal is that the arrow is the signed chiral spin of the
two golden corner modes. In a real orthonormal eigenbasis of $S$, write
$$
V_g=\operatorname{span}\{\psi_+,\psi_-\},
\qquad
S|_{V_g}=\operatorname{diag}(\varphi^{-1},-\varphi),
$$
and let $\mathcal J_g\psi_+=\psi_-$,
$\mathcal J_g\psi_-=-\psi_+$. Then $\mathcal J_g^2=-I$, and a path
$$
\Psi_g=\rho(\cos\phi\,\psi_+ + \sin\phi\,\psi_-)
$$
has signed phase-circulation rate $\omega_g=d\phi/ds$, which I propose to interpret
as chiral spin. For a time-reversed history, $\Psi_g^{\rm rev}(s)=\Theta\Psi_g(-s)$.
Since $U=-I$ on this real golden plane, its phase is $\phi(-s)+\pi$, so
$\omega_g^{\rm rev}(s)=-\omega_g(-s)$. Applying $\Theta$ at a fixed parameter
value only changes the overall sign of this real vector; the rate reversal
requires reversal of the history. The proposed bulk mechanism selects the
observed arrow by preserving one orientation of this circulation along
gravity's unit principal compression direction $\hat n_g$. With
$P_g=\hat n_g\hat n_g^{\mathsf T}$ the corresponding unoriented line
projector, the locking statement is
$$
(I-P_g)\boldsymbol\Omega_g=0,
\qquad
\boldsymbol\Omega_g\cdot\hat n_g>0
\quad\text{for every physical bulk slice }\tau.
$$
Gravity supplies the compression axis; golden chirality gives it a sign. This
is my precise meaning of the bulk moving reversible time forward. Direct
multiplication gives
$$
[S|_{V_g},\mathcal J_g]
=-\sqrt5\begin{pmatrix}0&1\\1&0\end{pmatrix}\ne0.
$$
The chiral circulation is therefore not a symmetry of the
static Brandt operator. Sustaining the proposed real-plane circulation requires
additional dynamics, for which the evolving bulk coupling is the candidate.
The finite golden sector and noncommutation are exact; the locking law is a
testable physical proposal. **[T, C for the finite algebra; I, open for the
bulk locking dynamics]**

The common axis can be derived more sharply at the finite geometric level.
Receipt 188 selects the two surviving face-odd modes $x-y$ and $y-z$. Their
coefficient vectors
$$
u=(1,-1,0),\qquad v=(0,1,-1)
$$
obey
$$
u\cdot(1,1,1)=v\cdot(1,1,1)=0,
\qquad
u\times v=(1,1,1).
$$
For a general three-channel amplitude $c=(c_R,c_G,c_B)$ the same projector
gives the exact decomposition
$$
c=\bar c\mathbf1_3+c_\perp,
\qquad
\bar c=\frac{c_R+c_G+c_B}{3},
\qquad
\mathbf1_3^{\mathsf T}c_\perp=0.
$$
The symmetric part is color-balanced: $c_R=c_G=c_B$ iff
$(I-P_{111})c=0$. The vectors $u,v$ span the transverse color-imbalance
plane. The threefold color cycle acts on this plane with determinant $+1$,
whereas a color reflection has determinant $-1$. Its oriented area rate is
therefore cycle-invariant but reflection-odd, and its axial-vector form lies
on the symmetric $\mathbf1_3\parallel[111]$ line.

Hence, for $q=a u+b v$, the golden circulation is
$$
\boxed{
q\times\dot q=(a\dot b-b\dot a)(1,1,1).
}
$$
The golden chiral spin is therefore axial along $[111]$ once the already-tested
axis-selected quotient is used; no additional three-vector direction has been
assigned to it. Time reversal changes the sign of the area rate
$a\dot b-b\dot a$.

The tetrahedral compression independently gives the same line. The selected
face has centroid $c_F=\tfrac23(1,1,1)$ and its moving centre is
$c(s)=(1-s)c_F$, so
$$
\frac{dc}{ds}=-\frac23(1,1,1).
$$
The equal-spin Kerr cell supplies a third occurrence:
$$
\mathbf J_{\rm K}=(j,j,j)=j(1,1,1).
$$
Thus golden circulation, the finite compression flow and collective Kerr spin
are all exactly collinear with the FCC threefold axis. Here
$\mathbf J_{\rm K}$ is the effective vector of the three equal spin-channel
charges, not the full higher-dimensional angular-momentum tensor.

There is also a minimal variational equation for this alignment that does not
name a preferred coordinate direction in its defining form:
$$
V_\perp(\mathbf J)=\frac{\kappa}{6}
\left[(J_1-J_2)^2+(J_2-J_3)^2+(J_3-J_1)^2\right]
=\frac{\kappa}{2}\mathbf J^{\mathsf T}(I-P_{111})\mathbf J,
$$
where
$$
P_{111}=\frac13\begin{pmatrix}1&1&1\\1&1&1\\1&1&1\end{pmatrix}.
$$
Its Euler derivative is
$$
\frac{\partial V_\perp}{\partial\mathbf J}
=\kappa(I-P_{111})\mathbf J,
$$
whose kernel is exactly $J_1=J_2=J_3$. Moreover every
permutation-equivariant flow preserves this fixed line. This proves the
minimal $S_3$-symmetric locking mechanism and its stationary locus; deriving
the coefficient and this spin-sector term from the microscopic scalar/Maxwell
action remains open.

The sign locking is already compatible with the stationary chemical-potential
structure. The derived grand generator is
$$
G=H-\sum_{i=1}^3\Omega_iJ_i-\Phi_QQ.
$$
On the equal-spin branch its rotational term is $-3\omega j$. Simultaneous
time reversal $(\omega,j)\mapsto(-\omega,-j)$ leaves this term invariant, while
for fixed positive magnitudes the parallel branch lies below the antiparallel
branch by $6|\omega j|$. The action therefore retains two globally reversed
aligned branches rather than inserting one absolute future. The remaining
identification is $\omega_g\leftrightarrow\Omega_{\rm Kerr}$.

Finally, the actual level-167 intertwiner sends the same selected transverse
pair to the golden sector and the constant face mode to the Brandt photon,
with $(3I-B)\mathbf1=0$. Separately,
$[110]+[101]+[011]=2[111]$, so the symmetric three-channel spatial vector is
$[111]$-aligned. This is the proposed sense in which light rides the same
channel deformed by gravity. The Ward zero and every finite vector identity
above are exact (receipt 198, 48 checks). Identifying the constant Brandt mode
with a propagating Lorentzian photon and deriving a Kerr solution of the common
action remain *[identification/open]*. Sharing an axis does not identify light
with gravity or, by itself, establish photon masslessness.

The thesis also uses the names C, P and T for Galois exchange, reflection of a wild-sector polynomial, and the digit operation $c_k\mapsto(-1)^kc_k$. These are proposed arithmetic counterparts, not a second derivation of $\Theta$. A direct comparison shows why the distinction matters: reflecting the fine-structure digits shifts the fixed point by $+6.9432\times10^{-5}$, whereas replacing the entire matrix by $-B$ shifts it by approximately $-5.8415\times10^{-2}$. The latter changes every resolvent term; the former changes only the scalar digit input. The two sign operations are therefore not interchangeable. **[C, notebook 161; I for the C/P/T labels]**

The tetrahedral construction in §6 gives sheet parity a candidate geometric setting: two reflected packings meet at a planar configuration, and an explicit equivariant map carries a quotient of their face states into the Brandt module. The open question is whether the substrate dynamics selects the physical projection and gives the reflection a spacetime meaning. The finite map does not identify $U$ with the metric sign $J$ or establish a physical action of $\Theta$ on local fields. **[T, C for the finite map; I, open for the dynamical interpretation]**

### Probability, observables and the ghost comparison

With $V(t)=e^{-ith}$, the free evolution preserves the ordinary positive inner product, the indefinite $S$ form and the positive $|S|$ metric, and it commutes with $J$. Separately, the symmetrised walk $P_s=S/3$ obeys

$$
P_s^{2k}=(P_s^k)^{\mathsf T}P_s^k\succeq0.
$$

Three distinct structures are at work here. Row normalization makes $P$ Markov; self-adjoint generation makes $V(t)$ unitary; the displayed identity makes an even-step kernel Gram-positive. Each has its own role in the probability comparison. The last statement would additionally need a spacetime reflection and a field algebra to become an Osterwalder–Schrader reflection-positivity result.

For the indefinite form, the correct adjoint is

$$
A^\sharp=S^{-1}A^\dagger S.
$$

If $[A,J]=0$, this agrees with the adjoint for the positive $|S|$ metric and gives $\operatorname{tr}(A^\sharp A)\ge0$. This is the finite analogue of why the observable restriction matters in the ghost-parity argument: positivity resides in the pairing together with the admissible observable class, not in the matrix entries alone. Pseudo-unitarity without the restriction is insufficient; an exact boost mixing opposite metric signs gives outgoing weights $25/16$ and $-9/16$. They sum to one but cannot be probabilities. **[T, C]**

The observable class is not restricted to functions of the Hamiltonian. On the positive plane spanned by the constant mode and the positive golden mode, let $O$ exchange the two normalized basis vectors and vanish on the orthogonal complement. Then

$$
O^\sharp=O,
\qquad
[O,J]=0,
\qquad
[O,h]\ne0.
$$

Its trace weight is $\operatorname{tr}(O^\sharp O)=2$, so it is a nontrivial self-adjoint observable but not itself a normalized probability. It shows that ghost symmetry permits observables with matrix elements between distinct energy eigenspaces, without yet specifying a dynamical transition. **[T, C]**

There is also a nontrivial positive finite experiment. The constant mode, normalized in the $S$ pairing and written in orthonormal coordinates, is

$$
e_0=\frac{\sqrt\pi}{\sqrt3},
$$

where $\sqrt\pi$ denotes the column with entries $\sqrt{\pi_i}$. It satisfies $[e_0,e_0]=1$ and is not the Euclidean constant vector. Let $e_+$ be the positive golden eigenvector, normalized with $[e_+,e_+]=1$. On their positive two-plane set

$$
u=\frac{e_0+e_+}{\sqrt2},
\qquad
v=\frac{e_0-e_+}{\sqrt2},
$$

and let $P_u,P_v$ be the corresponding indefinite-orthogonal rank-one projectors. Then

$$
A(t)=P_vV(t)P_u,
\qquad
\operatorname{tr}\!\left(A(t)^\sharp A(t)\right)
=\sin^2\!\left(\frac{(3-1/\varphi)t}{2}\right).
$$

The complementary outcome has the corresponding cosine squared and the remaining outcomes have zero weight. This example uses the chosen dynamics and a complete finite outcome family on the prepared two-plane. It preserves $J$ but mixes $U$: $e_0$ is $U$-even and $e_+$ is $U$-odd. It would therefore be excluded if sheet parity were imposed as a superselection rule in addition to ghost parity.

Chapter 11 proposes measurement through the projectors $(I\pm U)/2$ and through cell-dependent access to Hecke eigenforms. This example gives a concrete transition to compare with those proposals: the finite Brandt space admits a normalized, nontrivial ghost-preserving process. Its physical interpretation would require a source and detector capable of preparing $u$ and $v$, together with a justified choice of superselection rules. It is a finite construction, not a proof of the Bateman–Turok QFT theorem. **[T, C; I, open for measurement]**

The weaker algebraic condition can also be realized nontrivially. In a separate fixed-gate example, notebook 166 constructs a ghost-preserving operator $A_0$ with trace weight $9/25$, and a nonzero operator $C$ whose range lies on a null line, with

$$
C^\sharp C=0,
\qquad
\operatorname{tr}(A_0^\sharp C)=\operatorname{tr}(C^\sharp A_0)=0.
$$

Consequently $A_{\rm weak}=A_0+C$ has the same positive trace weight even though $[A_{\rm weak},J]\ne0$. Here $A_0$ is not the time-dependent $A(t)$ above. This is a finite example of the weak-null mechanism rather than the canonical even/odd decomposition. It establishes the algebraic possibility; no preparation, complete measurement family or scattering interpretation is attached to it. **[T, C; open for the physical process]**

### Preview: the two-cell square that is developed in §3

The same finite space now supplies a sharper interaction test. Chapter 11 receipt 186 extracts the golden factor $G_g=\ker(B^2+B-I)$ from the actual level-167 operator. In its positive-Brandt-metric orthonormal basis $(f_0,f_1)$, the restricted operator and two associated axes are

$$
A_g=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},\qquad
Z_g=\frac{2A_g+I}{\sqrt5},\qquad
R_g=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad X_g=R_gZ_g.
$$

Here $R_g$ specifies the orientation; it is not the metric-sign involution $J$. Both $Z_g$ and $X_g$ are real symmetric involutions and they anticommute. The question is whether a bond law can select an entangled state without choosing a Hamiltonian simply because it has that state as its ground vector.

Chapter 11 receipt 187 supplies a conditional answer. On the proposed two-cell tensor product, compare a local action on the first factor with its transpose action on the second:

$$
\Delta_O=O\otimes I-I\otimes O^T,\qquad
\Delta_O\operatorname{vec}(I)=0.
$$

The last identity holds for every two-by-two matrix $O$. Squaring the two golden mismatches gives a positive bond Hamiltonian,

$$
K_Z=\frac12\Delta_Z^T\Delta_Z,\qquad
K_X=\frac12\Delta_X^T\Delta_X,\qquad
H_{\rm sync}=K_Z+K_X
=2I-Z_g\otimes Z_g-X_g\otimes X_g.
$$

Its spectrum is exactly $\{0,2,2,4\}$. The sole zero-energy ray is the metric coevaluation ray, whose normalized representative in the real or complex state space is

$$
|\Omega\rangle=\frac{|f_0f_0\rangle+|f_1f_1\rangle}{\sqrt2}.
$$

More importantly, equal coefficients are unnecessary. Writing the two positive bond strengths as $g_Z,g_X$, to avoid confusing them with the electromagnetic coupling,

$$
\operatorname{spec}(g_ZK_Z+g_XK_X)
=\{0,2g_Z,2g_X,2(g_Z+g_X)\},\qquad g_Z,g_X>0.
$$

Every such choice selects the same ray. If either strength vanishes while the other remains positive, the zero space becomes two-dimensional. Both mismatch channels are essential, but their relative strength is not tuned. The commuting zero-mismatch projectors also recover the pair-Casimir projector:

$$
P_\Omega
=\frac{I+Z_g\otimes Z_g}{2}\frac{I+X_g\otimes X_g}{2}
=\frac{I+C_{\rm pair}}4,
\qquad
C_{\rm pair}=Z_g\otimes Z_g+X_g\otimes X_g+R_g\otimes R_g.
$$

This narrows the interaction assumption from a particular Casimir Hamiltonian to a class of positive two-channel matching laws. It does not yet derive that law from the FCC or complex-time action, or establish that the tensor factors describe separated physical cells. It is also distinct from the nonlinear scalar square in §3: the identity here is finite coevaluation/gluing, not the continuum diffeomorphism Ward identity. Section 3 returns to it in the complete chain from the deterministic CHSH control and Born measure through the magic-angle and prism-cell constructions. The [full report](notebooks/golden_pair_ward_square_report.md) records the construction and the receipt's 29 exact checks. **[T/C for the finite algebra; I for the physical bond law]**

There is an additional consistency condition with the ghost discussion above. This square uses the positive Brandt metric. On the golden factor the metric-sign involution is $J|_{G_g}=Z_g$, so $X_g$ exchanges the two metric signs and is not a ghost-even single-cell observable. The bond Hamiltonian nevertheless commutes with the combined parity $Z_g\otimes Z_g$. Thus the pair result does not silently enlarge the earlier admissible local observable class: a physical measurement model must specify whether it imposes single-cell or composite parity, and which local preparations and detectors it permits. The Bell ray alone does not settle those questions. **[T for the parity algebra; open for the measurement interpretation]**

### The other Hecke operators: one module, several frequencies

Once the state space and its symmetries are fixed, changing the Hecke prime provides another test of the construction. The same fifteen-dimensional module carries $T_q$ for every prime $q\ne167$: these are not unrelated matrices selected separately for different forces.

Every $T_q$ commutes with $T_2$ and with the sheet involution $U$. Because $T_2$ has simple spectrum, each $T_q$ is a polynomial in $T_2$ on this module. Hence the eigenbasis, sheet decomposition and arithmetic sectors persist across frequencies. This is the finite content behind the thesis phrase “one operator, one coupling”: changing $q$ changes the Hecke frequency without changing the state space. The assignment $q=2,3,5,7$ to electromagnetism, strong, weak and gravity remains an interpretation, not a theorem. **[T, C; I for forces]**

Deligne's bound applies frequency by frequency:

$$
|a_q(f)|\le2\sqrt q,
\qquad
(q+1)-2\sqrt q=(\sqrt q-1)^2>0.
$$

Thus the same identity-versus-inequality distinction recurs at every unramified prime: the Eisenstein mode is fixed at $q+1$, while the cusp forms lie below it. The displayed difference bounds the finite Laplacian's spectral gap from below; interpreting that gap as a physical mass requires an energy scale and a field-theory identification.

The golden newform is especially informative because its coefficients can be followed at a fixed real embedding. Choose $f$ by $a_2(f)=1/\varphi$; the other embedding supplies the conjugate root in each row.

| $q$ | $a_q(f)$ | Golden factor | $\operatorname{Norm}(a_q)$ |
|---:|---|---|---:|
| 2 | $1/\varphi$ | $x^2+x-1$ | $-1$ |
| 3 | $-\varphi$ | $x^2+x-1$ | $-1$ |
| 5 | $-1$ | $(x+1)^2$ | $1$ |
| 7 | $1/\varphi-2$ | $x^2+5x+5$ | $5$ |
| 11 | $0$ | $x^2$ | $0$ |
| 13 | $-\varphi-2$ | $x^2+5x+5$ | $5$ |

At two and three the same quadratic appears, but its values exchange places. At five both embeddings give $-1$; at seven and thirteen the original pair returns shifted by $-2$; at eleven the coefficient vanishes. The relations $a_6=a_2a_3$ and $a_4=a_2^2-2$ are also checked exactly. This is one eigenform being followed across primes, rather than a repeated search for a golden pair. Ramification of five in the coefficient field does not by itself force $a_5=-1$; that value is a computation. **[T, C]**

These changes motivated the force dictionary. The rational coincidence at five was the proposed weak-sector loss of golden distinction, the zero at eleven a proposed matter transparency, and the shifted pair at seven a reason to ask whether the gravitational reading could retain the same matter sector. The thesis also formed

$$
W(q)=\operatorname{Norm}(q-\varphi^2)=q^2-3q+1,
\qquad R(q)=W(q)+\operatorname{Norm}(a_q),
$$

and compared these with the full operator's trace and sign pattern:

| $q$ | $\operatorname{Tr}T_q$ | Inertia $(n_+,n_-,n_0)$ | $W(q)$ | $R(q)$ |
|---:|---:|---|---:|---:|
| 2 | 4 | $(8,7,0)$ | $-1$ | $-2$ |
| 3 | 6 | $(9,6,0)$ | $1$ | $0$ |
| 5 | 8 | $(8,7,0)$ | $11$ | $12$ |
| 7 | 14 | $(8,7,0)$ | $29$ | $34$ |
| 11 | 12 | $(7,6,2)$ | $89$ | $89$ |
| 13 | 18 | $(8,7,0)$ | $131$ | $136$ |

The labels “Weyl” and “Ricci” used for these combinations in the thesis are physical identifications, not derived curvature tensors. In particular, $R(3)=0$, but $R(11)=89$, not zero. The change of inertia also prevents reading the excess positive directions as a fixed number of time dimensions. Throughout the state-space construction above, the metric remains the one defined by $S$ at $q=2$; choosing each $T_q$ as a new metric would change the theory, and would make it degenerate at eleven. **[C for the table; I for the force and curvature readings]**

### What the angle and radius comparisons add

The thesis's angle proposal relates several normalisations to $\theta_m=\arctan\sqrt q$:

$$
\sec^2\theta_m=q+1,
\qquad \cot^2\theta_m=\frac1q,
\qquad \cos^2\theta_m=\frac1{q+1}.
$$

The first quantity is the constant eigenvalue. Reading the second as a Born weight and the third as a time fraction is an additional hypothesis, not a consequence of making $P$ stochastic. The proposed time fraction gives $1/4$ at $q=3$ and $1/12$ at $q=11$, motivating the comparisons with the Bekenstein coefficient and conformal Higgs coupling; at the base frequency $q=2$ it is $1/3$. These comparisons use different frequencies, which must remain explicit. **[T for the trigonometry; I for probability, time and coupling identifications]**

The spectral angle is a different angle: an individual cuspidal eigenvalue obeys $\lambda=2\sqrt q\cos\theta_H$. Combining its Deligne ceiling with the geometric angle gives

$$
(q+1)-2\sqrt q
=\sec^2\theta_m-2\tan\theta_m
=(\tan\theta_m-1)^2.
$$

So the universal gap bound is the squared tangent-distance of the lattice angle from $45^\circ$. It vanishes at the formal value $q=1$, not at an available Hecke prime. The thesis uses this ladder to propose a redshift profile $g_{00}(q)=1-\Delta(q)/\Delta(13)$, with $\Delta(q)=(\sqrt q-1)^2$. At the six primes in the table this gives approximately $0.975,0.921,0.775,0.601,0.209,0$. The arithmetic specifies a profile; identifying it with a spacetime metric would require a radial coordinate, an overall scale and field equations. It is neither a derived Schwarzschild solution nor a continuum Yang–Mills mass-gap theorem. **[T, C; I for the redshift]**

There is also an auxiliary trace-angle comparison. If a sector trace $t$ is placed formally in the normalized coordinate $t=2\sqrt q\cos\theta_{\rm tr}$, matching its supplementary angle to a magic angle gives the trace-level map $q'=4q/t^2-1$. For the two-dimensional golden sector at $q=2$, $t=(1/\varphi)+(-\varphi)=-1$, so this auxiliary map lands at $q'=7$. This is a numerical relation built from the aggregate sector trace. It is not the Frobenius angle of either weight-two eigenform: their individual coefficients are $a_2=1/\varphi$ and $a_2=-\varphi$, and neither has discriminant $-7$. No CM-discriminant conclusion is drawn from the trace-angle map. The twelve-dimensional wild trace is likewise not promoted to a single-form Frobenius trace. **[T, C for the identities; I for the angle comparison]**

The coefficient table shows the limit of that proposal: the golden trace is $-1$ at two and three, but $-2$ at five, $-5$ at seven and thirteen, and zero at eleven. The map is therefore not universally $4q-1$; at seven it gives $3/25$, and at eleven it is undefined. For the one-dimensional constant sector, by contrast, the input really is its eigenvalue $t=q+1$. Its normalized value exceeds one for $q>1$, so it has no real spectral angle. This restates the genuine separation between the constant mode outside the Ramanujan interval and the cuspidal modes inside it.

One further identity connects these angles to the local factors used later in the chemical-potential discussion. For $F_\lambda(u)=1-\lambda u+qu^2$,

$$
\frac{F_\lambda'(u)}{F_\lambda(u)}
=\frac{-\lambda+2qu}{1-\lambda u+qu^2},
\qquad
\partial_\lambda\!\left(\frac{F_\lambda'}{F_\lambda}\right)
=\frac{qu^2-1}{F_\lambda(u)^2}.
$$

At $u=1/\sqrt q$, every nonvanishing factor therefore has logarithmic derivative $\sqrt q$, independent of its eigenvalue. This is the unique positive radius where that sensitivity vanishes. It is an equal local response, not a statement that the modes have equal masses or probabilities. Importantly, the constant-mode factor also has this value: being outside the Ramanujan interval does not exempt it from the algebra. The spectral distinction survives in the locations of the roots, not in an exception to this derivative identity. **[T; correction to the interpretation in notebook 38]**

### From the state space to the interaction

We now have a weighted field space, a choice of generators, distinct sheet and ghost operations, and explicit admissible observables with nontrivial transition probabilities. The golden sector connects those states to the height construction, while the other Hecke operators let us vary the frequency without replacing the module. These are the finite ingredients to carry into the interaction problem, with their different notions of conservation and positivity kept separate.

The next question is what happens when the geometry changes. Detailed balance supplies the measure used for the walk and its later entropy calculation, but a flow preserving total edge weight need not preserve the row sums or that measure. If the geometry is to protect a scalar interaction, its evolution must be compatible with the kinetic and observable structures just defined. That is the problem taken up in §3.

*Thesis sources: Chapter 5 §§5.1, 5.3 and 5.5; Chapter 10 §§10.1.1–10.1.1b and 10.3; Chapter 11 §§11.1–11.2, 11.4.3, 11.5.2–11.5.2b and 11.6.8e. Supporting calculations: notebooks 08, 38–39, 65–67 and 161, with the interpretation corrections stated above. State-space checks: [165](notebooks/165_section2_exact_signature.md), [166](notebooks/166_section2_ghost_observable.md), [167](notebooks/167_section2_generators_cpt_kinetic.md), and the [thesis-source check](notebooks/section2_thesis_source_check.md).*

## 3. Geometric protection and the double copy

The previous section fixes the fields, their weighted state space and their observables. The next step is to let the geometry change without losing that structure. Changing the edge weights changes the transitions available to a field, so the kinetic and interaction terms must evolve consistently with them. Your gravitational Ward identity sets a demanding target: it relates the kinetic, cubic and quartic counterterms so that the interacting Lagrangian remains a perfect square. The thesis supplies a geometric flow, a determinant action and an explicit finite auxiliary square. I will examine what each contributes, and where their compatibility still falls short of that Ward identity.

### Why the flow could provide geometric protection

In Chapter 4, the edge weights describe the relative strength of the allowed connections between constituents. Ollivier curvature measures how neighbouring random-walk distributions separate under transport: neighbourhoods that are closer than their centres have positive curvature, while those that spread apart have negative curvature. Thus this notion of geometry is built from the same transitions that act on the fields, rather than imposed through an unrelated embedding. The transport distance and the choice of neighbourhood measures are part of its definition.

The thesis evolves positive edge weights by normalised Ollivier–Ricci flow,

$$
w_e^{\mathrm{new}}=s\,w_e\bigl(1-\delta\kappa_e(w)\bigr),
$$

where $s$ preserves the chosen total edge weight. Here $w_e$ denotes an evolving edge weight, not the fixed automorphism weight $w_i$ used in §2. The common rescaling cancels from the ratio of any two live edges:

$$
\frac{w_e^{\mathrm{new}}}{w_f^{\mathrm{new}}}
=\frac{w_e}{w_f}\,
\frac{1-\delta\kappa_e}{1-\delta\kappa_f}.
$$

For a positive step size that keeps the weights positive, the edge with higher curvature loses relative weight. This is the mechanism behind the surgery: connections are weakened relative to the surviving network, rather than selected from a prescribed deletion list. A strictly positive finite update does not itself set an edge weight to zero; deleting vanishing or numerically negligible edges is the separate limiting or numerical surgery step. On a fixed surviving support, a live weighting is fixed precisely when $s(1-\delta\kappa_e)=1$ on every surviving edge, hence when their curvatures agree. The thesis reads this as a discrete counterpart of $\operatorname{Ric}=\Lambda g$. The fixed-point condition is exact; its interpretation as a gravitational equation is the proposal. **[T; I]**

At level 167, recomputing the curvature after each step leaves a twelve-vertex, fifteen-edge core with

$$
\kappa_*=-0.2176131078\ldots .
$$

Brandt weights, uniform weights, substantial random perturbations and changes to the self-loops all reach the same numerical weighting in the tested basin. The linearised endpoint calculation supports local contraction. This is strong numerical evidence for a selected geometry, not a theorem of global convergence from every positive weighting.

The transport convention matters too. The endpoint curvature is constant when transport uses the ambient distance inherited from the original graph. Replacing that distance by the intrinsic distance of the cut core changes three pairwise distances and four edge curvatures. The result therefore concerns this specified flow and distance, rather than a unique geometry attached to any abstract twelve-vertex graph.

Two normalisations must remain separate. The Ricci update preserves raw total edge weight; it does not preserve equal row sums. At each weighting one may separately form the row-normalised walk $P_w$ on the positive-degree vertices and define

$$
H_w=3(I-P_w),
\qquad H_w\mathbf 1=0,
\qquad H_w^2\mathbf 1=0.
$$

Initially $P_w=B/3$, so this is the operator of §2. On the endpoint it is defined after deleting the isolated vertices. Its constant mode is enforced anew by row normalisation; it is not preserved by the raw total-weight flow. Chapter 7 already computes the unequal initial tangents of the total-weight Ricci evolution and the Ward-row-normalised path. A successful parent action would have to explain why the field kinetic operator follows the latter normalisation while the metric follows the former, or replace both by one coupled rule. That is exactly where geometric selection could become protection rather than a post-processing convention.

The endpoint comparison shows what such protection would act on. With both operators scaled to Perron eigenvalue three,

| Quantity | Original Brandt operator | Weighted fixed-point core |
|---|---:|---:|
| Signed Laplacian gap $3-\lambda_2$ | $0.3607$ | $0.8798$ |
| Absolute gap $3-\max_{k\ne0}|\lambda_k|$ | $0.3607$ | $0.0587$ |

The graph-Laplacian gap opens, while a negative adjacency mode approaches the mirror of the Perron mode and therefore closes the absolute gap. These are endpoint numbers, not a monotonicity theorem, and Deligne's bound controls the original arithmetic operator rather than every reweighted endpoint. The tested flow selects a candidate constant-curvature geometry, removes particular transport channels, and enlarges the minimum $H_w$ eigenvalue over all nonconstant modes. If a joint action makes the row-normalised $H_w$ its matter operator and ties its interaction coefficients to the metric equation, that endpoint could stabilise the same algebraic locus that a Ward identity protects perturbatively. Establishing such stabilisation remains the interaction test.

### From the existing kinetic theory to the interaction

The action construction starts from the hopping kernel already introduced in §2,

$$
K(u)=I-uB=(1-3u)I+uH.
$$

For $|u|<1/3$, its inverse is $K(u)^{-1}=\sum_{k\geq0}u^kB^k$. A matrix entry therefore sums the weighted paths between two states; taking a trace closes the paths. A Grassmann Gaussian over the fifteen internal components gives $\det K$, so integrating those components out contributes $-\log\det K$ to an effective action. This is the concrete path from the transition matrix to an action, rather than an identification based only on similar spectra. **[T]**

Chapter 10 writes the resulting auxiliary potential, before the digit correction, as

$$
\mathcal A_{\rm eff}(\beta)
=-\Gamma_{\rm eff}(\beta)
=\beta-137\log\beta-\log\det(I-B/\beta).
$$

Its stationary equation is

$$
\mathcal A_{\rm eff}'(\beta)=0
\quad\Longleftrightarrow\quad
\beta=137+\operatorname{Tr}\!\left[B(\beta I-B)^{-1}\right].
$$

The determinant supplies the response to hopping; the tree term encodes the chosen backbone $137=144-7$. Writing down the determinant does not independently select that backbone. Nor is this auxiliary potential in one spectral variable already a local spacetime action for $\sigma$. The auxiliary-square construction below supplies explicit field vertices, but it has not been derived from this spectral potential. Connecting the two actions to the same physical fields remains the matching problem. **[T for the rewrite and saddle; I for the physical matching]**

The original walk-to-interaction proposal is easier to assess with its coefficients visible. The framework uses polynomials $p_0=I$, $p_1=B$, $p_k=Bp_{k-1}-2p_{k-2}$ and the traces $N_{B_k}=\operatorname{Tr}p_k(B)$:

| Order | Framework trace | Proposed role |
|---:|---:|---|
| 2 | $20$ | Gauge kinetic coefficient |
| 3 | $18=3\times6$ | Cubic colour–kinematic factorisation |
| 4 | $38$ | Plaquette or field-strength term |
| 5 | $60$ | Five-point term |
| 6 | $144$ | Electromagnetic closure used in the backbone |

For example,

$$
p_6(B)=B^6-10B^4+24B^2-8I,
\qquad
N_{B_6}=1844-10(278)+24(50)-8(15)=144.
$$

The integers are computed spectral data; the interaction labels are the thesis's dictionary. A trace does not specify the external momenta, polarisation tensors or a Feynman vertex. In particular, $18=3\times6$ motivates looking for a colour factor and a kinematic factor, but it does not establish a numerator satisfying a Jacobi identity. **[C; I]**

Three generating functions must be kept separate. The linear hopping determinant has

$$
-\log\det(I-uB)=\sum_{k\geq1}\frac{u^k}{k}\operatorname{Tr}B^k,
$$

whose first six raw traces are $4,50,34,278,284,1844$. The framework polynomial traces are instead $4,20,18,38,60,144$. The quadratic pencil $\det(I-tB+2t^2I)$ is a third object, related to the linear determinant by $u=t/(1+2t^2)$ and a factor $(1+2t^2)^{15}$. Its logarithmic coefficients are not either trace list unchanged. This is where the lattice-gauge partition-function comparison belongs: the operator, measure, variable change and any graph-zeta prefactor must be matched. Neither that comparison nor a finite trace expansion identifies these numbers automatically with continuum Seeley–DeWitt coefficients.

### What the perfect square requires

In your conventions the scalar Lagrangian on the perfect-square trajectory is

$$
\mathcal L_{\rm PS}
=-\frac12\left[\Box\sigma+\lambda(\partial_\mu\sigma\,\partial^\mu\sigma)\right]^2.
$$

Expanding the square produces the four-derivative kinetic term, a cubic term and a quartic term with fixed relative coefficients. With $\Omega=e^{\lambda\sigma}$, the continuum chain rule gives

$$
\frac{\Box\Omega}{\lambda\Omega}
=\Box\sigma+\lambda(\partial_\mu\sigma\,\partial^\mu\sigma).
$$

The square can therefore be written in the conformal-factor variable. This is why a symmetry of the quadratic-gravity parent can constrain all three terms together, and why preserving only the kernel of $H^2$ is not enough. On this interacting trajectory, the Ward identities in §5 of your paper are

$$
Z_3 Z_\sigma^{1/2}=Z_4 Z_\sigma=1.
$$

With the paper's definitions $Z_1=Z_\sigma^{3/2}Z_3$ and $Z_2=Z_\sigma^2Z_4$, these identities tie the kinetic, cubic and quartic terms together. Separately, in the purely cubic theory with the quartic coupling set to zero, the vertex

$$
V_3(p_1,p_2,-p_1-p_2)
=2\bigl[(p_1\!\cdot p_2)^2-p_1^2p_2^2\bigr]
$$

is minus twice the two-momentum Gram determinant. Here $V_3$ denotes the paper's momentum polynomial, with the Feynman-rule prefactor $2i\lambda_3$ removed; it is not the fully differentiated finite-action vertex $V^{(3)}$ below. Its enhanced momentum factorisation gives $Z_1=1$ to all orders. The pure-cubic non-renormalisation theorem is not the same statement as the gravitational Ward identity on the interacting square. A graph interaction must therefore pass two separate tests: reproduce the Gram-determinant or corresponding soft structure in the pure-cubic limit, and possess a parent symmetry that keeps all three couplings on the perfect-square trajectory when the quartic term is present.

The continuum field redefinition suggests a direct finite test: does replacing the differential operator by $H$ preserve the two-term expression inside the square? With $H=3I-B$, ordinary pointwise multiplication and $\Omega=e^{\lambda\sigma}$, define

$$
\Gamma_i(\sigma,\sigma)
=\frac12\sum_jB_{ij}(\sigma_i-\sigma_j)^2.
$$

The resulting expression and its expansion are

$$
\begin{aligned}
\mathcal E_i(\lambda,\sigma)
&=\frac{e^{-\lambda\sigma_i}(He^{\lambda\sigma})_i}{\lambda}
=\frac{3-\sum_jB_{ij}e^{\lambda(\sigma_j-\sigma_i)}}{\lambda}\\
&=(H\sigma)_i-\lambda\Gamma_i(\sigma,\sigma)
-\frac{\lambda^2}{6}\sum_jB_{ij}(\sigma_j-\sigma_i)^3
-\frac{\lambda^3}{24}\sum_jB_{ij}(\sigma_j-\sigma_i)^4+\cdots .
\end{aligned}
$$

For every $n\ge1$, the coefficient of $\lambda^{n-1}$ is exactly

$$
-\frac1{n!}\sum_jB_{ij}(\sigma_j-\sigma_i)^n.
$$

The higher terms are not formal possibilities: for the indicator of vertex zero, the $\lambda^2$ coefficient is exactly $(1/3,-1/6,0,\ldots,0)$. The minus sign of the quadratic difference term follows the positive graph-Laplacian convention; the obstruction is the nonzero higher terms, not a mismatch of sign conventions with $\Box$. A finite difference samples a finite field change, so the exponential generates all its powers rather than stopping at the continuum chain rule. Constant-shift invariance survives, since every term depends only on differences, but that symmetry alone does not preserve the desired cubic/quartic truncation. **[T, C]**

The literal transcription fails because it generates extra interactions. That leaves several possible finite formulations: an auxiliary field, a different product or derivative calculus, or a controlled continuum limit. Each must explain how the desired interaction is recovered rather than simply discard the unwanted powers. The auxiliary construction below tests the first of these possibilities.

### An explicit auxiliary square

I have now tested one such alternative. In the positive reversibility metric $G=\operatorname{diag}(1/w_i)$, with $w_i$ the monodromy weights, define

$$
E_\lambda(\sigma)=H\sigma-\lambda\Gamma_H(\sigma,\sigma),\qquad
S_1[\sigma,F]=\langle F,E_\lambda\rangle_G-\frac12\langle F,F\rangle_G.
$$

Here $\Gamma_H$ is the bilinear extension of the quadratic difference form above, and $G$ is positive, not the indefinite ghost metric. It is the unnormalised version of §2's probability metric: $G=(\sum_iw_i^{-1})\Pi=(83/6)\Pi$. The indicator coefficients below use this $G$ normalization; replacing it by $\Pi$ rescales the whole action. Stationary elimination of $F$ gives $S_B=\tfrac12\|E_\lambda\|_G^2$, with exactly quadratic, cubic and quartic field terms. This is a different, specified action—not the exponential action with its higher terms discarded. The distinction matters already at quartic order: on the indicator field used above, this square is $3/2-\lambda/2+3\lambda^2/8$, whereas the exponential square gives $3/2-\lambda/2+7\lambda^2/8-\lambda^3/8+\cdots$. **[T, C]**

There is a contour qualification. The real-$F$ Euclidean integral diverges because $S_1=\|E_\lambda\|_G^2/2-\|F-E_\lambda\|_G^2/2$. The algebraic elimination is valid; calling it a convergent real Gaussian integration would not be. Choosing $F=i\eta$ with real $\eta$ gives a convergent Fourier-Gaussian representation of $e^{-S_B}$ instead. That choice does not itself establish a physical ghost prescription or Lorentzian unitarity.

The candidate supplies actual vertices. If $H\psi_a=\mu_a\psi_a$ in a $G$-orthonormal basis and $C_{abc}=\langle\psi_a,\psi_b\psi_c\rangle_G$, its cubic vertex is

$$
V^{(3)}_{abc}=-2\lambda
\left[\mu_a\mu_b+\mu_a\mu_c+\mu_b\mu_c
-\frac12(\mu_a^2+\mu_b^2+\mu_c^2)\right]C_{abc}.
$$

The quartic vertex is likewise explicit, and either vertex vanishes with a constant external leg. For conserved Euclidean momenta the bracket becomes $2[p^2q^2-(p\cdot q)^2]$, giving the finite-action vertex a coefficient $-4\lambda$ multiplying that Gram determinant, apart from the mode overlap. But the actual Brandt graph has a nonzero coupled triple for which the bracket is negative, approximately $-3.8451$: its spectral labels cannot all be interpreted as those conserved momenta. On the separate periodic spatial FCC lattice the cubic factor approaches the Gram numerator with $O(a^2)$ corrections. This supplies a spatial continuum test, not yet your four-dimensional theory; matching field normalization and the Lorentzian Feynman prescription remains separate. **[T for the vertex identities; C for the spectral test; open for the physical matching]**

A formal nilpotent auxiliary/ghost completion also exists, but its symmetry allows other shift-invariant choices of $E_\lambda$. It therefore does not select this polynomial or protect its relative coefficients. Its Jacobian $H-2\lambda\Gamma_H(\sigma,\cdot)$ is a different operator from the hopping kernel $I-uB$; the constant shift mode must be fixed before its determinant is used. The useful result is an explicit candidate and a sharper obstruction, not a claim that the interacting-square problem is closed.

*The [auxiliary-square receipt](notebooks/finite_auxiliary_square_vertex_audit.md) gives the cubic and quartic vertices, exact indicator coefficients, spectral counterexample and FCC limit. Its [rerun output](notebooks/_out/finite_auxiliary_square_vertex_audit.out.txt) records all assertions passing. Chapter 10 retains the full construction and contour qualification.*

### A second square: from a shared path to an intercell transporter

The auxiliary scalar square above is not the only finite square in the thesis. A separate
calculation starts with the question raised by the two-sided cosmology: can a deterministic
complete history reproduce the Bell correlations without becoming a Bell-local hidden-variable
model? The calculation then traces the required two-state system back into the actual golden
sector of $B_2(167)$ and asks what intercell matching action selects its entangled state.

#### Deterministic histories do not evade Bell locality

In the basis $|00\rangle,|01\rangle,|10\rangle,|11\rangle$, two sparse weighted hopping
layers prepare

$$
\operatorname{CNOT}(H\otimes I)|00\rangle
=|\Phi^+\rangle
=\frac{|00\rangle+|11\rangle}{\sqrt2}.
$$

The reduced density matrices are both $I/2$. With

$$
A_0=Z,
\qquad A_1=X,
\qquad B_0=\frac{Z+X}{\sqrt2},
\qquad B_1=\frac{Z-X}{\sqrt2},
$$

direct projector evaluation gives

$$
E_{00}=E_{01}=E_{10}=\frac1{\sqrt2},
\qquad E_{11}=-\frac1{\sqrt2},
\qquad S_{\rm CHSH}=2\sqrt2.
$$

All sixteen probabilities are

$$
p(a,b\mid x,y)=\frac{1+abE_{xy}}4.
$$

At each setting pair the four projectors are idempotent, orthogonal and complete; a terminal
ray is repeatable and both marginals equal $1/2$. A single uniform path coordinate
$\xi\in[0,1)$ can reproduce this table deterministically if its terminal partition depends on
the complete setting pair: $(a,b)=F(\xi,x,y)$. But an exhaustive enumeration of all sixteen
local deterministic tables $(A(\xi,x),B(\xi,y))$ gives $|S|=2$ at each deterministic vertex;
every convex mixture satisfies $|S|\le2$. The finite construction is therefore deterministic and operationally no-signalling,
but necessarily global/contextual in its hidden path. A future boundary may participate in
selecting one complete history; it cannot be replaced by two independent local response
functions. Chapter 11 receipt 184 checks **198/198** exact assertions in $\mathbb Q(\sqrt2)$.
The two-boundary interpretation remains **[I]**; the finite calculation does not derive the
settings or the path map from the substrate.

#### Why the terminal weight is a square

Receipt 185 exposes two independent routes to the Born weight. First, adjoint reversal closes
a forward path amplitude $A$ with $\bar A$, so the round-trip weight is the nonnegative quantity
$|A|^2$. More generally, continuity, radiality and multiplicativity give
$w(A)=|A|^\alpha$. A normalized equal binary split has amplitudes $1/\sqrt2$, and

$$
2\left(\frac1{\sqrt2}\right)^\alpha=1
\quad\Longrightarrow\quad
\alpha=2.
$$

Second, under Gleason's stated hypotheses on the complex four-dimensional Bell space—a
nonnegative normalized measure additive on orthogonal projectors and noncontextual at the
observable level—one has $\mu(P)=\operatorname{tr}(\rho P)$. Certainty of the prepared pure
state fixes $\rho=|\psi\rangle\langle\psi|$, and therefore

$$
\mu(P)=\|P\psi\|^2,
\qquad
\mu(|m\rangle\langle m|)=|\langle m|\psi\rangle|^2.
$$

The golden dynamics supplies the same exponent geometrically. For the Fibonacci matrix
$M=((0,1),(1,1))$ at its fixed point $1/\varphi$,

$$
j(M^n,1/\varphi)=\varphi^n,
\qquad
u_n=j(M^n,1/\varphi)^{-1}=\varphi^{-n},
\qquad
\left|\frac{d(M^nz)}{dz}\right|_{z=1/\varphi}=|u_n|^2=\varphi^{-2n}.
$$

Thus the weight-one amplitude is a half-density and its square is the weight-two Jacobian.
The matrix $M^2=((1,1),(1,2))$ contains the invariant triple without attaching fitted labels:
the density exponent is $2$, its trace is $3$, and its quadratic discriminant is $5$.
On the actual Brandt operator, $B\mathbf1=3\mathbf1$, $BD=DB^{\mathsf T}$ and $B/3$ is
row-stochastic. Receipt 185 checks **382/382** assertions, including exact CHSH projector
tables and the golden Jacobian through thirty iterates. This does not prove that every physical
lattice amplitude is a half-density or that the observable assignments satisfy Gleason's
hypotheses; those assumptions remain printed rather than hidden.

#### The two-state system is inside the actual Brandt matrix

Let

$$
G=\ker(B^2+B-I),
\qquad B=B_2(167).
$$

Exact row reduction gives $\dim G=2$. In a Brandt-metric orthonormal basis, the restricted
operator is

$$
A=\begin{pmatrix}0&-1\\-1&-1\end{pmatrix},
\qquad A^2+A-I=0.
$$

Define the centered golden axis and its oriented conjugate by

$$
Z_g=\frac{2A+I}{\sqrt5},
\qquad R_g=\begin{pmatrix}0&-1\\1&0\end{pmatrix},
\qquad X_g=R_gZ_g.
$$

Here $R_g^2=-I$ is the oriented quarter-turn used in §2, not the metric-sign involution $J$.
Then

$$
Z_g^2=X_g^2=I,
\qquad \{Z_g,X_g\}=0,
\qquad X_gAX_g=-I-A,
$$

and $I,R_g,Z_g,X_g$ span the full local $M_2$ algebra. The tensor square embeds exactly in
the 225-state two-copy Brandt module. Its metric coevaluation state is

$$
|\Omega\rangle
=\frac{|f_0f_0\rangle+|f_1f_1\rangle}{\sqrt2},
$$

with exact projector

$$
|\Omega\rangle\langle\Omega|
=\frac14\left(I+Z_g\otimes Z_g+X_g\otimes X_g+R_g\otimes R_g\right).
$$

With the convention of §2, $C_{\rm pair}=Z_g\otimes Z_g+X_g\otimes X_g+R_g\otimes R_g$
has spectrum $3,-1,-1,-1$. The Hamiltonian $H_{\rm pair}=-C_{\rm pair}$ has spectrum
$-3,1,1,1$, so this ray is its unique ground state.
Taking Alice's axes as $Z_g,X_g$ and Bob's as their normalized bisectors reproduces all four
CHSH correlators, all sixteen Born weights and both no-signalling marginals. Receipt 186 checks
**166/166** exact assertions. This is an actual Brandt-to-Bell operator construction, not just
an equality between the Deligne and Tsirelson constants. Physical tensor composition and the
two-cell interaction remain additional hypotheses.

#### Two positive Ward residuals select the same ray

For any local operator $O$, define the diagonal-gluing mismatch

$$
\Delta_O=O\otimes I-I\otimes O^{\mathsf T}.
$$

The vectorized identity obeys $\Delta_O\operatorname{vec}(I)=0$ for an arbitrary symbolic
$2\times2$ matrix. For the Brandt-derived axes,

$$
K_Z=\frac12\Delta_Z^{\mathsf T}\Delta_Z=I-Z_g\otimes Z_g,
\qquad
K_X=\frac12\Delta_X^{\mathsf T}\Delta_X=I-X_g\otimes X_g.
$$

Their sum

$$
H_{\rm sync}=K_Z+K_X
$$

is a manifest positive square with spectrum $0,2,2,4$ and the one-dimensional kernel
$\mathbb Q(\sqrt5)\operatorname{vec}(I)$. More generally,
$\alpha K_Z+\beta K_X$ has spectrum $0,2\alpha,2\beta,2(\alpha+\beta)$, so every
$\alpha,\beta>0$ selects the same ray; either channel alone leaves a two-dimensional kernel.
The two zero-mismatch projectors commute and their product is precisely
$|\Omega\rangle\langle\Omega|$. Receipt 187 checks **29/29** exact assertions. This is a
finite intercell Ward-mismatch identity, not yet the continuum gravitational Ward identity.

#### The magic angle supplies both residuals

Let $e_1,e_2,e_3$ be the three cubic axes and split them using the $[111]$ projectors,
$e_i=\ell_i+t_i$. At the magic angle,

$$
\|\ell_i\|^2=\frac13,
\qquad
\|t_i\|^2=\frac23,
\qquad
\sum_i t_i=0,
\qquad
t_i\cdot t_j=-\frac13\quad(i\ne j).
$$

The three transverse vectors meet at $120^\circ$ and satisfy the tight-frame identity

$$
\sum_{i=1}^3 t_it_i^{\mathsf T}=Q_{111}.
$$

In orthonormal coordinates $c_i$ on that plane, $\sum_i c_ic_i^{\mathsf T}=I_2$. Transport
them to the Hilbert--Schmidt plane $\operatorname{span}\{Z_g,X_g\}$ by
$O_i=(c_i)_1Z_g+(c_i)_2X_g$. Linearity then gives

$$
\sum_i\frac12\Delta_{O_i}^{\mathsf T}\Delta_{O_i}
=K_Z+K_X
=H_{\rm sync}.
$$

The $1/3$ and $2/3$ are therefore longitudinal and transverse geometric fractions, not
coefficients chosen independently to recover the Bell state. Receipt 188 checks **30/30**
exact assertions. Deriving the common microscopic bond coupling and physical map into the
golden operator plane remains open.

#### $E_8$ and $S_3$ fix the normalization; the pair field is genuinely new

For the 240 minimal $E_8$ roots $r$,

$$
\sum_r rr^{\mathsf T}=60I_8.
$$

This gives one isotropic stiffness on every selected cubic three-sector and its transverse
plane. Independently, solving $P^{\mathsf T}CP=C$ for every $P\in S_3$ gives

$$
C=\kappa I_3+\eta\mathbf1\mathbf1^{\mathsf T}.
$$

The magic-angle residuals sum to zero, so the $\eta$ term vanishes and only the common
stiffness $\kappa$ survives. The raw $A_2$ basis
$u=(1,-1,0)$, $v=(0,1,-1)$ has Gram matrix

$$
G_{A_2}=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}.
$$

Its positive polar factor

$$
\sqrt{G_{A_2}}
=\frac12\begin{pmatrix}1+\sqrt3&1-\sqrt3\\1-\sqrt3&1+\sqrt3\end{pmatrix}
$$

supplies the isometry into the orthonormal $(Z_g,X_g)$ plane. Any remaining orthogonal
ambiguity cancels from the summed square. The minimal pair action is consequently

$$
S_{\rm pair}
=\frac\kappa4\sum_i\|\Delta_{O_i}\psi\|^2
=\frac\kappa2\langle\psi,H_{\rm sync}\psi\rangle.
$$

Its Hessian has rank three and the unique coevaluation kernel. By contrast, the existing
one-scalar perfect square has one residual and rank one; an invertible field redefinition
preserves rank. It cannot secretly contain this pair interaction. Receipt 189 checks
**43/43** exact assertions. The equality of the transverse couplings and metric normalization
are derived; the operator-valued field $\psi\in G\otimes G$ and its coupling to the old
scalar, Maxwell and gravity fields are new field-content assumptions.

#### The pair field is an intercell prism transporter

Write $\psi=\operatorname{vec}(T)$, where $T:G_L\to G_R$ carries transverse colour/chiral
coordinates across a shared prism boundary. Column vectorization gives

$$
(O_L\otimes I-I\otimes O_R^{\mathsf T})\operatorname{vec}(T)
=\operatorname{vec}(TO_L^{\mathsf T}-O_R^{\mathsf T}T).
$$

The Ward residual is therefore exactly the failure of $T$ to intertwine the two cell frames.
For aligned frames, commuting with both $Z_g$ and $X_g$ forces $T=tI$. Real norm-preserving
transport leaves $T=\pm I$, both with determinant $+1$; orientation does not distinguish them.
Their normalized vectorizations differ by an overall sign and define the same Bell ray.
Choosing $\operatorname{tr}T>0$ fixes the representative $T=I$; this is an additional convention,
not a consequence of the bond law. A rotated target frame similarly determines its orthogonal
transporter up to sign. Receipt 190 checks
**25/25** exact assertions. It identifies what the pair variable can mean, but does not yet
derive it from the seven prism boundaries.

My local colour rule follows uniquely from $S_3$ symmetry, exclusion of a same-colour hop,
and row normalization:

$$
P_{\rm color}
=\frac{\mathbf1_3\mathbf1_3^{\mathsf T}-I_3}{2}
=P_{111}-\frac12Q_{111}.
$$

The balanced $[111]$ line has eigenvalue $1$; the transverse imbalance plane has the double
eigenvalue $-1/2$. The six directed changes $e_j-e_i$ form the $A_2$ root hexagon in the
$(111)$ slice, and with stationary weight $1/6$ their second moment is

$$
\frac16\sum_{i\ne j}(e_j-e_i)(e_j-e_i)^{\mathsf T}=Q_{111}.
$$

The local imbalance energy is

$$
E_{\rm color}
=c^{\mathsf T}(I-P_{\rm color})c
=\frac12\bigl[(r-g)^2+(g-b)^2+(b-r)^2\bigr],
$$

with exact balance as its unique zero. The hexagon Laplacian spectrum is $0,1,1,3,3,4$;
in winding order it is $0,1,3,4,3,1$, paired by $k\leftrightarrow6-k$. If a unit colour
defect persists through $N$ cells and this local term is additive with coefficient $\kappa$,
its cost is $N\kappa$, giving a precise conditional confinement candidate. Receipt 191 checks
**48/48** exact assertions. The persistence law and coupling still require the microscopic
cell action. Section 8 supplies the subsequent prime-shell and electron-depth composition.

### What finite control does, and does not, provide

Your theory and the finite model solve different finiteness problems. In your calculation, divergent loop constants are related by a gravitational Ward identity. In §4 of the scalar paper, you prove that off-shell correlation functions are IR finite to all orders in perturbation theory by an effective infrared degree count: every interaction vertex supplies at least one power of each adjacent soft momentum, including the separately treated one-line case. This is a theorem for that derivative theory and off-shell regime, not a generic consequence of shift symmetry. The lattice continuum limit and the on-shell degenerate-state analysis remain separate work.

The finite internal determinant contains no ultraviolet momentum integral or $Z$-factor subtraction. That statement is about the fifteen-state calculation, not a guarantee that a lattice or spacetime field theory built from it has no divergences. Even here, the resolvent $(\beta I-B)^{-1}$ has poles at the spectrum, and its Neumann expansion converges only for $|\beta|>\rho(B)=3$. The reference point $\beta=137$ lies well inside that convergence domain. Deligne further bounds the cuspidal contributions, but does not remove the poles or turn every generating function into an everywhere-convergent sum.

The two approaches begin at different ends of the problem. Yours supplies a continuum interaction and its perturbative Ward identities, with non-perturbative lattice questions still to address. The finite construction supplies exact internal spectral control and explicit candidate actions. Connecting them requires a local field interpretation, causal propagation and physical scale dependence that preserve the interaction structure.

The fixed-point comparison involves a separate paper as well as a separate flow. Boyle–Turok–Vaibhav's gravitational fixed point is ultraviolet in the Wetterich flow; it is not the interacting scalar paper's Ward identity. The graph's constant-curvature endpoint is reached under a Ricci-type geometric evolution read, conditionally through the sigma-model analogy, as infrared coarse-graining. These flows should not be identified. The question is whether a matching construction could connect the continuum running, the scalar Ward relation and the finite geometric endpoint without spoiling the interaction through surgery and row normalisation.

The core/shed calculation makes this proposed coarse-graining concrete. Receipt 43 evaluates the diagonal trace of the **full-graph** resolvent $B(137I-B)^{-1}$ at $\beta=137$: $29.4\%$ of that trace lies on the twelve vertices later retained, and $70.6\%$ on the three later shed. Thus most of this response is carried by the states whose connections the flow removes. The split is not an integration over high-momentum modes: both contributions are still computed using the original full-graph propagator, including paths through the other subset. Similarly, the golden invariant used for the subtraction in $137=144-7$ survives in the raw principal cut, not automatically in the differently weighted flow endpoint. These diagnostics identify what a genuine coarse-graining map would have to explain; they do not yet label the two vertex sets as physical UV and IR degrees of freedom.

The reversible walk supplies an exact relative-entropy dissipation formula with respect to its Markov time, using the stationary Eichler mass measure and symmetric conductances. Whether that time can be compared to the geometric-flow parameter, and whether edge decay precedes heat equilibration in a physically meaningful common clock, are separate questions. The rate comparison and its thermodynamic interpretation belong in §6; here they remain a forward link, not evidence for a protected low-energy sector.

### How the double copy could join geometry and interaction

The rotating-cell discussion already has a classical entry point. In the Kerr–Schild representation used in Chapter 4, $g_{\mu\nu}=\eta_{\mu\nu}+\Phi k_\mu k_\nu$, while the associated single-copy gauge field uses the same profile with one null vector, $A_\mu\propto\Phi k_\mu$. This gives a concrete gauge/gravity correspondence for the Kerr geometry motivating the cell. It does not yet give a double copy of the finite hopping interaction or a quantum counterterm identity.

For that, the amplitude construction provides the more demanding pattern. In a colour-kinematics representation,

$$
\mathcal A_{\mathrm{gauge}}=\sum_i\frac{c_i n_i}{D_i},
\qquad
\mathcal M_{\mathrm{grav}}=\sum_i\frac{n_i\tilde n_i}{D_i}.
$$

The gauge numerators must be arranged to obey the Jacobi relations of the colour factors, while the copied object carries gravitational gauge symmetry. This supplies a possible reason—not merely a numerical analogy—for geometric protection: if the quadratic-gravity Ward identity is assembled from gauge-side identities, then the same algebra that makes the interaction a kinematic square could force the flat scalar counterterms to remain a perfect square. On the finite side, the tested Ricci endpoint is a candidate geometry on which that numerator algebra could be represented, while the existing hopping derivative would supply the kinematic data. Neither half alone is sufficient; together they define a concrete program.

This explains the thesis's two proposed replacements: the kinetic count $20=4\times5$ would become $5^2=25$, and the cubic count $18=3\times6$ would become $6^2=36$. The latter is why the dimension-zero field count drew my attention. But a vertex coefficient is not a species count, and neither integer factorisation demonstrates colour–kinematics duality. **[C for the arithmetic; I for the dictionary]**

The arithmetic also distinguishes different meanings of a square. For the golden kinetic eigenvalue $z=(7-\sqrt5)/2$,

$$
z+\bar z=7,
\qquad z\bar z=11,
\qquad z^2+\bar z^2=27.
$$

Thus the norm, the same-place square and the trace of the square cannot be interchanged. The proposed numerator $6$ is rational, so $6^2=6\bar6=36$ cannot discriminate between them. Taking the second numerator to be the Galois conjugate is an extra arithmetic proposal, not a requirement of the double copy. Testing it needs a genuinely irrational numerator in $\mathbb Q(\sqrt5)$ with the requisite momentum, polarisation and Jacobi structure. Nor can the Galois operation be supplied by the involutions of §2: $U$ acts as $-I$ on the entire golden sector, and $J$ assigns its metric signs; neither exchanges the real embeddings.

The gravitational parent must also be matched before drawing the scalar conclusion. A pure Weyl-squared action vanishes on a conformally flat metric, so it cannot by itself reduce to the nonzero Ricci-scalar-squared conformal-factor action. The $(DF)^2\otimes\mathrm{YM}$ construction is relevant as a higher-derivative example, but its extra scalar and two-form states and the required $R^2$ sector must be retained and controlled. The route would be to identify a double-copy theory with the appropriate quadratic-gravity field content, take its conformal-factor limit, and show that its gauge-side identities induce the Ward relation above. The essential match is therefore the field content and symmetry, not the formal appearance of a square.

The special-Galileon route addresses the other target. If the pure-cubic Gram determinant and enhanced soft behaviour can be obtained from a shift-symmetric double copy, it may explain the all-orders $Z_1=1$ result without conflating it with the interacting gravitational trajectory. This route should be tested through the actual vertex produced by the existing derivative, not through the integer $18$ alone.

The auxiliary construction already gives a field-dependent interaction and explicit vertices, together with a spatial FCC test. The newer work in §6 adds two pieces: receipt 195 controls the exponential remainder at $O(a^2)$ for a smooth-field $E_8$ translation stencil, and receipt 196 checks the four-dimensional projected moment tensors and their algebraic Wick continuation. These results do not remove the finite Brandt obstruction: the translation stencil, projected direction multiset and fifteen-state operator are distinct objects. The next step is to connect those constructions and determine whether a physical Lorentzian parent or matched double copy selects and protects the full perfect-square relation. That field construction must also remain compatible with changing edge weights. This brings the two halves of the section together: a selected geometry is useful only if the field dynamics can follow it without losing the interaction structure.

The field counts in §4 ask a complementary question: whether the finite representations can supply the matter content needed by the scalar and cosmological theories.

*Thesis sources and receipts: Chapter 4 §§4.1.9 and 4.6.6–4.6.7; Chapter 7's Ricci-tangent comparison; Chapter 10 §§10.1.1–10.1.1b, 10.1.4b and 10.3.1–10.3.2; Chapter 11 §§11.6.8e–11.6.8f. Flow receipts 121–125 and 135–135b; interaction and double-copy context 13 and 113; exact finite product-rule check [168](notebooks/168_section3_discrete_scalar_product_rule.md). The perfect-square and field-redefinition formulas follow §5, equations (5.1)–(5.6), of the held scalar paper.*

## 4. Field counts and their interpretation

The interaction problem in §3 asks whether the finite theory can reproduce the protected scalar dynamics. There is a second, logically separate question: can its internal states supply the fields your cosmological construction requires? I started from your coefficient system, before looking for its numbers in the thesis.

### What your cancellation conditions require

In the order $(n_1,n_{1/2},n_0,n'_0)$—gauge vectors, Weyl or Majorana spinors, ordinary real scalars, and real dimension-zero Fradkin–Tseytlin scalars—the vacuum-energy and two anomaly conditions have the single null ray

$$
(n_1:n_{1/2}:n_0:n'_0)=(1:4:0:3).
$$

Choosing the twelve Standard-Model gauge vectors therefore gives $(12,48,0,36)$. The forty-eight Weyl fields have the content of three generations of sixteen Weyl species when right-handed neutrinos are included. Their degree-of-freedom count equals that of twenty-four Dirac fields, not forty-eight; this numerical equivalence does not pair the chiral gauge representations into Dirac multiplets or supply their masses. The scalar requirement is equally specific within this free-field calculation: no fundamental ordinary real scalars, but thirty-six fourth-order fields. **[C for the coefficient system and counts]**

These conditions cancel particular gravitational contributions, rather than all of them. At this field content the cosmological-term bracket is

$$
n_0-2n_{1/2}+2n_1+2n'_0=-96+24+72=0,
$$

and the Weyl-squared and Euler anomaly brackets vanish, while the Einstein–Hilbert bracket remains

$$
n_{1/2}-4n_1+n'_0=48-48+36=36.
$$

In your free, conformally coupled matter calculation on a classical metric background, with the conformal Wick rotation and optimized cutoff used there, that last bracket gives

$$
\widetilde G_*=\frac{12\pi}{n_{1/2}-4n_1+n'_0}=\frac{\pi}{3}.
$$

Notebook 01 reproduces this cancellation pattern independently of my construction. It supplies a precise target: the multiplicities, statistics and kinetic operators must reproduce the relative weights, not merely add up to thirty-six and forty-eight. The $\Box R$ total-derivative term, which you set aside in discussing the bulk fixed point, should also be kept distinct from the two cancelled anomaly coefficients when returning to boundaries. **[T, C for the printed coefficient system]**

### Why look for generations in the root geometry?

The root construction explains why sixteen is relevant before making any assignment to graph vertices. Under the thesis's $C_3$ colour action, the seventy-two fixed roots separate into forty $D_5$ roots and two sets of sixteen whose projections give the two chiral $D_5$ half-spinor weight systems. A chiral sixteen of $\operatorname{Spin}(10)$ has the field-content pattern of one Standard-Model generation including a right-handed neutrino. Thus $72=40+16+16$ supplies a representation-theoretic reason to look for generations, rather than simply factor forty-eight. **[C for the root classification; T for the spinor representation]**

The thesis also computes a partition of all 240 roots into fifteen blocks of sixteen and proposes assigning these blocks to the fifteen Brandt vertices. Under that separate assignment, the three vertices shed by the flow would remove $3\times16=48$ roots. The partition does not establish that its blocks are the chiral spinor sectors just described, or give a canonical vertex-to-block correspondence.

A related organisation, $240=40+2\times16+12\times14$, suggests aligning root data with the one Eisenstein, two golden and twelve wild spectral directions. Both proposals seek a map between the operator and the representations. The triality discussion in §7 asks how such a map could select and organise three generations. **[C for the partition and arithmetic; I for the assignments]**

There is a representation issue to settle within those proposals. The external $A_2$ in the $E_8$ decomposition fixes the entire neutral sixteen, whereas colour inside a conventional $\operatorname{Spin}(10)$ generation acts on its quark components and leaves its lepton components singlets. These are different actions unless a further identification is supplied. The thesis already explores the $\operatorname{Spin}(10)$/Pati–Salam route; I need to make its colour embedding compatible with the root and Brandt assignments, rather than assume that the two uses of “sixteen” supply that compatibility. This is the specific field-content test recorded in notebook 169. **[C for the representation tests; I, open for the correspondence]**

The tower gives a further observation behind the generation question in the original account. Its Brandt dimensions are $15,17,23,29$, so the excesses over the vacuum are $2,8,14$, separated by six. This is an exact pattern at the three selected particle levels. It does not independently select those levels, exclude a fourth generation, or turn the dimension differences into chiral multiplets. I retain it as a constraint for a proposed generation mechanism to explain, not as another derivation of three generations. **[C; I for the interpretation]**

### Where thirty-six and forty-eight occur arithmetically

There are also counts that can be made without first assigning a Standard-Model representation. They arise on different spaces, and that distinction matters.

The first candidate comes from the auxiliary-level-2 Brandt module at 167. Its forty-two dimensions have the decomposition

$$
42=1+2\times14+13.
$$

These are one Eisenstein mode, two fourteen-dimensional cuspidal sectors and thirteen orientation modes. This auxiliary module is not the fifteen-state module of §2: its $T_2$ has constant eigenvalue five, not three, so the original $H=3I-B$ cannot be transferred to it unchanged. The last thirteen modes lie at auxiliary $T_2$ eigenvalues $+1$ and $-1$, with multiplicities six and seven. Removing the six-dimensional $+1$ eigenspace from the full module therefore leaves $1+28+7=36$ dimensions. This explains what is being counted: the proposed scalar sector is a particular spectral complement, not thirty-six cells or thirty-six orientation modes. The thesis calls the six positive orientation modes the interface sector; that interpretation is the reason for the subtraction, and is what would have to be justified physically. **[C for the decomposition; I for the interface and scalar assignments]**

A second candidate uses the level-prime Hecke involution $U_p$ on the ordinary Brandt module at each prime $p$—the same convention as $U$ in §2, not the auxiliary module's $T_2$ orientation split:

| Level $p$ | $\dim\ker(U_p-I)$ | $\dim\ker(U_p+I)$ | Class number $h(\mathbb Q(\sqrt{-p}))$ |
|---|---:|---:|---:|
| 167 | 13 | 2 | 11 |
| 197 | 11 | 6 | 10 |
| 263 | 18 | 5 | 13 |
| 349 | 18 | 11 | 14 |

Across the tower there are sixty $U_p$-even modes and twenty-four $U_p$-odd modes. Their signed excess is $60-24=36$, equivalently the sum of involution traces $11+5+13+7$. The imaginary-quadratic class numbers instead sum to $11+10+13+14=48$. Thus the proposed thirty-six is an imbalance between symmetry sectors, whereas the forty-eight counts arithmetic classes. The thesis connects the latter with the class-number organisation of BPS attractors; identifying those classes with Weyl species would be a further physical step. This is why both counts enter the comparison, without being a boson–fermion decomposition of one space. Their dependence on the four chosen levels remains important; §8 explains that choice. **[C; I for the BPS and field assignments]**

The ratios provide another motivation: your solution requires three dimension-zero scalars and four Weyl fields per gauge vector. In the finite construction, three is the colour count and four is $\operatorname{Tr}B_2(167)$. I regard that as a reason to look for a common representation-theoretic explanation, not as an additional derivation of the field content. **[C for the numbers; I for the comparison]**

The three counts have different meanings: a spectral-complement dimension, a signed excess across the tower, and a sum of class numbers. They cannot be added together or treated as independent confirmations of one field count. The useful question is which, if any, counts internal field species rather than discretized modes of a field. An action and its representations should decide that interpretation.

### The expansion I would like to connect to yours

The action gives a way to ask whether these arithmetic counts belong to the same physical problem. Your calculation expands traces of matter kinetic operators and reads off cosmological, Einstein–Hilbert and curvature-squared terms. Their coefficients know both the field multiplicity and how each field couples to curvature. Reproducing the null ray therefore requires more than a list of finite dimensions: it requires the corresponding operators and their relative contributions.

The Chamseddine–Connes spectral-action viewpoint motivates the other side of that comparison: expanding a trace of a function of an operator can organise geometry into cosmological, Einstein–Hilbert and curvature-squared terms. In the thesis, the operator describes the proposed substrate rather than the free matter fields being integrated out in your calculation. It is therefore reasonable to compare the organisation of the two expansions without expecting their coefficients to agree.

On the finite side, the proposed sequence is
$$
N_{B_0},N_{B_2},N_{B_4},N_{B_6}=15,20,38,144.
$$
Here $N_{B_0}=15$ is the module dimension and the other entries are traces of the walk polynomials distinguished from raw powers of $B$ in §3. The thesis places these in spectral-action slots. A limiting argument, including normalization, length scale and the choice of trace functional, must establish their correspondence with continuum heat-kernel coefficients; the formal resemblance between two trace expansions does not do that. In particular, twenty is a finite trace of the proposed substrate operator, whereas thirty-six in your Newton-coupling calculation is a summed matter-field bracket. I am comparing the organisation of the expansions, not equating these coefficients. **[C; I, open for the continuum correspondence]**

The finite-geometry comparison is also why the root and generation counts enter here. The original calculation compares the sixteen internal components of a generation and the three-generation structure with Connes' finite Standard-Model geometry, and proposes expressing Yukawa traces through walk counts. These suggest where to seek field representations and their couplings, rather than treating the matter counts as isolated integers. Matching dimensions does not yet identify an algebra's action on the Brandt space; the representation and first-order-condition tests return in §7. **[C for the counts; I for the proposed common geometry]**

Your condition $n_0=0$ also motivates the Higgs comparison. The thesis proposes that the Higgs describes a collective rigidity of the substrate rather than a fundamental Klein–Gordon degree of freedom. In that picture, the observed low-energy dynamics, couplings and electroweak scale would have to emerge from the collective response. This offers a possible way to reconcile an effective Higgs with your field count, but neither the Higgs mechanism nor dimensional transmutation follows from the rigidity interpretation alone. **[I]**

Two dimension-zero questions must remain separate throughout. The anomaly and fixed-point counts concern thirty-six free Fradkin–Tseytlin fields; the later perfect-square theory concerns an interacting scalar representing the conformal factor in conformally flat quadratic gravity. Likewise, the two-dimensional golden spectral sector in the next comparison is not the thirty-six-dimensional candidate multiplicity. I am proposing an operator-level and a multiplicity-level comparison, not claiming that two eigenmodes are thirty-six field species. Explaining how those roles coexist in one finite theory is part of the task. **[I, open]**

### From a count to a perturbation spectrum

Your primordial-perturbation proposal makes the dynamical question concrete: the dimension-zero sector couples to the high-temperature Standard-Model trace anomaly, with QCD running giving the leading-order estimate

$$
n_s-1\simeq-\frac{7\alpha_3(M_P)}{\pi}.
$$

As you describe it, this is a heuristic argument, using Planck-scale matching and an approximately constant scaling dimension to extrapolate to cosmological wavelengths. The mechanism is more specific than a numerical tilt: it involves the field correlator, its coupling to the plasma and the running strong coupling.

The finite candidate for the correlator comparison is the golden pair in the original fifteen-state module, not the thirty-six-dimensional complement of the auxiliary module. Its eigenvalues $1/\varphi$ and $-\varphi$ are the roots of $T^2+T-1$. Applying the proposed four-derivative kinetic operator $H^2=(3I-B)^2$ gives

$$
\operatorname{Tr}_{\mathrm{golden}}H^2
=(3-1/\varphi)^2+(3+\varphi)^2
=27=|\det B_2(167)|.
$$

This is the connection to §2: the same quadratic sector that carries the two metric signs also supplies the numerator of the proposed tilt. The thesis pairs it with $28=\dim\mathrm{SO}(8)$ to propose $n_s=27/28=0.9642857\ldots$. In the Planck 2018 comparison quoted in the thesis, $n_s=0.9649\pm0.0042$; your leading-order expression with $\alpha_3(M_P)=0.0189$ gives approximately $0.9579$. These numbers explain why I pursued the comparison. They do not put the two proposals on the same footing: yours supplies a perturbation mechanism, whereas the ratio on my side is an arithmetic assignment. **[C; I for the cosmological interpretation]**

The later notebooks also test whether the resolvent correction used elsewhere in the thesis can be transcribed to the tilt. With the digit term set to zero, that assumed transcription gives approximately $0.9645473$; the rational value is therefore not established as correction-free. Neither a perturbation equation nor an independent digit system for the tilt has been derived. To move beyond this numerical comparison, I tested the finite Gaussian correlator under three boundary prescriptions. The result below gives a definite observable to connect to the continuum scalar and its trace-anomaly coupling. **[C for the conditional calculation; open for its dynamical justification]**

### What the boundary test actually preserves

Your question about boundary effects on the dimension-zero correlator gives this comparison a sharper test. Notebook 44 removed the three shed vertices and found that the golden eigenvalues survive in the twelve-dimensional core. Three surviving rows lose a connection, and the core Perron eigenvalue falls from three to approximately $2.900519$, but the golden eigenvectors vanish on the removed vertices. That establishes spectral persistence. I wanted to know whether the actual field covariance survives too.

[Notebook 170](notebooks/170_boundary_correlator_comparison.md) makes that comparison for a specified positive Euclidean Gaussian action. With $H=3I-B_2(167)$ and the normalized stationary metric $\Pi$, I use

$$
S_\epsilon=\frac12\phi^T\Pi(H^2+\epsilon I)\phi,\qquad
\langle\phi\phi^T\rangle=(H^2+\epsilon I)^{-1}\Pi^{-1},\qquad \epsilon>0.
$$

The metric factor matters because the raw Brandt matrix is not symmetric in ordinary coordinates. I keep the original weights and inherited core normalization throughout. In the notebook's zero-based labels, the shed set is $D=\{0,11,12\}$ and the core $C$ consists of the other twelve vertices, with inherited metric $\Pi_C=(6/83)I_C$. I do not renormalize that metric after cutting. This is not the evolved, row-normalized core of §3, nor a construction of the indefinite-metric quantum theory.

There are three different ways to impose the boundary: cut $H$ before squaring it; pin the shed field values to zero in the original squared action; or integrate out the shed fields. Writing $K=H^2+\epsilon I$, their core kernels are

| Prescription | Core kernel, with the inherited metric $\Pi_C$ |
|---|---|
| Cut first, then square | $H_{CC}^2+\epsilon I_C$ |
| Pin the shed fields | $K_{CC}=H_{CC}^2+H_{CD}H_{DC}+\epsilon I_C$ |
| Integrate out the shed fields | $K_{CC}-K_{CD}K_{DD}^{-1}K_{DC}$ |

Each kernel gives the raw-coordinate covariance $K_{\rm core}^{-1}\Pi_C^{-1}$. The first two differ because setting $\phi$ to zero on the shed does not force $H\phi$ to vanish there. The pinned action retains that positive boundary contribution; cutting first discards it. Integration instead produces the Schur complement in the third row. In particular, $H_{CC}=3I_C-B_{CC}$ retains the original diagonal three; it is not the intrinsic degree Laplacian of the cut graph.

**The entire golden-sector covariance agrees under all three prescriptions, for every positive regulator.** Its coupling to the shed vanishes for both $H$ and $H^2$, so the boundary contribution and the Schur correction annihilate this sector. Its mixed covariances with the complementary core sector also vanish. In orthonormal golden coordinates, the common covariance has trace

$$
\operatorname{Tr}_g C_\epsilon
=\frac{2\epsilon+27}{\epsilon^2+27\epsilon+121}
\longrightarrow \frac{27}{121}.
$$

Thus twenty-seven is the kinetic-square trace, not the covariance trace; neither alone derives $n_s=27/28$. **[C]**

The rest of the field does feel the boundary. For the same local difference $\phi_1-\phi_2$, using the original vertex labels, the zero-regulator variances are approximately $4.568119$, $2.565321$ and $9.519437$ for cut, pinned and integrated fields respectively. These are dimensionless finite-model values. Integration retains the uniform zero-mode pole, so an individual field variance diverges; this difference has a finite limit because its source sums to zero. The calculation therefore protects a particular observable sector, not every local correlator.

![The actual fifteen-state Brandt graph, its twelve-state core and three boundary states, followed by the cut, pinned and marginalized Gaussian comparisons.](figures/figure_03_brandt_boundaries.png)

*Figure 3. One matrix, three boundary treatments. A: the graph is extracted from the level-167 matrix in notebook 168 and matched by hash to notebook 170. Blue vertices form $C$; ochre vertices form $D=\{0,11,12\}$. Each line represents a pair of nonzero off-diagonal entries, not a physical separation. Unlabelled lines have weight one in both directions; on the two asymmetric links, the number nearer a vertex gives the outgoing entry from that vertex. Loop labels give $B_{ii}$. Dashed ochre links mark the core–boundary connections. Crossings without a numbered vertex are not connections. B: removing those states before squaring, fixing their fields in the original squared action, and integrating over their fields produce the three kernels in the table. C: the entire projected golden covariance agrees, while the same raw-coordinate observable $\phi_1-\phi_2$ has three different variances. Bars share a linear scale and zero baseline; displayed values use the inherited metric, with no post-cut renormalization. The golden trace is in orthonormal coordinates and is not directly comparable in normalization to those local variances. The integrated difference cancels the uniform pole; individual integrated field variances do not. These are finite Gaussian results, not continuum boundary conditions.*

There is also a useful failure test. Weakening the interior edge $(3,4)$ by $1/10$ in both directions and transferring the lost weights to the corresponding diagonal holding terms preserves nonnegative hopping, detailed balance and row sums. It nevertheless destroys the golden factor and, at the tested regulator $\epsilon=1$, the covariance equality projected onto the original golden sector. This is a controlled perturbation, not a Ricci-flow trajectory. Conservation of the uniform mode alone is not enough. Notebook 170 records 127 exact checks, including this counterexample. **[C]**

The finite Gaussian boundary comparison is now resolved under these assumptions. The physical questions remain: does the cosmological scalar select this sector, what continuum fourth-order boundary data correspond to the cut, and do the relevant interactions couple it back to the boundary-sensitive modes? Those are the bridges needed before the finite result can support your perturbation mechanism. **[Open for the continuum and interacting correspondence]**

The sheet construction in §6 offers a concrete next test: pull this Gaussian action back through the face-to-Brandt map and determine which face observables reproduce the protected covariance. The face inner product, normalization and treatment of the map's kernel must be specified. Nor does sheet-odd parity force zero field values on every face: the combined reflection exchanges antipodal face labels, so opposite values can remain nonzero at the sheet. The rank-two spatial geometry and the two-dimensional golden mode space need an operator-level connection, not just a dimension count. **[I, open for the boundary-field identification]**

This leads from the field content to the cosmological background itself. The next section compares your two-sheeted scale factor with the arithmetic geometry, and brings Hartnoll's work into the discussion.

*Thesis sources and receipts: Chapter 5 §§5.5.6–5.5.7; Chapter 7's internal-state and Yukawa comparisons; Chapter 8's SO(10)/Brandt correspondence; Chapter 10's spectral-action bridge; Chapter 11's golden kinetic sector and boundary covariance; Chapter 12's proposed tilt. Notebooks 01, 05, 12, 14, 20, 39, 44–46, [169](notebooks/169_colour_cycle_singlet_and_braid.md) and [170](notebooks/170_boundary_correlator_comparison.md). Notebook 45 corrects the earlier higher-order claim in 44. Paper sources: [Boyle–Turok (2021b)](#ref-boyleturok2021b), equations (13), (16a) and (16b); [Boyle–Turok–Vaibhav (2025)](#ref-btv2025), equations (1), (2) and (12); [Turok–Boyle (2023)](#ref-turokboyle2023); [Anderson–Bateman–Herzog–Turok (2026)](#ref-anderson2026), §5.*

## 5. The bang brings Hartnoll into the picture

The boundary calculation in §4 gives a finite question to carry into the cosmological comparison: which modes can remain coupled in the interior while a selected sector is insensitive to the boundary? Your free-boundary construction and Hartnoll's treatment of singularities approach that question from different directions. The connection I want to examine begins with the elliptic geometry of your scale factor, then asks whether the boundary data can be related—not whether the two dynamics can simply be identified.

### The scale factor and its degree-two quotient

For radiation and positive vacuum energy, your Friedmann equation and its elliptic solution are

$$
\left(\frac{da}{d\eta}\right)^2
=\frac13\left(r-3\kappa a^2+\lambda a^4\right),
\qquad
a(\eta)=\alpha\,\mathrm{sn}(\beta\eta,m),
\qquad
x=\frac{(3\kappa)^2}{\lambda r}=\frac{(1+m)^2}{m}.
$$

Here $r>0$ is the conserved radiation-density coefficient, $\lambda>0$ is the vacuum-energy density in the paper's convention, and $\kappa$ is spatial curvature. The Jacobi parameters $\alpha$ and $\beta$ set the scale-factor amplitude and conformal-time scale; they are not the fine-structure constant and inverse hopping variable used elsewhere in this note. Likewise, this $\lambda$ is not §3's scalar interaction coupling. The parameter $x$ labels the elliptic invariant, not the complete physical solution: it loses the sign of $\kappa$. There are also **two elliptic-curve constructions** to distinguish. With $u=\mathrm{sn}(z,m)$ and $v=du/dz$, the full scale-factor torus has the quartic model

$$
E_{\mathrm{time}}:\quad v^2=(1-u^2)(1-mu^2).
$$

The map $(u,v)\mapsto(X,Y)=(mu^2,muv)$ gives a degree-two quotient,

$$
E_{\mathrm{quot}}:\quad Y^2=X(X-1)(X-m).
$$

For nonsingular parameters $m\ne0,1$, and compatible choices of origins, this is a degree-two isogeny, not a birational change of coordinates. The source and target are generically non-isomorphic, although their complex isomorphism classes can coincide at special values, including the flat case below. The map identifies $(u,v)$ with $(-u,-v)$, the simultaneous sign change under a half-period translation. That operation must itself be distinguished from conformal-time reflection about the bang, which sends $(u,v)$ to $(-u,v)$. The quotient retains $a^2$ but not the sign of $a$.

The two invariants are

$$
j_{\mathrm{time}}(x)=16\,\frac{(x+12)^3}{(x-4)^2},
\qquad
j_{\mathrm{quot}}(x)=256\,\frac{(x-3)^3}{x-4}.
$$

Notebook 171 verifies both from Weierstrass models, the degree-two isogeny, and the quartic-to-cubic maps. The distinction changes the interpretation of the earlier CM calculations: notebooks 02–03 computed the **quotient** invariant. At $x=0$ both curves have $j=1728$, but at $x=3$ the quotient has $j=0$ while the full time torus has $j=54000$. **[T for the elliptic construction; C for the exact checks]**

The flat case therefore remains lemniscatic, with CM by $\mathbb Z[i]$. Its periods contain the same $\Gamma(1/4)$ constants appearing in your calculations:

$$
K(-1)=\frac{\Gamma(1/4)^2}{4\sqrt{2\pi}},
\qquad
K(1/2)=\frac{\Gamma(1/4)^2}{4\sqrt{\pi}}.
$$

Both curves degenerate at $x=4$, the parameter appearing at the Einstein-static boundary on the positive-curvature branch. None of this derives a scale factor from the Brandt matrix; it identifies which arithmetic object is being compared with your solution.

### Two corners, and two different kinds of modulus

Hartnoll–Yang's four-dimensional BKL billiard is half the modular fundamental domain. Its elliptic corners are represented by $i$ and $\rho=e^{i\pi/3}$, with $j=1728$ and $j=0$. Those corners arise from finite-order modular stabilizers—the same extra automorphisms that distinguish the square and hexagonal elliptic curves. This is why the corner comparison has mathematical content beyond matching two integers. **[T]**

The quotient family reaches those corners at $x=0$ and $x=3$. The full time-torus family does not follow the same path. For the physical range $x\geq0$, excluding the singular value four,

$$
j_{\mathrm{time}}(x)-1728
=\frac{16x(x-36)^2}{(x-4)^2}\geq0.
$$

The full time-torus family therefore stays on the real-$j\geq1728$ wall: it reaches the square corner at both $x=0$ and $x=36$, but never the hexagonal corner. The two-corner path belongs to the quotient family.

A different two-corner comparison survives. Your time modulus describes the complex-time dependence of $a(\eta)$; Hartnoll's modulus describes a spatial shape. Solving his coordinate relations at $\beta_1=\beta_2=\beta_3$ gives $\rho$. Thus an isotropic flat universe has $j=0$ for its spatial shape and $j=1728$ for its time torus. The two symmetry-wall reflections at $\rho$ exchange the spatial axes and generate $S_3$; the square time lattice admits multiplication by $i$. These are different symmetry operations on different variables. Reading the two distinguished graph cells as places for those moduli is the physical identification I am proposing. **[C for the coordinate calculation; I for the cell interpretation]**

This comparison concerns the symmetry of the moduli, not their dynamics: an elliptic fixed point of the modular group need not be a fixed, non-chaotic trajectory of BKL evolution.

### What reduction at 167 preserves

The graph enters through supersingular reduction. For primes greater than three, the square CM curve is supersingular when $p\equiv3\pmod4$, and the hexagonal one when $p\equiv2\pmod3$. At $167\equiv11\pmod{12}$ both occur. Their reductions are $1728\mapsto58$ and $0\mapsto0$, identified with vertices 0 and 11 by the automorphism weights and isogeny data. **[T, C]**

The same splitting conditions have a second reading. The modular curve $X_0(167)$ covers $X(1)$ with degree $168$, but its group has no elliptic points of orders two or three:

$$
\nu_2=1+\left(\frac{-1}{167}\right)=0,
\qquad
\nu_3=1+\left(\frac{-3}{167}\right)=0.
$$

Thus the elliptic contribution associated with torsion classes is absent from the ordinary Selberg trace formula at this level. This does not remove the elliptic term from Hartnoll's level-one problem. It says that the congruence allowing both special supersingular cells is also the congruence removing elliptic stabilizers on the cover. These are two consequences of the same quadratic nonsplitting, not independent evidence selecting the level. **[T, C]**

The CM reductions used in the flow comparison are as follows. The column headed $x$ uses the quotient map explicitly.

| Original vertex | CM discriminant | Quotient $j$ | $x$ with this quotient | Full time-torus $j$ at that $x$ | Flow outcome |
|:--|--:|--:|--:|--:|:--|
| 0 | $-4$ | $1728$ | $0$ | $1728$ | Shed |
| 11 | $-3$ | $0$ | $3$ | $54000$ | Shed |
| 12 | $-7$ | $-3375$ | $63/16$ | $16581375$ | Shed |
| 14 | $-8$ | $8000$ | $8$ | $8000$ | Retained |

The full time tori in the middle two rows have CM discriminants $-12$ and $-28$, respectively, rather than $-3$ and $-7$. Supersingularity survives the degree-two isogeny at 167, but the resulting vertex need not be the same: those two full invariants reduce to 59 and 112, not 0 and 132. The table therefore does not show that the flow sheds the three full scale-factor tori. It shows that it sheds these three CM **quotient** cells. **[C]**

This is still useful structure. The graph distinguishes which CM configurations detach, rather than treating all CM cells alike. Across the recorded scan of 76 prime levels below 400, each of the ninety-seven shed cells has at least one fingerprint match compatible with a class-number-one CM reduction. The saved record has two qualifications: ten prime-level rows are marked unconverged, and six shed cells have more than one matching supersingular $j$-value. Different CM discriminants can also reduce to the same $j$-value. The three level-167 identifications in the table are unambiguous in that record, but the larger scan does not establish unique CM labels or converged endpoints everywhere. Nor does shedding follow discriminant order: at level 349, for example, a $-28$ reduction is shed while a $-8$ reduction remains. This is evidence for a pattern to explain, not a classification theorem for every level. **[C for the saved scan and its limitations]**

### From a nodal set to a boundary action

Both elliptic invariants are real for real $x$, so their moduli can be represented on the reflection walls of the billiard. The quotient traverses more of that boundary than the full physical time-torus family. Hartnoll's odd Maass modes obey Dirichlet conditions on those walls and hence vanish at these moduli points. On the fixed Brandt graph, the golden eigenvectors vanish on all four CM vertices in the table, whereas the stationary mode does not. **[T for the Maass boundary condition; C for the finite support]**

The new result in §4 goes beyond this nodal comparison: for the specified three-vertex cut, the complete golden Gaussian covariance agrees under cutting, pinning and integration. The complementary local covariances differ. This provides a definite finite boundary calculation to compare with a continuum theory, but it does not identify the finite golden projector with Hartnoll's odd Maass sector.

Your free-boundary condition is different again. Varying the coframe gives vanishing pulled-back canonical momentum, with gravitational form $K^i{}_j\mu_t\to0$. Blacker–Hartnoll's banner instead retains data at the future and past singularities as arguments of an on-shell action; a derivative such as

$$
\pi^{(0)F}=\frac{\partial S_{\mathrm{banner}}}{\partial\phi^{(0)F}}
$$

is its response to that boundary data. This suggests a variational connection: a fixed-data action supplies a momentum, while free variation of the corresponding boundary data asks for stationarity. To make that connection, we would need to match the variables, actions and admissible variations in the two constructions. Only then could one be interpreted as the free-boundary version of the other. **[I, open for a common formulation]**

On the graph, notebook 96 records decay of $\kappa(e)w(e)$ on the edges removed by its flow. Here $\kappa(e)$ is Ollivier edge curvature, not spatial curvature or continuum extrinsic curvature. Calling that product a discrete canonical-momentum density requires an action-derived dictionary. Its decay alone does not derive your gravitational boundary condition. The question I would put to you is whether such a dictionary can be made precise, with the distinction between prescribed values, integration and free variation kept intact.

The tetrahedral sheet makes this question less abstract: §6 supplies a candidate geometry and a finite map of face states, while §4 supplies the covariance to be matched. A common action would have to identify the face fields, the cosmological coframe and their boundary variations. The material height used to flatten a tetrahedron is not yet proper time, conformal time or a black-mirror radial coordinate. The diagnostic in §6 shows why that distinction matters. **[I, open]**

### What the corners explain about the digit constraints

The two corners give a concrete character decomposition of the coupling constraints in §10. Their stabilizers generate
$SL_2(\mathbb Z)=\mathbb Z_4*_{\mathbb Z_2}\mathbb Z_6$, whose abelianisation is $\mathbb Z/12$.
Writing $\chi_m(k)=e^{2\pi i mk/12}$, four real value rows of the eight-digit constraint matrix are
$\chi_0,\chi_6,\operatorname{Re}\chi_3,\operatorname{Im}\chi_3$: evaluations of the digit polynomial at fourth roots of unity. Two further independent rows are residue-class projectors modulo three, assembled from $\chi_0,\chi_4,\chi_8$; the final two are derivative moments at $1$ and $-1$.

This is why the rows separate into square- and hexagonal-corner data. The order-four characters kill the other corner's order-three subgroup, while the order-three characters kill the square stabilizer. The two value systems share the constant character: four plus three gives six independent value channels, and the two moments complete the eight constraints. Notebook 172 reconstructs the rows and verifies $\det A=-768$ and their product with the digit vector exactly. Applying the multiplier $i^k$ twice also gives the parity multiplier $(-1)^k$. **[T, C]**

That explains how the chosen rows are organised, not why these eight constraints or their right-hand integers should be physically selected. In particular, the two derivative moments are additional to the corner-value evaluations. Reading the two groups of rows as time and colour data remains a physical identification. The character algebra does not require the full time-torus family to reach both corners. **[I, open for the physical selection]**

### Two tests of the banner comparison

The banner's phase matrix has eigenvalues $2\cos\Theta$ and $2i\sin\Theta$. The identities
$2\cos(2\pi/5)=1/\varphi$ and $2\cos(4\pi/5)=-\varphi$ pick out the golden values at **two different phases**. Neither matrix has the golden pair as its spectrum: its other eigenvalue is imaginary. A two-frequency construction might give something worth comparing, but these identities alone do not give an intertwining map. **[T; I, open for the map]**

I also checked the proposed classicality at integer scaling dimension rather than substituting an integer into the leading noninteger asymptotic. Keeping the finite digamma terms of Blacker–Hartnoll's near-singularity coefficients, at $\Delta=2$, $k=0$, $L=z_{\mathcal H}=1$ and fixed $\omega>0$, define
$$
\tau=\log(z_F/z_{\mathcal H}),\qquad
A=\tau-\gamma_E-\operatorname{Re}\psi(1+i\omega/2).
$$
For sufficiently large $\tau$, $A>0$, and a packet with initial width parameter $\delta>0$ has
$$
\operatorname{Re}\chi=\frac{\delta^2}{4A^2+\delta^4},
\qquad
\operatorname{Var}(\operatorname{Re}Z)
=\frac{A^2}{\delta^2}+\frac{\delta^2}{4}.
$$
The packet spreads; it does not become a delta function. The leading phase freezes on this frequency-sign branch, but the finite correction matters when the Gaussian denominator is inverted. Notebook 172 checks the reduction algebraically and reconstructs it from the Gamma products at three depths. This is a controlled near-singularity calculation with equal past/future cutoffs, not a full finite-radius evolution. **[C]**

The integer-dimension test therefore leaves a spreading packet, not the proposed classical state or a reduction of the banner to our finite walk sum. Comparing this AdS scalar's $\Delta$ with the scaling dimension of your four-derivative cosmological field would require a separate field identification. Questions 21 and 26 retain these open points alongside the independently checked momentum-polynomial comparisons.

### A spectral connection without identifying the states

There is one further result worth carrying forward to §9. Hartnoll's local Hecke statistics and the large-level cuspidal Brandt spectra approach the same tree spectral measure. Notebook 84 compares the normalized place-two eigenvalues at levels $1009$, $2003$, $4001$ and $8011$ with that measure; the recorded Kolmogorov–Smirnov distances decrease from approximately $0.042$ to $0.012$. This gives a concrete route from a finite determinant to the averaged gas, rather than only a shared picture of a modular domain. **[C for the finite comparisons]**

It still does not identify individual states. Hartnoll's weight-zero Maass forms and the Brandt module's weight-two holomorphic forms have different archimedean representations; the cover does not convert one into the other. Nor can their parity labels simply be equated: notebook 107 exhibits independent reflection and Fricke signs at nontrivial level. The common limiting measure is not a mode-by-mode spectral correspondence.

The flows also differ. Hartnoll's RG couples spatial points away from a decoupled conformal-quantum-mechanics limit. The graph flow changes edge weights and, at 167, separates three cells while leaving the twelve-cell core coupled. No scale map has been supplied that turns its flow parameter into his RG scale.

The proposal I would ask you to examine is therefore partial decoupling with specified boundary observables. The elliptic quotient identifies the CM data, and the covariance calculation identifies the finite observables that ignore the cut. A common variational formulation would have to explain why those are the appropriate data at the bang; the calculations here do not yet reproduce BKL dynamics or reconcile the two cosmologies.

The remaining cosmological question can now be put more directly: **could a finite floor be a selected physical boundary, rather than a regular interior turning point?** The calculation in §6 shows that the gravitational momentum condition itself permits an isotropic finite floor. The seven negative metric directions motivate the proposed source, but do not derive its negative stiff stress or its magnitude. A physical floor would also need a selected matter source and boundary data, and a reason spacetime ends there rather than continuing through a regular turning point.

*Sources and receipts: [Boyle–Turok (2021a)](#ref-boyleturok2021a), equations (3), (5)–(7) and the period discussion; [Hartnoll–Yang](#ref-hartnoll2025)'s billiard and local Hecke measure; [Blacker–Hartnoll](#ref-blacker2026)'s singular-boundary action. Canonical thesis: Chapter 4's modular-curve comparison and Chapter 11's golden boundary covariance. Notebooks 02–03, 80–86, 89, 96, 107, 123–134, [170](notebooks/170_boundary_correlator_comparison.md) and [171](notebooks/171_scale_factor_torus_and_quotient.md). Notebook 171 corrects the full-torus interpretation of the earlier quotient calculations. [Notebook 172](notebooks/172_boundary_floor_banner_audit.md) checks the finite floor, corrects the integer-dimension banner limit, and reconstructs the corner rows of notebooks 98–101. Original §§4 and 4c retain the longer record, including the trace-formula, corner-character and banner-phase proposals; those proposed identifications are not assumed here.*

## 6. Gravity, the bounce and the sheet

Three questions organize this section. First, does the effective bounce satisfy a boundary condition? Second, can the finite mode energy drive a specified change of geometry? Third, can the resulting sheet and phase variables enter a consistent spacetime action? The calculations address parts of each question; the links between them must be kept explicit.

### From a proposed floor to a boundary test

The contrast I want to explore is with your continuation through $a=0$: could collapse instead reach a nonzero minimum? Your 2021 radiation–vacuum analysis already contains a positive-curvature branch that contracts to a finite minimum and re-expands. The question is therefore not whether your equations ever permit a bounce. It is whether a **flat** finite-floor model can have a microscopic source and a selected free boundary, rather than merely an ordinary turning point.

The proposal starts from the spectral split. The seven negative eigenvalues give factors $1/(1+u|\lambda|)$ with no positive-$u$ pole, whereas the positive sector has poles, beginning with the constant mode at $u=1/3$. This motivated reading the negative sector as a resistance to collapse. The pole distinction is exact; a repulsive stress tensor does not follow from it. **[T for the factors; I for the cosmology]**

In the cosmological formulas below, $H=\dot a/a$ is the Hubble rate in proper time, not the finite Laplacian of §§2–4; $G$ is Newton's constant, not the reversibility metric. The constants $M$ and $S$ are the comoving dust and negative-stiff coefficients, not a black-hole mass and the symmetrized Brandt matrix. With those local conventions, write the thesis's effective model as
$$
H^2=C\left(\frac{M}{a^3}-\frac{S}{a^6}\right),
\qquad C=\frac{8\pi G}{3},\qquad M,S>0.
$$
The substitution $V=a^3$ makes the solution particularly simple:
$$
V(t)=\frac{S}{M}+\frac94CMt^2,\qquad
a_{\min}^3=\frac{S}{M},\qquad
\dot H(0)=\frac{3CM^2}{2S}>0.
$$
Notebook 172 verifies both the Friedmann constraint and the acceleration equation. This is a genuine smooth minimum in the effective model, not just a zero of $H^2$. **[C, conditional on the source model]**

It also answers the local gravitational boundary question. Your coframe condition is
$(K^i{}_j-K\delta^i{}_j)\bar\mu\to0$, equivalently $K^i{}_j\bar\mu\to0$.
In regular FLRW, $K^i{}_j=H\delta^i{}_j$ and $\bar\mu=a^3\operatorname{Vol}_\gamma$, so at finite $a$ it requires $H=0$. Here
$$
Ha^3=\frac32CMt\longrightarrow0.
$$
Restricting the effective solution to either half therefore gives vanishing gravitational boundary momentum at the floor. Its full continuation is even and smooth, not your odd scale-factor continuation through zero. **[T for the boundary substitution; C for this solution]**

Radiation and positive vacuum energy do not remove this conditional mechanism. For
$H^2=C(M/a^3+R_r/a^4-S/a^6)+\Lambda/3$, with $M,R_r,\Lambda\geq0$ and at least one positive, the floor obeys
$$
Ma_{\min}^3+R_ra_{\min}^2+\frac{\Lambda}{3C}a_{\min}^6=S.
$$
The left side increases strictly from zero to infinity, giving one positive root; at it,
$\dot H_{\min}=3CM/(2a_{\min}^3)+CR_r/a_{\min}^4+\Lambda>0$.
Without the negative source, the corresponding flat positive-density model has no such root. **[T within the effective model; C for the symbolic checks]**

There are still two physical steps. First, the source coefficient $S$ must be derived. For the dust solution,
$R(0)=24\pi GM^2/S$: finite for fixed coefficients, but arbitrarily large as $S$ decreases.
Deligne's bound controls the finite operator's dimensionless spectrum; it does not, by itself, bound this dimensional curvature. The thesis's Planck-scale lattice identification supplies a proposed physical scale. Matching the dynamical floor to it still requires the ratio $S/M$ in a specified normalization of $a$.

Second, vanishing gravitational momentum is not the full variational problem. Your matter action has separate boundary terms and prescribed matter data. An Einstein–Cartan or four-derivative completion needs its own boundary calculation. Even the gravitational test becomes stronger with anisotropy: local data $K^i{}_j=\operatorname{diag}(s,-s,0)$ have zero mean expansion but fail the boundary condition for $s\ne0$. Stability and shear therefore cannot be inferred from the isotropic bounce, or from your singular-FLRW perturbation theorem.

The seven negative directions also motivate the ghost-sector comparison of §2. There is an exact arithmetic operation behind that suggestion: golden conjugation sends $1/\varphi$ to $-\varphi$. It exchanges those two golden modes, not the entire eight- and seven-dimensional sectors, and is not yet a dynamical sheet exchange. **[T for conjugation; I for the physical role]**

An explicit spin-fluid model lets us examine both the source coefficient and the effect of shear. In natural units $\hbar=c=1$, with dimensionless $a$, the unpolarized ECKS spin-fluid law in [Popławski](#ref-poplawski2010) gives

$$
\rho_{\rm spin}=p_{\rm spin}=-\frac{S_{\rm ECKS}}{a^6},
\qquad
S_{\rm ECKS}=\frac{\kappa_{\rm EC}n_0^2}{32},
\qquad \kappa_{\rm EC}=8\pi G,
$$

where $n_0$ is the conserved comoving fermion number density. This explains what a proposed microscopic source would have to determine. It does not determine $n_0$ from the seven negative-norm modes, and the spin interaction must not be replaced by an independent negative-energy fluid without justification.

For Bianchi I with no anisotropic stress, use $\sigma^2=\tfrac12\sigma^i{}_j\sigma^j{}_i=\Sigma^2/a^6$. The shear contribution changes the effective coefficient to

$$
S_{\rm eff}=S-\frac{\Sigma^2}{3C},\qquad C=\frac{8\pi G}{3}.
$$

The mean-volume bounce survives when $S_{\rm eff}>0$. Nevertheless, the finite-volume boundary momentum is proportional to $a^3(\sigma^i{}_j-2H\delta^i{}_j)$, so it vanishes only when both the expansion and shear vanish. A small anisotropy can therefore preserve the bounce while invalidating the proposed free boundary. Since both competing terms scale as $a^{-6}$, this model does not dynamically drive their ratio toward isotropy.

Matter variation supplies another restriction. For a wrong-sign scalar surrogate with $a^3\dot\chi=q_\chi$, completely free boundary variation forces $q_\chi=0$ and removes its negative stiff source. Fixing matter data can retain a source, but does not select its value or rule out continuation through the slice. The microscopic Einstein-Cartan/Dirac action needs its own spinor and connection boundary treatment; the scalar test is a diagnostic, not a substitute for it.

**Can a justified matter boundary action select nonzero spin density and the shear-free slice, rather than merely permit an isotropic cut through a smooth bounce?** That is the more specific form of question 18. The [matter-and-shear receipt](notebooks/finite_floor_free_boundary_scalar_shear_diagnostic.md) records 21 passing symbolic checks, conditional on the stated source and averaged dynamics. Neither nonlinear stability nor the selection of a physical endpoint is established.

To see what the finite model actually supplies beyond that proposal, two processes must now be separated: diffusion of a probability distribution on a fixed graph, and evolution of the graph's edge weights. Their entropy laws and rates address ordering and decoupling, not yet the cosmological turnaround.

### Entropy on the walk

For the reversible walk, let $p_i=\pi_i f_i$, with $\sum_i\pi_i f_i=1$, and use the generator $P-I$. The quantity checked in the entropy calculation is the reverse relative entropy,

$$
R(f)=D(\pi\Vert p)=-\sum_i\pi_i\log f_i.
$$

For positive densities, its dissipation identity is

$$
\frac{dR}{dt}
=
-\frac12\sum_{i,j}c_{ij}
\frac{(f_i-f_j)^2}{f_if_j},
\qquad
c_{ij}=\pi_iP_{ij}=c_{ji}.
$$

This supplies an exact arrow for that functional under the fixed reversible walk. It is different from proving monotonicity of every heat-kernel entropy, or identifying one of them with gravitational entropy. **[T]**

The separate Ni-type quantity $W(t)=tI(t)+N(t)$ was tested numerically in the notebooks. Its reported monotonicity is a computation. The general curvature hypothesis that would support the usual graph theorem is not available here. **[C, open]**

### Geometry and heat have different rates

The early flow calculation gave a bridge-decay rate near $0.655$, compared with the original heat-kernel gap near $0.1202$. In the later calculation that recomputes curvature at every step, the asymptotic bridge rate is instead about $0.218$. The ratio is then about $1.8$, rather than $5.4$. The geometry still separates faster in this comparison, but the numerical distinction matters. **[C]**

The physical picture is that the geometry isolates some excitations before a fixed-background heat process would equilibrate them. That is the proposed confinement interpretation. A coupled evolution of geometry and matter would be needed to establish it dynamically. **[I, open]**

I use the comparison with Friedan's Ricci-flow picture as motivation for calling the endpoint infrared. I have not independently attached a physical energy scale to the graph-flow parameter. It should therefore not be equated directly with the scale in your Wetterich flow, or with Hartnoll's coupling of spatial points.

### A gravitational scale is not yet a gravitational equation

There is, however, a scale already in the thesis that a coupled flow should confront. The proposed electron depth $n_e=107$ gives the dimensionless gravitational coupling

$$
\alpha_G\equiv\frac{Gm_e^2}{\hbar c}
=\frac{25}{27}\varphi^{-214},
\qquad
m_{\rm Pl}=m_e\varphi^{107}\sqrt{\frac{27}{25}}.
$$

These are two forms of one proposed relation, not independent predictions. The framework value $\alpha_G=1.7507382933\times10^{-45}$ lies about $0.061\%$ below the comparison value used in the gravity receipt. The depth and prefactor are selected framework inputs, so this is a numerical postdiction, not a derivation of Newton's constant from the microscopic dynamics. **[C, conditional on those inputs]**

The factor of two has an arithmetic explanation worth keeping separate from a physical double copy. In the two-place height developed in §9, each embedding is squared:
$\hat h(\varphi^nP)=h_1\varphi^{2n}+h_2\varphi^{-2n}$.
Under the proposed identification of mass squared with the matter-place component, comparing rungs $0$ and $107$ cancels $h_1$ and gives $\varphi^{-214}$. The prefactor then shifts the framework Planck rung by $\tfrac12\log_\varphi(27/25)\simeq0.080$, not by half a rung. Squaring a mass ratio explains this exponent; it does not establish an amplitude-level double-copy identity. **[T for the algebra; I for the mass-height identification]**

For comparison with the electromagnetic coupling, the dimensionless ratio is $\alpha_G/\alpha=(25/27)\alpha^{-1}\varphi^{-214}$. This replaces the older shear/compression expression $G/\alpha=137\varphi^{-214}$, which omitted the normalization of $G$ and the factor $25/27$; omitting that factor makes the estimate about $7.97\%$ larger. The fine-structure target in §§8–10 remains **2018 CODATA**; the gravity receipt records its comparison constants separately.

The next calculation restricts how that scale can be connected to geometry. For the fifteen-dimensional $B_2(167)$ and $B_7(167)$ operators, the characteristic and minimal polynomials coincide and have distinct irreducible factors of degrees $1,1,1,12$ over $K=\mathbb Q(\sqrt5)$. An invariant $K$-subspace must be a sum of those simple components, so its dimension belongs to

$$
\{0,1,2,3,12,13,14,15\}.
$$

There is consequently no invariant eight- or four-dimensional carrier, nor a Hecke-equivariant quotient of either dimension, **over that field for those undeformed operators**. The real positive eight-dimensional spectral sector still exists; it is not such a $K$-defined submodule. This does not invalidate the separate $E_8$ projection geometry in §7. It rules out one proposed way to connect that geometry to the finite operator. Multiplying the fixed operator by a nonzero golden scale factor cannot repair the missing invariant subspace. **[T for the module argument; C for the exact factorizations]**

A changing geometry remains a possible route. The two finite output channels transported by $B_7$ give a normalized matrix $T_{\rm ch}^{(7)}=C_7C_7^T$ that is positive semidefinite, has rank two and trace one. Here $q=7$ denotes the Hecke index, not a spacetime dimension; its designation as a gravitational channel is still an identification. Moreover, the tested channel diagonal does **not** satisfy the proposed affine local scalar relation with the graph curvature. A positive channel covariance is therefore useful source data, but not already a physical stress tensor. **[C; I for the gravitational interpretation]**

One candidate couples these data to the evolving edge weights with strength $\gamma_G(n)=(25/27)\varphi^{-2n}$. An explicit vertex-to-edge source prescription has now been tested in a normalized Ricci flow. Its physical energy normalization and the relation between depth $n$ and flow time remain undetermined. A complementary local calculation supplies a more direct mechanism: the quadratic load of an internal mode couples to the volume of an embedded matter tetrahedron. I will separate that local constitutive law from the global flow test before returning to the sheet.

### From internal energy to tetrahedral compression

The proposed source is an excitation's energy, not its linear amplitude escaping into space. In receipt 184's vertex ordering, put

$$
d_1=e_4-e_6,\qquad d_2=e_7-e_8,\qquad
\psi_\lambda=d_1-\lambda d_2,
\qquad \lambda\in\{\varphi^{-1},-\varphi\}.
$$

These are golden eigenmodes of $B_2(167)$. If $P_{\rm out}$ projects away from their four supporting coordinates, their linear and quadratic outputs differ:

$$
P_{\rm out}B_2\psi_\lambda=0,
\qquad
P_{\rm out}B_2(\psi_\lambda\odot\psi_\lambda)
=2\left(e_3+e_5+\lambda^2e_{13}\right).
$$

The mode is linearly trapped, but its sign-even density has a positive output. Identifying $e_3+e_5$ with shear and $e_{13}$ with compression gives a ratio $\lambda^2$ between their coefficients in this chosen channel basis. The negative golden branch therefore has the larger compression coefficient, with ratio $\varphi^2$. This is not yet a ratio of physically normalized energies or fluxes: the shear basis vector has two nonzero coordinates, while the compression vector has one. The identity shows how a quadratic load could source a larger geometric carrier without the golden plane itself being that carrier. The shear/gravity assignments remain the physical interpretation. **[T, C; I for the channel assignments]**

The edge calculation gives a local consistency test. For $\lambda=-\varphi$, the normalized Dirichlet load is largest on the $(7,8)$ edge, where it equals $1+\sqrt5/5$. Both the fixed-total-weight load prescription and the independently computed Ricci flow shrink that edge: their initial logarithmic tangents are respectively $-(33+7\sqrt5)/40$ and $-29/60$. Their agreement is in the selected edge and direction, not the full vector field; the identity mobility does not map all loads to the Ricci tangent. **[C]**

The geometry then supplies a definite compression coordinate. Inside the twelve-point jitterbug, choose the centre and three continuously labelled vertices

$$
o=(0,0,0),\qquad
r_1(t)=(1,t,0),\quad r_2(t)=(t,0,1),\quad r_3(t)=(0,1,t).
$$

Here $t$ is a geometric parameter, not time. The full cell is the set of cyclic permutations of $(\pm1,\pm t,0)$, with independent signs: on the branch $1\ge t\ge0$ its named stages are the cuboctahedron at $t=1$, the icosahedron at $t=\varphi^{-1}$ and the octahedron at $t=0$, where the twelve labelled vertices coincide pairwise. The four selected sites track an internal tetrahedron, not the whole cell. At $t=1$ that tetrahedron is regular. Its three radial edges, three face edges and volume obey

$$
R^2(t)=1+t^2,\qquad F^2(t)=2(t^2-t+1),\qquad
F^2-R^2=(t-1)^2,\qquad V_T(t)=\frac{1+t^3}{6}.
$$

For $t=1-\epsilon$, all six squared edge lengths decrease by $2\epsilon$ at first order; their splitting begins only at order $\epsilon^2$. The embedded matter unit therefore compresses isotropically to first order, although the full moving cell is not itself a tetrahedron. The same identities hold for all eight triangular-face choices. **[T, C]**

These are the thesis's unrescaled coordinates. Their triangular-face edges change length, so this pressure coordinate should not be confused with a fixed-length-strut model of Fuller's jitterbug. Multiplying every coordinate by $(t^2-t+1)^{-1/2}$ would keep those edges at length $\sqrt2$, but would also change the volume function used in the following pressure law. Figure 4 follows the selected tetrahedron and distinguishes its signed-coordinate continuation from rigid-face unfolding and the independent height model.

The edge pairing suggests a more specific connection to the spectrum in §2. At $t=0$, the 24 labelled cuboctahedral edges occupy twelve distinct octahedral edges, with two labels on each. For scalar, unoriented edge amplitudes, order the coordinates by these pairs and define the pair-sum map $P_E:\mathbb R^{24}\to\mathbb R^{12}$ by $(P_Ea)_j=a_{j,+}+a_{j,-}$. It has rank twelve and a twelve-dimensional kernel, spanned by the differences $e_{j,+}-e_{j,-}$. The signs here label the two coincident edges, not electric charges or the metric signature. Thus the merged-edge description loses twelve relative combinations, although the underlying labelled degrees of freedom have not thereby been physically removed. This count follows directly from $P_E=(I_{12}\ I_{12})$. **[T for the linear map; C for the coordinate pairing]**

My proposed identification is $\ker P_E\leftrightarrow V_{12}$, where $V_{12}$ is the degree-twelve Brandt sector, leaving the golden pair and constant mode as the distinguished $2+1$ of $15=12+3$. The three are not three Goldstone modes: $H=3I-B$ has only one zero mode, while the golden pair has nonzero eigenvalues and the separate Gaussian boundary protection discussed in §4. Calling the twelve relative combinations unprotected is therefore a hypothesis about their dynamics, not a consequence of counting edges. The test is to derive an edge evolution operator from the cell action, establish whether it preserves $\ker P_E$, and find an invertible map $T:\ker P_E\to V_{12}$ intertwining that evolution with $H|_{V_{12}}$, with the physical rate normalization fixed. Choosing an edge operator by pulling back $H$ through an arbitrary basis map would merely build in the desired answer. The calculation must also determine which collective phase symmetry survives the pairing. **[I, open]**

To turn the load into motion, the report makes its constitutive assumption explicit: a positive pressure $p_\psi=2g\lambda^2$ couples to this volume. With positive mobility $\mathcal M(t)$ and evolution parameter $\tau$,

$$
\mathcal F_{\rm int}=p_\psi V_T(t),\qquad
\frac{dt}{d\tau}=-\mathcal M(t)\frac{d\mathcal F_{\rm int}}{dt}
=-\mathcal M(t)g\lambda^2t^2,\qquad g>0.
$$

Positive load selects contraction. At the same initial geometry and mobility, the negative golden branch contracts $\varphi^4$ times faster than its conjugate. Thus the local chain is explicit: trapped amplitude, nonzero quadratic load, pressure–volume coupling, then tetrahedral compression. The coupling and mobility are assumed material data, not derived microscopic constants. **[C, conditional on the constitutive law; I for its gravitational role]**

There is an important endpoint: $V_T(0)=1/6$, not zero. The displayed $t:1\to0$ branch does not flatten the internal tetrahedron into a sheet. That is a statement about this coordinate branch, not a prohibition on Fuller's further motion: his articulated construction continues from the octahedron to a tetrahedron through an additional fold, then admits an inside-out return ([*Synergetics*, §460.04–05](https://rwgrayprojects.com/synergetics/s04/p6000.html)). That folded whole assembly is distinct from the centre-plus-face tetrahedron tracked here. The height variable introduced below supplies a separate sheet candidate, not a simulation of Fuller's additional fold or a dynamically selected continuation of $t$.

The thesis also supplies a sheet within the **signed continuation of the same labelled coordinates**: at $t=-1$, the three vectors become $(1,-1,0)$, $(-1,0,1)$ and $(0,1,-1)$. They sum to zero, lie in $x+y+z=0$, and have Gram spectrum $(0,3,3)$. Together with their negatives they give the six-root $A_2$ configuration. This is an explicit planar matter geometry without introducing the separate height variable. The full unlabelled cell nevertheless returns to the three-dimensional cuboctahedral point set. Moreover, for constant positive mobility the pressure law gives $t(\tau)=1/(1+\mathcal M g\lambda^2\tau)$: it approaches zero but never crosses to the signed branch. Selecting that continuation and removing the surviving out-of-plane bulk response require an additional dynamical rule. **[C for the geometry and conditional flow; I, open for the spacetime transition]** [Endpoint and sheet audit](../../04_substrate/sage/spacetime_endpoint_rank_and_shear_audit.md)

There is a separate meaning of **unfolding** in the earlier thesis work: opening rigid simplex faces into a net through reflection and hinge constructions. Receipt 39 develops that comparison under the heading “folding is the lift, unfolding is the compression.” Figure 4 makes the elementary tetrahedral case explicit: cut the three edges meeting the fourth vertex, keep the opposite face fixed, and hinge the other three faces outward into a four-triangle net. This preserves face shapes and edge lengths, unlike either coordinate deformation. It illustrates the geometric operation behind the comparison; identifying the necessary cuts with a physical change in cell connections, and the net with a spacetime sheet, remains a further step. **[C for the illustrated geometry; I for the physical reading]** [Earlier unfolding receipt](../../experiments/sage/ch13_engagements/39_folding_is_the_lift_unfolding_is_compression.sage)

### What the sourced flow actually tests

Chapter 11 receipt 183 tests the complementary global step: it lifts the $q=7$ channel covariance to edges and evolves a positive, normalized Ricci flow. Recomputing the degree matrix from the evolving weights preserves

$$
L(\mathcal W)=D(\mathcal W)-\mathcal W,
\qquad L(\mathcal W)\mathbf1=0.
$$

The recorded zero-mode residual stays below $10^{-12}$. At the proposed physical strength $\alpha_G$, however, the sourced run is bitwise identical to the unsourced run in the calculation's double-precision, order-one normalization. The effect is below its numerical resolution; this exposes the missing conversion to physical flow time and stiffness, rather than establishing that gravity vanishes. **[C]**

Rescaled sources do change the geometry. In the recorded scan, the first source strength whose final Cheeger proxy falls below $10^{-8}$ is one. Stronger loading produces effective fragmentation and a lower heat spectral-dimension peak. Every initially positive edge nevertheless remains positive at finite steps under the exponential update. These are threshold-dependent transport diagnostics, not an exact topology change, a relativistic horizon, or a proof that physical space has become one-dimensional. The report retains the scan and its sixteen checks. **[C, conditional on the source prescription]**

### Light propagation, horizons and loss of the spatial phase

The distinction between the source and its carrier also clarifies the proposed role of light. Golden depth sets the coupling scale; the two-dimensional golden plane does not contain the whole geometry. Even the real positive eight-dimensional sector uses six directions from the degree-twelve component, alongside the constant and positive golden modes. The candidate compression geometry must therefore involve more than the golden pair.

For light, the exact finite statement is the constant-mode identity above. The proposed extension is a propagating gapless band with local long-wavelength dispersion

$$
\omega^2(x,k)=C^{ij}(\mathcal W(x))k_i k_j+O(|k|^4).
$$

If a spatially coupled model yields this dispersion, deformation can change its optical tensor $C^{ij}$ without adding a constant mass term. In the ray approximation, $\dot k_i=-\partial\omega/\partial x^i$: an inhomogeneous optical tensor can bend a ray while the band remains gapless. This is the report's proposed sense in which the photon rides a Ward/Goldstone channel. The isolated fifteen-state zero mode does not itself supply momentum, a propagating band, electromagnetic polarizations or a Lorentzian metric. Those require the spatial field construction. **[I, conditional on the band description]**

A horizon and a failed spatial phase are then different questions. A regular horizon need not destroy local geometry; exterior freeze-out concerns the lapse or outward causal transport, not a local cessation of physics. Terminal rank loss would instead mark a breakdown of the effective spatial or spacetime metric, if the sourced dynamics reaches it. Vanishing conductance in an undirected graph disconnects regions in both directions and cannot by itself represent a horizon that is locally crossable inward. A causal transfer operator and a derived lapse are still needed.

The possible sequence is therefore compression, altered light propagation, a causal trapping threshold, and only then a possible terminal degeneration, surgery or bounce. The existing calculation does not select among those endpoints. This is why the sheet is worth comparing with your boundary constructions: it supplies a candidate lower-dimensional continuation, but its material rank loss must still be related to spacetime geometry and boundary dynamics. **[I, open]**

### The black mirror at extremality

The substrate picture uses extremal rotating cells. Your black-mirror construction motivates a question at the point where the two horizon roots coincide: what becomes of the gluing in that limit?

The next deformation starts from the regular matter tetrahedron, formed by three cuboctahedral face vertices and the cell centre. Introduce an independent height coordinate $s$ that moves the centre normally toward the triangular face, rather than continuing the jitterbug parameter $t$. At $s=1$ the four sites form the regular tetrahedron; at $s=0$ all four sites are coplanar and the configuration has rank two. Six times its oriented three-dimensional volume is exactly

$$
6\mathcal V(s)=-2s.
$$

Extending through zero produces the reflected tetrahedron on the other side. Reflection in the face sends $s\mapsto-s$. The signed height and oriented volume are odd with simple zeros, whereas every squared edge length and the Gram metric are even. One radius-like edge variable satisfies

$$
\ell_c^2(s)-\ell_c^2(0)=\frac43s^2.
$$

This has the same local parity pattern as your black-mirror coordinate: an odd coframe/lapse direction across the mirror and an even radius of the form $r-r_+\propto\sigma^2$. The two tetrahedral packings are finite analogues of the two mirror exteriors, and the rank-two triangular packing is their shared local sheet. The cuboctahedron's eight triangular faces form four antipodal pairs, so $(s,F)\mapsto(-s,-F)$ is a fixed-point-free involution on face states, paralleling the sheet exchange combined with the angular antipode. **[C; I for the black-mirror identification]**

![Three distinct constructions: rigid-face unfolding into a tetrahedral net, the original labelled coordinates continued to a planar matter configuration, and independent fixed-face height flattening.](figures/figure_03_compression_and_sheet.png)

*Figure 4. Unfolding and flattening are distinct geometric operations. A: the regular centre-plus-face tetrahedron opens into a four-triangle net. The teal base stays fixed; each ochre face rotates rigidly about a base edge. Cutting the three apex edges gives three copies of the original apex. The halfway view uses half the required hinge angle; this is a geometric parameter, not a calculated time evolution. The net has nonoverlapping face interiors and unchanged edge lengths. B: the original labelled tetrahedron follows $t=1,0,-1$, with internal volume $|1+t^3|/6$. The final triangle and origin are coplanar; adjoining the negatives of its three radius vectors gives the six-root $A_2$ geometry. The dashed arrow marks a continuation not reached by the current pressure flow; the surrounding full cell remains three-dimensional. C: independently, the $t=1$ face is held fixed while the fourth vertex moves into its plane, giving $V(s)=|s|/3$. Its connecting edges change length. All nine views use the same projection and scale. None establishes a bulk spacetime collapse. Panel A is a tetrahedral net construction, not a simulation of Fuller's further whole-cell fold.*

There is also a possible extremality criterion. For Kerr--Newman,

$$
\Xi=M^2-a^2-Q^2,
$$

where these are four-dimensional Kerr--Newman parameters in geometric units, with $a=J/M$, not the FLRW scale factor. The initial two-well model makes the tetrahedron and sheet exchange energetic preference at $\Xi=0$. The phase-and-height completion below makes that proposal more explicit: its sheet-normal stiffness vanishes at the same threshold under a specified load coupling. Transferring this four-dimensional criterion to the proposed eight-dimensional Myers–Perry constituents is itself an identification. The coupling still needs a microscopic derivation, and the local triangular sheets must be related to a globally glued horizon. The sign of a Hessian also depends on which configuration and mode are being varied; the sheet Hessian below is not interchangeable with the earlier tetrahedral breaking-mode Hessian. **[T for the Kerr--Newman discriminant; C for the finite models; I for their physical matching]**

This may address the limiting question rather than reproduce a result already in your paper. As I understand it, the stationary charged rotating black-mirror construction assumes sub-extremality, while its near-horizon coordinate uses $\Delta_r'(r_+)$. At extremality $\Delta_r'(r_+)=0$, so that parametrisation itself degenerates. Could the loss of one packing-normal direction provide a microscopic completion of the extremal gluing, with the reflected tetrahedron replacing an interior? Receipts 184--186 verify the tetrahedral compression, rank-two sheet, parity and antipodal pairing exactly; the null metric and boundary action remain open.

### From face parity to a phase model

To connect this geometry to the finite states, let $A$ exchange the four antipodal pairs of triangular faces and let $W=B_{167}$ be the Brandt sheet involution. Their even/odd multiplicities are $(4,4)$ and $(13,2)$. Therefore any map satisfying $W\mathcal I=\mathcal I A$ has rank at most six and must kill at least two face-odd combinations. An injective identification of all eight face states with Brandt states is impossible. The bound is attained by an explicit rational map. It can be chosen to send the uniform face state to the Brandt photon, preserving $(3I-B_2)\mathbf1=0$, and to send the surviving two-dimensional odd quotient isomorphically onto the golden sector with characteristic polynomial $x^2+x-1$. **[T, C]**

This turns the proposed dimensional reduction into a concrete projection: four geometric antipode-odd face modes reduce to two golden sheet-odd channels. Parity alone does not choose which two combinations are removed. The packing construction below supplies a definite quotient once the $[111]$ axis is specified. The remaining physical question is what selects that axis and realizes the resulting finite map in the field dynamics—not whether an equivariant map exists. **[C for the finite quotient; I, open for its physical selection]**

Receipt 198 sharpens this conditional alignment. The selected transverse coefficient vectors $(1,-1,0)$ and $(0,1,-1)$ have cross product $(1,1,1)$, the normal of the chosen compressed face. The equal-spin channel vector $(j,j,j)$ occupies the same symmetric line in its three-channel coordinate space. These are exact compatibility statements once the face, quotient and channel-to-space interpretation are specified; they do not independently select a spatial axis or the future direction. The receipt also checks a permutation-invariant transverse energy with that line as its kernel, while explicitly leaving its microscopic coupling open.

The packing calculation supplies a candidate selection, but arithmetic level, lattice rank,
graph degree, vertex count and spatial rank must not be conflated:

| object | exact meaning | geometry |
|---|---|---|
| $167$ | arithmetic level of $B_2(167)$ | fifteen-state lattice; not one polyhedron |
| $E_8$ | parent lattice | rank $8$, 240 roots |
| icosahedron | golden/pentagonal phase | twelve vertices, degree $5$, spatial rank $3$; $t=\varphi$ or the similar $t=\varphi^{-1}$ form |
| cuboctahedron | FCC balanced saddle | twelve vertices, degree $4$, spatial rank $3$; $t=1$ |
| octahedron | compressed jitterbug endpoint | six distinct vertices, degree $4$, spatial rank $3$; $t=0$ |
| Sheet candidate | flattened tetrahedron | spatial rank $2$; an extended $A_2$ triangular lattice is a further packing proposal |

The Miller notation behind the last row is now explicit. In the IUCr convention,
$(hkl)$ denotes a plane, $\{hkl\}$ a symmetry-equivalent family, and $[uvw]$ a
direct-lattice direction. The three lowest-index unoriented $\{110\}$-type plane
orientations containing the $[111]$ zone axis can be represented by
$(1\bar10),(01\bar1),(\bar101)$, since each obeys $h+k+l=0$. Their six oriented
reciprocal normals are the rank-two $A_2$ root hexagon in $(111)$. By contrast,
$[110],[101],[011]$ are face-diagonal directions: they meet at $60°$ in three
dimensions, sum to $2[111]$, and meet at $120°$ only after projection perpendicular
to $[111]$. Receipt 197 checks all sixteen statements exactly. This crystallography
does not by itself identify the three channels with color, Kerr spin planes or the
graph's $(4,4,4)$ partition; those maps remain framework identifications. Nor does the
reciprocal-normal hexagon turn the four coplanar tetrahedral sites into an extended
six-coordinated lattice without a tiling and interaction rule.

The proposed physical sequence is

$$
\boxed{\text{icosahedral/golden }5
\longrightarrow \text{cuboctahedral/FCC }3
\longrightarrow \text{triangular sheet }2.}
$$

These are phase labels, not three values of one rank invariant. The label five is supported by
$\operatorname{disc}(X^2+X-1)=5$, but the icosahedron itself remains spatial rank three.
The cuboctahedron and its octahedral jitterbug endpoint also remain spatial rank three. Only
the independent tetrahedral flattening reaches spatial rank two. Rank eight belongs to the
parent $E_8$ lattice. Separately, Ricci surgery on $B_2(167)$ gives $15=12+3$: the
twelve-state core is interpreted as carrying the cuboctahedral cell geometry and three states
are shed. Thus $167$ contains the cell geometry under that interpretation; it is not itself
the octahedron or any other single polyhedron.

The $[111]$ choice selects the transverse pair $x-y,y-z$ and removes $x+y+z,xyz$ in the
exact intertwiner above. A single phase free energy organizes the sequence using the load

$$
u=\left(\frac{J}{M^2}\right)^2+\left(\frac{Q}{M}\right)^2
$$

and branch energies $\epsilon_5=0$, $\epsilon_3=2(\mu-u)$ and
$\epsilon_2=2\mu+1-3u$, with $0<\mu<1$. For nonnegative phase fractions satisfying
$p_5+p_3+p_2=1$, the functional is

$$
\mathcal F_{\rm phase}
=p_5\epsilon_5+p_3\epsilon_3+p_2\epsilon_2
+A_{\rm mix}(p_5p_3+p_5p_2+p_3p_2),\qquad A_{\rm mix}>0.
$$

The first term is a convex combination of the branch energies; the mixing term is
nonnegative and vanishes at the pure phases. Its exact lower envelope therefore selects
golden phase five for $u<\mu$, three-dimensional FCC phase three for $\mu<u<1$, and
rank-two sheet phase two for $u>1$, with
degenerate pure-phase minima at the thresholds. Because $A_{\rm mix}>0$, a homogeneous
mixture of those phases still costs energy; spatial coexistence requires interfaces and
transport. The last range is over-extremal in classical Kerr--Newman,
not another classical black-hole interior. The lattice interpretation must explain that
continuation rather than inherit it from the black-hole metric.

For the actual tetrahedral height mode, the spring normalization $k=1$ gives

$$
\mathcal F_s=\left(\sqrt{1+2s^2}-\sqrt3\right)^2+\frac{\Gamma(u)}2s^2,
\qquad
\Gamma(u)=4(\sqrt3-1)\frac{u-\mu}{1-\mu}.
$$

The preferred positive height decreases from $s=1$ at $u=\mu$ to $s=0$ at $u=1$.
The curvature evaluated at the sheet is

$$
\left.\partial_s^2\mathcal F_s\right|_{s=0}
=-\frac{4(\sqrt3-1)}{1-\mu}(1-u),
$$

so the sheet is unstable in this mode for $u<1$, soft at $u=1$ and locally stable for
$u>1$. This differs from evaluating the curvature at the nonzero-height equilibrium,
which is positive before it softens at the threshold. Receipt 189 supplies a consistent
constitutive phase model, not yet a microscopic derivation of its branch slopes, $\mu$,
or spin-charge coupling. **[C for 34 exact checks; I, open for the coupling]**

### The parent projection and Hecke channels

The $E_8$ construction supplies an exact parent projection, distinct from those phase
labels. The Elser--Sloane projectors split the rank-eight parent space into two
complementary rank-four spaces. All 240 $E_8$ roots project into two 120-root $H_4$ shells,
and the rational icosian operator $M_\varphi$ obeys

$$
M_\varphi^2=M_\varphi+I,
\qquad
\chi_{M_\varphi}(X)=(X^2-X-1)^4,
$$

mapping the inner shell bijectively to the outer one. On the Brandt side the primitive
$T_2,T_3,T_5$ commute and every tested smooth-index channel factors exactly as

$$
T_{2^a3^b5^c}=T_{2^a}T_{3^b}T_{5^c},
\qquad
(2^a3^b5^c)^{-i\tau}=2^{-ai\tau}3^{-bi\tau}5^{-ci\tau}.
$$

The calculation checks all 60 triples through $0\le a\le4$, $0\le b\le3$,
$0\le c\le2$, reaching index $10800$. The exact result is the operator product and
complex-time phase factorization; describing these composites as physical resonances is
the proposed interpretation, not a derived phase-locking dynamics. Nor does this finite
test establish that all physical channels have $2,3,5$-smooth indices. The parent projection,
the phase labels and the Hecke indices must therefore remain distinct until their physical
dictionary is supplied. These constructions do not by themselves derive Lorentzian gravity
or uniquely select $E_8$. **[C for 77 exact checks; I for the physical dictionary]**

### Transport and a covariant effective action

The phase model specifies local energetics; a field theory also needs transport and stress.
The Navier--Stokes comparison suggests how to include them. Promote the packing variables to local fields
$\Phi=(p_5,p_3,p_2,s,u)$ and write their chemical potentials as
$\zeta_a=\delta F/\delta\Phi_a$. A thermodynamically closed incompressible candidate is

$$
\begin{aligned}
\nabla\cdot\mathbf v&=0,\\
D_t\mathbf v-\nu\Delta\mathbf v+\nabla\Pi
&=\sum_a\zeta_a\nabla\Phi_a,\\
D_tp_r&=-M_pp_r(\zeta_r-\bar\zeta),
\qquad \bar\zeta=\sum_jp_j\zeta_j,\\
D_ts&=-M_s\zeta_s,
\qquad D_tu=-M_u\zeta_u.
\end{aligned}
$$

Here $D_t=\partial_t+\mathbf v\cdot\nabla$, $\Pi$ is the fluid pressure rather than the
stationary metric of §2, and the mobilities and viscosity are nonnegative. The chemical
force is minus the divergence of the phase stress, up to the pressure convention. On a
periodic domain or with sufficient decay to remove boundary fluxes, its work cancels the
advective change of the phase free energy, giving the exact balance

$$
\frac{d}{dt}\int\left(\frac12|\mathbf v|^2+f\right)d^3x
=-\int\left[
\nu|\nabla\mathbf v|^2+M_p\operatorname{Var}_p(\zeta)
+M_s\zeta_s^2+M_u\zeta_u^2
\right]d^3x.
$$

Thus the zero-viscosity, zero-mobility limit is conservative Euler transport; homogeneous
chemical equilibrium removes the internal force and gives unforced Euler. Positive viscosity
gives Navier--Stokes with a structured internal phase force. This does not identify the force
with the specially constructed smooth forcing in the new Navier--Stokes blowup proof, but it
does place the comparison at the level of equations and stress rather than imagery.

The same phase variables admit a separate, conservative generally covariant effective action,

$$
S=\int\sqrt{-g}\,d^4x\left[
\frac{R-2\Lambda}{2\kappa}-\frac12\sum_aK_a(\nabla\Phi_a)^2-W(\Phi)
+\lambda(p_5+p_3+p_2-1)
\right]+S_{\rm other},
$$

whose variation gives

$$
G_{\mu\nu}+\Lambda g_{\mu\nu}
=\kappa(T^\Phi_{\mu\nu}+T^{\rm other}_{\mu\nu}).
$$

Here the $K_a$ are constant kinetic coefficients, $\kappa=8\pi G$, and $\lambda$ enforces
the phase-fraction constraint; it is not the scalar-square coupling used later. The
action does not by itself reproduce the preceding viscous and relaxational equations.
Those dissipative terms require their own covariant transport and entropy prescription.

This exposes a sharp conservation condition. If the Kerr--Newman ratio
$u=(J/M^2)^2+(Q/M)^2$ is treated as an externally prescribed nonconstant local field, then

$$
\nabla^\mu T^\Phi_{\mu\nu}=(K_u\Box u-W_{,u})\nabla_\nu u,
$$

after imposing the other scalar equations. The simpler source $-W_{,u}\nabla_\nu u$
quoted in receipt 191 applies when the external load has no kinetic term, $K_u=0$.
Either source is generally nonzero unless separately balanced, so it is incompatible
with the Einstein equation if all other matter stress is independently conserved.
The global stationary charge ratio therefore
cannot simply be relabelled $u(x)$. It must be derived from conserved Maxwell and rotational
currents, with their stress exchange included, or promoted to a dynamical compression field
with its own equation. Receipt 191 verifies the chemical derivatives, simplex preservation,
force--work cancellation, energy law and conservation obstruction in 20 exact symbolic checks.
The effective field equations are closed; their identification with Kerr--Newman gravity is
not. **[C for the variational identities; I, open for the local charge/rotation dictionary]**

### Maxwell stress exchange

The electromagnetic part of that gap can be closed without defining a local Kerr ratio. Keep
$A_\mu$ independent of the packing fields and extend the common action by

$$
-\frac14\int\sqrt{-g}\,d^4x\,Z(\Phi)F_{\mu\nu}F^{\mu\nu},
\qquad F=dA,
$$

where $Z(\Phi)$ is arbitrary rather than fitted to an extremal endpoint. Variation gives
$\nabla_\mu(ZF^{\mu\nu})=J^\nu$ and adds $-Z_{,a}F^2/4$ to each scalar equation. The exact
off-shell stress identity is

$$
\nabla^\mu T^{\rm EM}_{\mu\nu}
=F_{\nu\rho}\nabla_\mu(ZF^{\mu\rho})-\frac14F^2\nabla_\nu Z.
$$

The scalar stress supplies the opposite $F^2\nabla_\nu Z/4$ exchange, and charged matter
supplies the opposite Lorentz-force exchange. With the Maxwell, scalar and matter residuals
$E_A^\rho,E_a,R_{\chi,\nu}$ left explicit, the result is

$$
\boxed{
\nabla^\mu(T^{\rm EM}_{\mu\nu}+T^\Phi_{\mu\nu}+T^\chi_{\mu\nu})
=F_{\nu\rho}E_A^\rho+\sum_aE_a\nabla_\nu\Phi^a+R_{\chi,\nu}.
}
$$

It vanishes on shell and therefore closes the Bianchi conservation test for the charge-coupled
effective action. Receipt 192 checks every spacetime component from independent polynomial jets,
reducing only by the four relations in $dF=0$; a negative control confirms that the identity is
not true before those relations are imposed. All 21 checks pass. The resulting
$Q[S]=(4\pi)^{-1}\int_S Z{*F}$ is a conserved surface flux in a source-free region, not a local
$Q(x)$. Neither $u=(Q/M)^2+(J/M^2)^2$ nor the extremality equation was inserted or obtained.
Rotation, the mass and angular-momentum charges, and the local-to-asymptotic Kerr--Newman map
remain open. **[T/C for the common-action conservation identity and exact component audit;
I, open for the Kerr--Newman identification]**

### Rotation and conserved charges

Rotation cannot be completed by introducing a local scalar $J(x)$. If a solution of the
coupled equations has stationary and axial Killing fields $\xi^\mu,\psi^\mu$, the symmetric
total stress gives the exact off-shell identity

$$
\nabla_\mu(T^\mu{}_\nu k^\nu)
=(\nabla_\mu T^\mu{}_\nu)k^\nu+T^{\mu\nu}\nabla_\mu k_\nu.
$$

For Killing $k$, the last contraction vanishes, so the stationary and axial currents are
conserved on the total stress equation. Their hypersurface integrals give field energy and
angular momentum; the full gravitational $M,J$ still require asymptotic or Komar-type boundary
charges. For constant $\Omega$, $\xi+\Omega\psi$ remains Killing and gives $E-\Omega J$.
If $\Omega$ varies, the uncancelled term $\ell^\mu\nabla_\mu\Omega$ remains.

Once the charges exist, complex time and chemical potentials act through

$$
G=H-\Omega J-\Phi_QQ,
\qquad
t=-i\beta:\quad e^{-itG}\longmapsto e^{-\beta G}.
$$

This continuation does not create the charges or determine the chemical potentials. Receipt 193
passes 12 exact checks, including non-Killing and varying-$\Omega$ negative controls. The result
derives the symmetry-current structure conditional on stationary axisymmetry; it does not derive
a Kerr--Newman solution, identify its boundary charges with the phase load, or prove extremality.
**[T/C for the Killing-current and complex-time identities; I, open for Kerr matching]**

### The scalar square and its boundary term

The perfect square can now be stated as a field equation rather than only as a desired
renormalization pattern. Set

$$
X=\Box\sigma+\lambda(\nabla\sigma)^2,
\qquad
\mathcal L_{\rm PS}=-\frac12X^2.
$$

Writing the expansion as
$A(\Box\sigma)^2+B(\Box\sigma)(\nabla\sigma)^2+C[(\nabla\sigma)^2]^2$
gives

$$
A=-\frac12,\qquad B=-\lambda,\qquad C=-\frac{\lambda^2}{2},
\qquad \boxed{B^2=4AC}.
$$

That coefficient condition is the precise interacting square; it must not be inferred merely
from a numerical square in the finite spectrum. The scalar paper's multiplicative relations
$Z_3Z_\sigma^{1/2}=1$ and $Z_4Z_\sigma=1$ imply $Z_3^2=Z_4$ algebraically, but a loop-level
Ward identity protecting that locus in the proposed lattice-derived completion remains to be proved.

Introducing an independent auxiliary field makes the variation explicit:

$$
\mathcal L_{\rm aux}=fX+\frac12f^2
\doteq-\nabla f\mathbin{\cdot}\nabla\sigma
+\lambda f(\nabla\sigma)^2+\frac12f^2.
$$

Here $\doteq$ means equality up to the divergence $\nabla_\mu(f\nabla^\mu\sigma)$,
which must be retained or compensated in a boundary variational problem. Receipt 194
checks the bulk identity, not equality of the two boundary prescriptions.
The equation $E_f=f+X=0$ gives $f=-X$. With the potential and Maxwell coupling included,
the independently varied scalar equation is

$$
E_\sigma=\Box f-2\lambda\nabla_\mu(f\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0,
$$

and hence, after eliminating $f$,

$$
-\Box X+2\lambda\nabla_\mu(X\nabla^\mu\sigma)
-W_{,\sigma}-\frac14Z_{,\sigma}F^2=0.
$$

Receipt 194 checks all four components of the auxiliary stress identity and combines it with
the Maxwell calculation to give

$$
\nabla^\mu T^{\rm total}_{\mu\nu}
=F_{\nu\rho}E_A^\rho+E_\sigma\nabla_\nu\sigma+E_f\nabla_\nu f
+\sum_bE_b\nabla_\nu\Phi^b+R_{\chi,\nu}.
$$

This closes the classical off-shell bookkeeping for the displayed effective action without
assuming the equations in advance. It does not yet derive the square from the lattice, establish
quantum Ward protection, identify $\sigma$ with the earlier compression scalar, or construct a
Kerr--Newman solution. **[T/C for the coefficient, variation and stress identities; I, open for
the microscopic, quantum and black-hole identifications]**

### A controlled local continuum limit

The finite exponential obstruction can now be separated from the continuum question. Let
$\mathcal R$ be the 240 minimal $E_8$ roots and use them as the jump directions of a
translation-invariant lattice stencil. Exact rational summation gives

$$
\sum_{r\in\mathcal R}r_ir_j=60\delta_{ij},
$$

$$
\sum_{r\in\mathcal R}r_ir_jr_kr_\ell
=12(\delta_{ij}\delta_{k\ell}+\delta_{ik}\delta_{j\ell}
+\delta_{i\ell}\delta_{jk}).
$$

Once the continuum target is chosen to be $-\Delta$, the first identity fixes the stencil normalization:

$$
(H_af)(x)=\frac1{30a^2}\sum_r[f(x)-f(x+ar)]\longrightarrow-\Delta f.
$$

For its carré du champ,
$\Gamma_a(\sigma,\sigma)\to|\nabla\sigma|^2$. The exact finite-spacing response is

$$
E_a(\sigma)=\frac{e^{-\lambda\sigma}H_ae^{\lambda\sigma}}{\lambda}
=H_a\sigma-\lambda\Gamma_a(\sigma,\sigma)+R_a.
$$

Central symmetry cancels the odd powers of $a$, but does not make the remainder vanish. The
fourth-moment tensor fixes the first surviving term:

$$
\begin{aligned}
R_a=-a^2\Bigg\{&\frac{\lambda^2}{10}
\left[|\nabla\sigma|^2\Delta\sigma
+2\operatorname{Hess}\sigma(\nabla\sigma,\nabla\sigma)\right]\\
&+\frac{\lambda^3}{20}|\nabla\sigma|^4\Bigg\}+O(a^4).
\end{aligned}
$$

Therefore, for fixed $\lambda$ and locally for smooth fields,

$$
\frac12E_a^2\longrightarrow
\frac12(\Delta\sigma+\lambda|\nabla\sigma|^2)^2.
$$

Receipt 195 passes 18 exact checks. It preserves the finite negative result: for an affine
unit-gradient field at unit coupling, $R_a=-a^2/20+O(a^4)$ is nonzero. What is new is that the
unwanted terms are controlled $O(a^2)$ lattice artifacts in this smooth refinement limit.
This stencil uses the roots as translation directions; it has not been identified with the
240-vertex root graph or the fifteen-state Brandt graph. A global action, the $8\to3+1$
Lorentzian projection, Ricci coupling and quantum Ward identity remain open.
**[T/C for the exact moments and local limit; I, open for the finite-graph and gravitational
identifications]**

### What the four-dimensional projections preserve

Both canonical Chapter 4 projection maps pass the moment test. For the explicit
$R_\parallel$ and $R_\perp$ matrices used by the earlier two-shell calculation,

$$
R_\parallel R_\parallel^{\mathsf T}=(5+\sqrt5)I_4,
\qquad
R_\perp R_\perp^{\mathsf T}=(5-\sqrt5)I_4,
\qquad
R_\parallel R_\perp^{\mathsf T}=0.
$$

Therefore $Q_\parallel=R_\parallel/\sqrt{5+\sqrt5}$ has orthonormal rows: it is an
isometry on the selected four-plane, not a norm-preserving map of the entire eight-dimensional
space. For the complete multiset of projected directions
$y(r)=Q_\parallel r$, Receipt 196 gives

$$
\sum_ry_\mu y_\nu=60\delta_{\mu\nu},
$$

$$
\sum_ry_\mu y_\nu y_\rho y_\sigma
=12(\delta_{\mu\nu}\delta_{\rho\sigma}
+\delta_{\mu\rho}\delta_{\nu\sigma}
+\delta_{\mu\sigma}\delta_{\nu\rho}).
$$

The anisotropic residual is exactly zero. The two 120-root $H_4$ shells are isotropic
separately, and the first three rows retain the same spatial isotropy. Thus the projected
exponential generator has the same normalized continuum limit and the same $-1/10$ and
$-1/20$ leading lattice corrections as the eight-dimensional calculation.

The separate five-shell map $S_\parallel=[I_4\mid\varphi I_4]$, with complement
$S_\perp=[I_4\mid\bar\varphi I_4]$, is conformal with factor $(5+\sqrt5)/2$.
It gives the exact populations $24,24,144,24,24$ at squared radii
$\varphi^{-2},2,(5+\sqrt5)/2,2\varphi^2,\varphi^4$. Every one of these five
shells is separately second- and fourth-order isotropic, and the central 144 roots are exactly
those with equal normalized parallel and perpendicular squared norm. Its fully normalized
moment coefficients are again $60$ and $12$.

The central count has a precise twelve structure:

$$
24=2Z_A,
\qquad
144=Z_A^2=12^2=F_{12}.
$$

The nontrivial uniqueness is at twelve: Cohn's square-Fibonacci theorem implies that $12$ is
the only positive index $n>1$ with $F_n=n^2$. The outer shell counts $24$ are simply twice
twelve. Chapter 9 proposes a separate harmonic realization: the chosen cutoff
$\ell\le11$ gives $\sum_{\ell=0}^{11}(2\ell+1)=144$ angular modes. Its cubic-character
count contains six $A_2$ occurrences; adding the monopole gives the proposed seven-mode
subtraction. This counting result does not yet establish seven blocked modes or 137
propagating ones. The thesis-relation report's §6 audit identifies two obstacles: the four
$A_{2u}$ occurrences are even under $\sigma_d$, and oddness across a central mirror
does not imply vanishing on an offset FCC Voronoi face. A physical cutoff and a boundary
propagation operator still have to justify the proposed subtraction.

Ricci flow performs a different reduction on a different space: it removes three of the
fifteen $B_2(167)$ states, giving $15=12+3$. Thus $144-7=137$ and $15-3=12$ must not be
merged. The central-root population, chosen harmonic-cap dimension and sixth framework
walk-polynomial trace all equal 144, but their equality is not an elementwise or operator
correspondence. The last is the polynomial trace distinguished from raw walks and graph-zeta
coefficients in §3, not an independently established non-backtracking path count.

These are not two notations for one projection: their normalized projectors differ, and their
row spaces together span the full rank-eight $E_8$ parent coordinate space. Equal moments therefore
do not prove physical equivalence; that would require a lattice isometry, transformed acceptance
window or dynamical selection rule.

Complex time now has an exact tensor statement. Set
$W=\operatorname{diag}(1,1,1,i)$ and
$\eta=\operatorname{diag}(1,1,1,-1)$, and define $z(r)=Wy(r)$. Then

$$
WW^\dagger=I_4,
\qquad
WW^{\mathsf T}=\eta,
$$

and the bilinearly continued moments are

$$
\sum_rz_\mu z_\nu=60\eta_{\mu\nu},
$$

$$
\sum_rz_\mu z_\nu z_\rho z_\sigma
=12(\eta_{\mu\nu}\eta_{\rho\sigma}
+\eta_{\mu\rho}\eta_{\nu\sigma}
+\eta_{\mu\sigma}\eta_{\nu\rho}).
$$

Receipt 196 passes 44 exact number-field checks. This is an algebraic Wick continuation, not
a real positive graph generator or a dynamical selection of the time coordinate. It also uses
the complete projected direction multiset. A physical cut-and-project quasicrystal selects
directions through an internal acceptance window, and the thesis does not yet specify the
window and neighbour rule needed to test that point-dependent local stencil.
**[T/C for the projected and continued moment tensors; I, open for the physical window,
time dynamics and gravitational operator]**

### Testing the sheet as a spacetime boundary

If the sheet is to model a spacelike cosmological boundary, its evolution must also satisfy your [free-boundary condition](#ref-tzanavarisboyleturok2026), $K^i{}_j\mu\to0$. A vanishing determinant is not sufficient. For illustration only, promote the tetrahedral Gram eigenvalues to a homogeneous spatial metric with unit lapse and zero shift:

$$
h(\tau)=\operatorname{diag}(1,1,4s(\tau)^2),\qquad
K=\frac12h^{-1}\dot h,\qquad
K^i{}_j\mu=\operatorname{diag}(0,0,2\dot s)\,d^3x,
\quad s>0.
$$

A simple zero of $s$ in proper time fails this necessary condition, despite the correct odd/even mirror parity. This is a conditional kinematic calculation, not an on-shell spacetime or a rejection of the finite sheet: its Gram matrix has not been derived as a spatial metric. Making $\dot s\to0$ passes this test alone, not the field equations or the full matter variation. A null-horizon interpretation needs a different boundary analysis, and a degenerating coordinate metric does not itself establish physical spacetime breakdown. **[T for the calculation under the stated ansatz; I, open for the spacetime and action]**

Could a lattice-derived action select both the physical face projection and an admissible evolution toward the sheet? That would connect the finite mirror to §§4–5 without treating a material plane, a cosmological bang and a null horizon as interchangeable.

The ergoregion makes the question more specific. In the rotating Kerr--Newman comparison it extends outside the horizon, with the outer stationary-limit surface meeting the horizon on the rotation axis. A gluing that retains both full exteriors therefore retains an ergoregion on each side. The thesis reads the negative-metric sector as an arithmetic counterpart of that region, not as an identification of negative metric norm with negative physical energy. Whether the mirror induces a corresponding operation on states is open. **[I]**

Finite-dimensional unitary evolution preserves its own information. That alone does not explain how information leaves a black-hole horizon, nor does it settle every possible decay channel of an extremal cell. Those remain physical questions beyond the matrix statement.

### The entropy coefficient

The thesis also connects the Bekenstein coefficient to a four-bit fold-address count and to a trace ratio after surgery. Several Shannon-entropy candidates were tested and did not reproduce the same number. These alternate routes and negative results are kept in the detailed record.

The question for your program is whether any of these finite counts can become an area entropy, with the appropriate temperature and boundary interpretation. That thermodynamic step would connect the count to gravitational entropy; it is not yet supplied by the finite model. **[C for the counts; I, open for the entropy identification]**

*Supporting notebooks: 18, 32–35, 43, 122–124, 130, 135–135b and [172](notebooks/172_boundary_floor_banner_audit.md); Chapter 4 receipts 64 and 184–198, and Chapter 11 receipt 183. The [alignment note](../../04_substrate/sage/198_golden_chiral_111_bulk_alignment.md) states receipt 198's conditional geometric and channel identifications. The original §§4b, 7 and 7c retain the toy model, rate tables and entropy comparisons; the thesis-relation report §§14–15 gives the compression and sourced-flow developments, while its §6 records the harmonic-blocking obstruction. Appendix B links the scripts and saved outputs.*

## 7. Latham's quasicrystals and triality

The boundary construction raises a broader geometric question: if the finite operator describes a substrate, how does that substrate become the spacetime we observe? Latham, your quasicrystal work was an early starting point for me because it offers an approach without ordinary periodic compactification.

My initial hypothesis was that Kerr–Newman black holes self-assembled into the quasicrystal that creates our dimensions. I could not establish that picture, and the thesis moved toward a higher-dimensional cell and a cut-and-project description. I still retain the earlier possibility, but the comparison I can make here has two parts: an exact relation between the root constructions, and a proposed relation between the internal geometry and particle states.

### What the projection retains

In the Elser–Sloane construction, the ambient Euclidean space splits into four-dimensional parallel and perpendicular subspaces. The point pattern depends on both:
$$
\Lambda_W=\left\{\pi_\parallel(x):x\in E_8,\ \pi_\perp(x)\in W\right\}.
$$
The acceptance window $W$ lies in the perpendicular space. Moving it changes which lattice points enter the projected pattern; spatially varying internal displacements describe phason rearrangements, rather than ordinary translations of the visible structure. The perpendicular coordinates are therefore not simply discarded. **[T]**

Chapter 4 reads the parallel block as the geometry whose spatial slice is the FCC, and the perpendicular block as an internally active sector contributing to the quantum description. That is the physical role I want the projection to explain. The cut-and-project rule specifies a pattern, not its dynamics: a phason action and its relation to the finite states of §2 still have to be supplied. Nor does a Euclidean four-plane acquire Lorentzian signature merely by being called spacetime. **[I]**

### The fold gives an exact comparison

The root calculation is more specific than a shared appearance of $E_8$. Notebook 04 enumerates the thirty-five perfect matchings of commuting simple reflections in the chosen $E_8$ simple-root system. Exactly one gives the $H_4$ Coxeter relations. In Bourbaki numbering, ordered along the $5$–$3$–$3$ path, it is
$$
\rho_1=R_2R_5,\qquad
\rho_2=R_4R_6,\qquad
\rho_3=R_3R_7,\qquad
\rho_4=R_1R_8.
$$
With the diagram numbering aligned, this reproduces your fold. The uniqueness is within this commuting-pair construction, not a classification of every possible embedding of $H_4$ in $E_8$. **[T by finite enumeration; C]**

The product $C_f=\rho_1\rho_2\rho_3\rho_4$ has order thirty and characteristic polynomial $\Phi_{30}$. Over $\mathbb Q(\sqrt5)$,
$$
\Phi_{30}(x)=q_+(x)q_-(x),
$$
$$
q_+(x)=x^4-\varphi^{-1}(x^3+x^2+x)+1,\qquad
q_-(x)=x^4+\varphi(x^3+x^2+x)+1.
$$
The operator kernels $\ker q_+(C_f)$ and $\ker q_-(C_f)$ give two invariant four-planes. The restricted Coxeter traces are $1/\varphi$ and $-\varphi$: precisely the two golden eigenvalues of the Brandt operator. This matches traces of four-dimensional rotations to eigenvalues of a different operator; it does not identify the Coxeter evolution with Brandt hopping. The associated exponent sets are
$$
\{1,11,19,29\}\quad\text{and}\quad\{7,13,17,23\}.
$$
They are the $\pm1$ and $\pm2$ residue classes modulo five among the $E_8$ exponents. Apart from the exponent one, the first set consists of primes split in $\mathbb Q(\sqrt5)$ and the second of inert primes. Each set sums to sixty. This is an exact link between the geometry of the fold and the arithmetic already used in the mass discussion. **[T, C]**

An explicit coordinate map makes this comparison stronger than matching shell counts. Notebook 04 gives a product of three $E_8$ root reflections carrying $\ker q_-(C_f)$ to the row space of $R_\parallel$, the two-shell projection matrix used in §6. This is not the separate five-shell map $S_\parallel=[I_4\mid\varphi I_4]$. The rechecked reflection product is orthogonal, has determinant $-1$, and maps the planes exactly. It establishes equivalence of those projection planes under a lattice symmetry; extending that equivalence to acceptance windows, dynamics and particle observables remains open.

The golden pair supplies another compact arithmetic comparison:
$$
\varphi^{-k}+(-\varphi)^k=(-1)^kL_k,
$$
where $L_k$ are the Lucas numbers. The same unit controls the fold and this sequence of spectral traces. That connection is exact; assigning the resulting integers to physical quantities remains a separate step. **[T; I for the assignments]**

### What changes when time is added

Your Lorentzian lattice contains the Euclidean one:
$$
II_{9,1}=E_8\oplus II_{1,1}.
$$
Your construction has four inequivalent invariant splittings into physical $\mathbb R^{3,1}$ and internal $\mathbb R^{6,0}$. Thus the comparison is not simply our four perpendicular coordinates renamed as your six internal ones. The hyperbolic plane and the physical-space choice matter. [Boyle–Mygdalas, §IV.4.2](https://arxiv.org/html/2601.07769v1#S4.SS4.SSS2)

Notebook 04 makes the change in Coxeter geometry explicit. Along $E_8$, affine $E_9$, and $E_{10}$, the Cartan determinants are $1,0,-1$. At the Lorentzian step the Coxeter polynomial is
$$
x^{10}+x^9-x^7-x^6-x^5-x^4-x^3+x+1,
$$
with Salem root $\lambda_0=1.176280818\ldots$. This is not the golden inflation unit: $\varphi^{1/3}=1.173984997\ldots$ differs by about $0.20\%$. The degree-ten irreducible polynomial already rules out exact equality with $\varphi^{1/3}$, whose degree is at most six. The thesis's proposed “one golden step shared among three colours” is therefore a possible physical approximation to investigate, not an algebraic identity. **[T for the polynomials; C for the numerical comparison; I for the interpretation]**

This suggests a focused geometric test: **which of the four Lorentzian splittings, if any, carries the conjugate fold sectors into identifiable internal states, and how do their windows evolve?** Questions 5 and 19 concern that map and its discrete scaling, rather than a numerical identification of the two inflation factors.

Your volume-seesaw argument supplies a further physical target, $M_{\rm EW}^2\approx M_{\rm vac}M_{\rm Pl}$ for six transverse dimensions under its stated assumptions. The thesis instead compares compression and shear responses of the substrate. I would like to know whether these can be related through the embedding geometry; I have not shown that they are two derivations of the same hierarchy. [Boyle–Mygdalas, §V.1.3](https://arxiv.org/html/2601.07769v1#S5.SS1.SSS3)

### From the octonions to the generation question

The same root geometry brings us to your particle work. On the thesis side, colour begins with
$$
G_2=\operatorname{Aut}(\mathbb O),\qquad
\operatorname{Stab}_{G_2}(e)=SU(3),\qquad
(\operatorname{Im}\mathbb O)_{\mathbb C}
=\mathbf1\oplus\mathbf3\oplus\overline{\mathbf3},
$$
where the chosen unit imaginary direction $e$ is identified with the substrate's distinguished axis. The group-theoretic stabilizer is exact; that geometric identification is ours. **[T; I]**

Your work with Farnsworth offers an action-level counterpart: its octonionic spectral geometry gives Einstein gravity coupled to a $G_2$ gauge theory with eight Dirac fermions transforming as a singlet and a septuplet. This supplies both an action and a representation against which to test our proposed gauge interpretation. [Farnsworth–Boyle](https://arxiv.org/abs/1303.1782)

The Albert algebra supplies the other half of the proposed matter–gauge organization. Its traceless part has dimension twenty-six and transforms under $F_4$, while the $E_8$ adjoint branches as
$$
\mathbf{248}
=(\mathbf{52},\mathbf1)\oplus(\mathbf1,\mathbf{14})
 \oplus(\mathbf{26},\mathbf7).
$$
This is a branching under $F_4\times G_2$, not an equality $E_8=F_4\times G_2$. It explains why the thesis pursues the Albert algebra on the matter side and the octonion automorphisms on the gauge side. **[T for the branching; I for the physical assignment]**

Your Jordan-algebra paper makes the generation question more precise. In its triality construction, the real vector-space decomposition is
$$
\mathfrak e_6
\simeq \mathfrak u(1)^2\oplus\mathfrak{so}(8)
       \oplus3(\mathbb C\otimes\mathbb O),
\qquad 78=2+28+3\cdot16.
$$
Choosing one of the three octonionic terms to join the stabilizer produces $\mathfrak u(1)\oplus\mathfrak{so}(10)$, of real dimension forty-six. The remaining two terms form a thirty-two-real-dimensional tangent space, carrying the complex $\mathbf{16}$ of $\operatorname{Spin}(10)$ appropriate to one fermion generation. Triality relates the three choices of stabilizer; interpreting those choices as three coexisting physical generations is the further proposal. This is the construction I want to compare with our cyclic action—not just the common integer three. [Boyle, §IV](https://arxiv.org/html/2006.16265v2#S4)

At the $E_8$ corner the corresponding vector-space decomposition is
$$
\mathfrak e_8\simeq
\operatorname{tri}(\mathbb O)\oplus\operatorname{tri}(\mathbb O)
\oplus3(\mathbb O\otimes\mathbb O),
\qquad 248=28+28+3\cdot64.
$$
The Lie bracket couples these summands; they are not independent Lie-algebra factors. The comparison must also distinguish three order-three operations: a cyclic permutation of the colour axes, the centre of $SU(3)$, and the outer triality automorphism exchanging the vector and two spinor representations of $\operatorname{Spin}(8)$. They are not interchangeable. **[T]**

**Can the thesis's cyclic action be extended to the triality action on these representations, compatibly with the Lie bracket and the triality-related stabilizers?** That is the unresolved algebraic question in Chapter 8 and questions 10 and 27 here. A compatible action would connect the cyclic construction to the candidate generation representations; obtaining three physical generations still requires their realization in the matter theory. A related step is to represent the proposed octonionic operations explicitly: ordinary noncommuting rotations alone do not produce non-associativity.

The first-order-condition test gives a related, but separate, lead. The recorded finite calculation violates
$[[D,a],b^\circ]=0$ for its twenty tested pairs. In the classified spectral geometries of Chamseddine–Connes–van Suijlekom, relaxing that condition leads to a Pati–Salam model. Our failed test alone does not put the finite operator in that classification: the algebra, real structure, representation and breaking map must be matched. I retain the comparison with your Kähler–Dirac work as question 28, not as a consequence already proved by the violation. **[C for the recorded test; I for our proposed interpretation]** [Chamseddine–Connes–van Suijlekom](https://arxiv.org/abs/1304.8050)

The mirror construction adds a related fermion question. In your [Big Bang as a Mirror paper](#ref-boyleteuscherturok2022), Lorentz and gauge symmetry constrain the reflecting spinor boundary data; the bang's timelike normal requires Dirac-type rather than self-charge-conjugate fermion pairing. Could the tetrahedral reflection be lifted to the required spinor and gauge representations? Its spatial normal alone does not have the required causal interpretation, and the finite $\Theta$ of §2 does not yet implement your left–right CT action or constrain the Yukawa couplings. This gives the strong-CP question a concrete test, not an assumed solution. **[I, open; Q23]**

### What the higher rungs would test

The proposed ladder links $E_8$ at rank eight, a rank-sixteen lattice, and the rootless Leech lattice at rank twenty-four. The sixteen-dimensional comparison with string theory is specific: $E_8\oplus E_8$ and $D_{16}^{+}$ are the two positive-definite even unimodular lattices underlying the internal gauge sector of the ten-dimensional heterotic strings. Sixteen is the lattice rank here, not the spacetime dimension. **[T for the lattice/string construction; I for our proposed ladder]** [Heterotic lattice review](https://arxiv.org/abs/2007.10358)

In Chapter 4 I distinguish these two candidates using the operator already responsible for the golden fold, rather than by counting their vectors. Both lattices have theta series $E_4^2$, so those counts agree at every norm. Let $C$ be a Coxeter element of the root system and set
$$
M=C^6+C^{-6}.
$$
For $E_8\oplus E_8$, the construction acts on each summand and gives
$$
M^2+M-I=0,
\qquad
\det(xI-M)=(x^2+x-1)^8.
$$
For $D_{16}^{+}$, applying exactly the same recipe to its $D_{16}$ root system instead gives
$$
\operatorname{minpoly}(M)=(x-2)(x^2+x-1).
$$
The additional eigenvalue has a direct explanation. On the $E_8$ summands, every eigenvalue of $C$ is a primitive thirtieth root, so its sixth power is a primitive fifth root; adding its inverse gives one of the golden pair. The $D_{16}$ spectrum also contains eigenvalues whose sixth power is one, producing $M=2$ and a nonzero residual $M^2+M-I$. Thus the same operator extends the golden relation across all sixteen directions for $E_8\oplus E_8$, but not for $D_{16}^{+}$. **[T, C]**

This is an established distinction within the construction, not just an analogy with sixteen-dimensional string lattices. It is not a claim that distinguishing these already non-isometric lattices is new: their root systems distinguish them immediately. What matters here is that the fold operator detects the distinction while retaining the same quadratic polynomial as the Brandt golden sector. The physical question is why this operator should govern the higher-rank cells; the calculation does not rule out every other operator on $D_{16}^{+}$ or supply a dynamical transition between ranks. **[I, open for that physical selection]**

At rank twenty-four there is a genuine route toward moonshine, but it requires more than the Leech lattice alone. Its lattice automorphism group is Conway's $Co_0$; the Monster appears as the automorphism group of the richer moonshine vertex operator algebra, constructed by a $\mathbb Z_2$ orbifold of the Leech lattice theory. That construction adds operator and twisted-sector data. Its involution is not, without a further map, the proposed Kerr-cell involution. **[T for the established construction; I, open for that identification]** [Frenkel–Lepowsky–Meurman](#ref-flm1988); [orbifold construction](https://arxiv.org/abs/hep-th/9412036)

There is also an exact modular-form relation between the lattice descriptions:
$$
\Theta_{\Lambda_{24}}=E_4^3-720\Delta,
\qquad
\frac{\Theta_{\Lambda_{24}}}{\Delta}
=j-720=q^{-1}+24+196884q+\cdots.
$$
Here $E_4=\Theta_{E_8}$ and $\Delta=\eta^{24}$. This relates the full theta series, not just the kissing numbers. But the quotient is the Leech lattice theory's character, not the Monster character $j-744$: the extra twenty-four weight-one states have not disappeared. The orbifold construction remains essential. Likewise, subtracting $720\Delta$ is an identity of modular forms, not a physical folding operation or an unscaled isometric embedding of the rootful $E_8^{\oplus3}$ into the rootless Leech lattice. **[T; coefficients checked in Chapter 16, receipt 71]**

#### The golden sector and the genus-zero obstruction

The arithmetic connection is sharper than a shared dimension. Ogg's fifteen primes are
$$
\{2,3,5,7,11,13,17,19,23,29,31,41,47,59,71\}.
$$
They are precisely the prime divisors of the Monster's order and the primes for which $X_0^+(p)$ has genus zero. Duncan–Ono show that suitable prime-order moonshine functions, after applying $U(p)$ and reducing modulo $p$, recover the supersingular $j$-invariants other than $0$ and $1728$. Thus moonshine reaches the same kind of elliptic-curve data that labels Brandt vertices—not merely the same word “supersingular.” **[T]** [Ogg](#ref-ogg1975); [Duncan–Ono](#ref-duncanono2015)

Our level-167 operator has a more direct connection to this geometry. Let $w_{167}$ be the Fricke involution on weight-two cusp forms and write
$$
S^+=S_2(\Gamma_0(167))^{w_{167}=+1}.
$$
Pullback identifies this space with the holomorphic differentials on the quotient curve $X_0(167)^+$. Riemann–Hurwitz, with $g(X_0(167))=14$ and the Fricke fixed-point count $h(-167)+h(-668)=22$, gives
$$
\dim S^+=g(X_0(167)^+)
=\frac{2\cdot14+2-22}{4}=2.
$$
The Hecke calculation then identifies the operator, not merely its dimension:
$$
\det\!\left(xI-T_2\big|_{S^+}\right)=x^2+x-1.
$$
Through Jacquet–Langlands this is precisely the golden sector of our Brandt matrix. The complementary Fricke-odd space has dimension twelve. Thus the $(2,12)$ split has a quotient-curve and class-number explanation; the particular golden polynomial is the additional exact spectral calculation. **[T, C]**

This places the golden sector inside the machinery of moonshine even though **167 is not an Ogg prime**. In Duncan–Frenkel's construction, the failure of weight-zero automorphic integrals to be modular is described by a map to weight-two cusp forms. At $\Gamma_0(167)^+$ that target is exactly the two-dimensional space above. Their genus-zero theorem says that the normalized single-pole Rademacher sum is invariant precisely when the quotient has genus zero. At an Ogg prime this obstruction space vanishes; at 167 it is the golden Hecke sector. This is a connection of spaces and operators, not an identification based on the repeated integer fifteen. **[T for the modular construction; C for the level-167 identification]** [Duncan–Frenkel, §1.6 and Theorem 6.1.1](#ref-duncanfrenkel2009)

The distinction is visible in an exact control:

| Level | Golden $T_2$ polynomial | Golden sector's Fricke parity | $g(X_0(p)^+)$ |
|---|---|---|---|
| $23$ (Ogg prime) | $x^2+x-1$ | odd | $0$ |
| $167$ | $x^2+x-1$ | even | $2$ |

The golden sector therefore need not disappear at a Monster prime: at 23 it is present but does not descend to the quotient. Both rows were rechecked directly on modular symbols. **[C]** Neither the quotient genus alone nor Ogg's theorem selects 167; the additional level-selection conditions belong to §8.

The question for the physical construction is whether this precise modular obstruction can be related to the cell's proposed shear or matter response. I have not derived that identification. Duncan–Frenkel's chiral three-dimensional gravity interpretation is itself conjectural, and the correspondence above does not construct a Monster action on the fifteen-state system or a transition law between lattice ranks. It does, however, specify which space and which Hecke operator such a comparison must preserve. **[I, open]**

#### Lorentzian and billiard tests

Adding a hyperbolic plane to the Euclidean lattices gives the Lorentzian sequence $II_{9,1}$, $II_{17,1}$ and $II_{25,1}$. At the last rung, Conway's Weyl vector has coordinates
$$
\rho=(0,1,\ldots,24\mid70),\qquad
\rho^2=\sum_{k=0}^{24}k^2-70^2=0.
$$
Its null norm is preserved by lattice reflections. This gives question 25 a concrete object: what becomes of that vector under the physical cut? Nullness in the ambient lattice is not yet a masslessness statement for a projected excitation. **[T for the lattice identity; I for the physical reading]**

The jitterbug supplies a lower-dimensional picture of geometric change. In the family
$\{(\pm1,\pm t,0)\text{ and cyclic permutations}\}$, with independent signs and geometric parameter $t$, the compression branch used in §6 runs from the cuboctahedron at $t=1$, through the icosahedron at $t=\varphi^{-1}$, to the octahedral limit at $t=0$. The equally valid icosahedron at $t=\varphi$ is similar to the inverse-parameter one after a coordinate permutation and rescaling; it is not another stage along that decreasing-$t$ branch. Neither this interpolation nor the lattice ladder supplies the BKL evolution equation.

Hartnoll's quaternionic extension offers an arithmetic test alongside those geometric ones. The Feingold–Kleinschmidt–Nicolai icosian construction carries $\mathbb Q(\sqrt5)$ and its conjugation into the higher-dimensional billiard group. Notebook 136 shows that extending our rational quaternion algebra to this field gives the Hamilton quaternion algebra there. But the scalar-extended Brandt order is not the maximal icosian order: their reduced discriminant ideals are $(167)$ and $(1)$. At the inert prime two, the residue norm also changes from two to four, and the Hecke valency from three to five. This base-change statement does not identify the resulting Hecke operator with the separate forty-two-dimensional auxiliary operator of §4 merely because both have valency five. **[T, C]**

The extension therefore provides a route to comparison while showing why the two graphs cannot simply be identified. The higher-dimensional Maass spectrum and a quantized billiard remain open; questions 15 and 32 address that next stage. At the first rung, the immediate questions are the Lorentzian cut and the representation maps. The next section returns to the rotating-cell geometry and the arithmetic choice of that finite model.

*Sources and receipts: canonical Chapter 4 §§4.5.1, 4.5.3–4.5.5 and Chapter 8's octonion, magic-square and first-order-condition discussions; original §§5b, 6 and 6b. Notebook 04 supplies the fold, quartics, explicit projection-plane conjugacy and Coxeter polynomials; notebook 36 supplies the exponent and Lucas identities; 40–41, 84, 90 and 136 supply the higher-rung comparisons. The moonshine comparison recovers the [golden quotient-curve calculation](../../../fresh_derivation/700_moonshine/THEOREM_golden_factor_geometric_origin.md), [Rademacher obstruction audit](../../../fresh_derivation/700_moonshine/24_rademacher_obstruction.sage), and [direct Fricke-parity test](../../../fresh_derivation/700_moonshine/25_orbit_a_fricke_parity.sage); their physical readings are restricted as stated here. [Chapter 16 receipt 71](../../16_riemann_hypothesis/sage/71_leech_j720_moonshine.sage) records the theta-series coefficients, not a lattice-transition law. The earlier targeted recheck and restoration decisions are recorded in [the section 7 review](notebooks/section7_restoration_review.md).*

## 8. Rotating cells and the choice of level

The preceding construction leaves two choices to explain: the rotating-cell geometry and the arithmetic level 167. The equal-spin Myers–Perry solution supplies a concrete geometry to compare with the lattice, while the Brandt construction supplies a finite operator. I will first set out the geometric motivation, then the conditions selecting 167, and finally the curve and mass calculations that test the proposed level tower.

### Why an eight-dimensional rotating cell?

In eight spacetime dimensions there are three independent rotation planes. With equal rotation parameters, the horizon equation takes the form

$$
X(r)=(r^2+a^2)^3-\mu r=0.
$$

Extremality requires a double root. Eliminating $\mu$ between $X(r_0)=0$ and $X'(r_0)=0$ gives

$$
a^2=5r_0^2,
\qquad
\frac{r_0}{a}=\frac1{\sqrt5}
=\frac1{\varphi+\varphi^{-1}}.
$$

Thus the golden quantity enters through the horizon equation, not through a fitted rotation angle. More generally, on the equal-spin **even-dimensional** Myers–Perry branch, $r_0/a=1/\sqrt{d-3}$; requiring this particular golden ratio selects $d=8$ within that branch. The parity qualification matters: the odd-dimensional horizon equation differs. The horizon here is $S^6$, not $S^7$. **[T]**

This puts three rotation planes and the quadratic field already present in the $E_8\to H_4$ projection in the same geometric setting, motivating the rotating cell as a constituent of the lattice. Deriving an $E_8$ crystal from the vacuum Einstein equations and establishing the stability of an interacting cell assembly remain open; zero Hawking temperature alone does not establish that stability. **[I]**

### What Nima's amplitudes work contributes

Nima's work provides a reason to look for rotating geometry in particle couplings. In [Arkani-Hamed, Huang and O'Connell's Kerr construction](https://arxiv.org/abs/1906.10100), minimally coupled spinning amplitudes exponentiate in the classical large-spin limit. The resulting spin dependence implements the complex shift associated with Kerr and reproduces the appropriate classical scattering impulse. Kerr multipoles therefore arise from an organized coupling structure, rather than from choosing an arbitrary extended body.

That is why I take rotating geometry seriously at the start of a particle construction. But three rotation planes are not a quantum spin-$3$ representation, and the four-dimensional massive little group is not the eight-dimensional one: their spin covers are $\mathrm{Spin}(3)$ and $\mathrm{Spin}(7)$ respectively. The amplitudes result does not transfer to the cell merely by replacing the dimension.

The thesis proposes an arithmetic comparison: a square at one real embedding of $\mathbb Q(\sqrt5)$ for a chiral quantity, a sum over the two embeddings for an unpolarized quantity, and Galois conjugation for exchanging them. This is a candidate dictionary, not yet an amplitude identity. Its useful test would be to reproduce a specified helicity-dependent coupling or multipole sequence with the correct representation content. **[I]**

There is a second comparison at the horizon. Applying the higher-dimensional Kerr/CFT prescription to the equal-spin cell gives, with angular momenta in units of $\hbar$,

$$
S_{\rm BH}=\frac{2\pi J_i}{\sqrt5},
\qquad
T_i=\frac{3\sqrt5}{2\pi},
\qquad
\frac{c_i}{J_i}=\frac45.
$$

Here $T_i$ is a Frolov–Thorne temperature, not the vanishing Hawking temperature. Each rotational Cardy description accounts for the same black-hole entropy; these are not three entropies to add. The calculation uses the near-horizon/Cardy correspondence, following [Lü, Mei and Pope](https://arxiv.org/abs/0811.2225), rather than a separately constructed microscopic CFT for this cell.

The arithmetic flow at level 167 retains twelve of fifteen cells:

$$
\frac{12}{15}=\frac45=\frac{c_i}{J_i}.
$$

The two ratios are exact within their respective constructions. Identifying the retained fraction with a central-charge fraction is the proposed bridge. That is a sharper question than whether the pictures resemble one another: can the arithmetic flow be equipped with the states and symmetry algebra that make this equality physical? **[T, C; I for the identification]** The attractor comparison has the same boundary. Extremal rotation alone does not make an uncharged Myers–Perry solution a supersymmetric BPS attractor.

### How the conditions select 167

A prime level is not an isogeny degree. The level $p$ specifies the quaternionic Brandt module; the degree $q=2$ specifies the Hecke operator acting on it. Every eligible prime gives such a module, so the geometry must do more than motivate using Brandt matrices in general.

The cleanest selection argument combines two requirements from the thesis. First, both distinguished CM cells, $j=0$ and $j=1728$, must be supersingular. Their sixfold and fourfold automorphisms are the arithmetic counterparts of the two crystallographic corners. For $p>3$, this requires

$$
p\equiv2\pmod3,\qquad p\equiv3\pmod4,
\quad\text{hence}\quad p\equiv11\pmod{12}.
$$

Second, the cusp space is required to have dimension $\dim G_2=14$. The prime-level genus formula is

$$
g(X_0(p))=\frac{p+1}{12}-\frac{e_2}{4}-\frac{e_3}{3},
\qquad
e_2=1+\left(\frac{-1}{p}\right),\quad
e_3=1+\left(\frac{-3}{p}\right).
$$

Both CM corners being supersingular means $e_2=e_3=0$. Requiring genus fourteen therefore gives $p+1=168$, or **$p=167$**. This implication is exact and does not depend on a bounded prime search. What remains an identification is requiring the genus to equal the dimension of $G_2$ in the first place. **[T; I for the physical requirements]**

The other conditions explain what is special about the selected module:

- **The CM class group:** $h(\mathbb Q(\sqrt{-167}))=11$, supplying the class-group structure used in the thesis's CM matter construction and matching its matter integer eleven. This is not the fifteen-dimensional Brandt class number.
- **The golden sector:** $T^2+T-1$ occurs in the characteristic polynomial, giving the two real embeddings needed for the inflation and chiral constructions.
- **The complementary sector:** after removing the constant and golden factors, the remaining degree-twelve factor is irreducible, with Galois group $S_{12}$ in the chapter's calculation. It is not twelve further rational modes.
- **The cavity comparison:** the sixth framework walk quantity is $144=12^2$, matching the lattice cavity count used in the coupling calculation.

Together with the two requirements above, these are the six conditions of the thesis. Their roles differ: the genus and CM-corner conditions already fix the prime, while the remaining calculations test the structure found there. They should not be counted as six logically independent selection criteria.

For clarity, the walk quantity uses the recurrence

$$
P_0(t)=1,\quad P_1(t)=t,\quad
P_k(t)=tP_{k-1}(t)-2P_{k-2}(t),
\qquad
N_{B_6}=\operatorname{Tr}P_6(B_2(p)).
$$

It is neither $\operatorname{Tr}B_2(p)^6$ nor an Ihara primitive-cycle coefficient.

There is also a spectral characterization of 167 that I derive without imposing the CM-corner requirement: **167 is the unique prime level whose weight-two cuspidal newform orbits have dimensions $(2,12)$**, with the two-dimensional orbit carrying the golden polynomial. The all-prime scope follows from an explicit bound, not from stopping a numerical search. Since $e_2,e_3\in\{0,2\}$ for $p>3$,
$$
\frac{p-13}{12}\le g(X_0(p))\le\frac{p+1}{12}.
$$
At prime level there are no weight-two oldforms from level one. An orbit split $(2,12)$ therefore forces genus fourteen, and the bounds force $167\le p\le181$. The only prime candidates are $167,173,181$. Their exact Hecke factorizations give:

| Level $p$ | Cuspidal orbit dimensions | $N_{B_6}$ | Both CM corners supersingular |
|---|---|---:|---|
| 167 | $(2,12)$ | 144 | Yes |
| 173 | $(4,10)$ | 159 | No |
| 181 | $(5,9)$ | 141 | No |

The $T_2$ characteristic polynomials are squarefree with the displayed irreducible factor degrees, resolving the orbit dimensions in these three cases. At 167 the degree-two factor is $x^2+x-1$, with Fricke sign $+1$; the degree-twelve orbit has sign $-1$, as in §7. This proves the uniqueness statement over all prime levels. **[T for the finite reduction; C for the exact factorizations]** [Split-uniqueness derivation](../../../fresh_derivation/700_moonshine/THEOREM_2_12_split_uniqueness.md)

The CM-corner and spectral arguments therefore characterize the same level in two ways; they are not being counted as statistically independent evidence. The uniqueness result is established mathematics within the stated spectral problem. What remains conditional is its physical use: why the vacuum should realize that orbit split, or equivalently satisfy the proposed geometric requirements, rather than a different spectral architecture.

There is also a complementary CM description: 167 is the first prime inert in all six quadratic fields of discriminants $-3,-4,-7,-8,-11,-19$. This explains its simultaneous access to those small class-number-one CM structures. It is a splitting statement about that specified list, not a probability estimate for the vacuum. **[C]**

### Why the fine-structure calculation points back to 167

The fine-structure calculation tests more than the module's dimensions: it uses the response of this particular operator. The integer $144-7=137$ gives only the leading part of $\alpha^{-1}$. Obtaining the remaining correction is a separate problem; the leading integer is not a reason to set the *level* equal to 137.

For the full spectral response, write

$$
P_p(\beta)=\det(\beta I-B_2(p)),
\qquad
R_p(\beta)=\operatorname{Tr}\!\left[B_2(p)(\beta I-B_2(p))^{-1}\right]
=\beta\frac{P_p'(\beta)}{P_p(\beta)}-H(p).
$$

The proposed closure is $\beta=137+R_{167}(\beta)+\delta$, with $\beta=\alpha_{\rm model}^{-1}$. At level 167, the determinant factors into the constant, golden and degree-twelve sectors, so all three enter the correction. Their contribution is not recoverable from the integer 137 alone. The digit correction $\delta$ comes from the separate eight-constraint construction in §10.

To make the distinction concrete, I compared the same response law at levels 137 and 167, keeping the backbone and digit correction fixed:

| Operator level | Brandt dimension | Fixed point without $\delta$ | Fixed point with $\delta$ |
|---|---:|---:|---:|
| 137 | 12 | $137.002029809709$ | $137.006162786390$ |
| 167 | 15 | $137.031867026726$ | $137.035999084000$ |

Level 137 has no golden quadratic in its characteristic polynomial. Even lending it the level-167 digit correction does not reproduce the comparison value. Conversely, the level-167 resolvent alone is not enough: the digit system supplies the remaining correction. The successful construction is the combination of the backbone, the full response and the specified digit constraints. **[C; I for the electromagnetic identification]**

Notebook 173 repeats the fixed-input comparison at all seventy-four primes $11\le p<400$. Only 167 lies within the stated uncertainty of the thesis's historical target, **2018 CODATA**, $137.035999084(21)$. The nearest competitor is 199, giving approximately $137.036214401486$. This is a test of sensitivity to the operator level with the other inputs held fixed, not a derivation of those inputs or a theorem excluding every alternative construction.

That is why alpha belongs in the level-selection story: the arithmetic conditions locate an operator whose detailed response participates in an electromagnetic closure. The next question is why the same geometry fixes the digit constraints and their values. A nonzero determinant establishes a unique solution once the constraints are specified; it is not, by itself, the physical explanation of those constraints.

### A curve-based route to the level tower

There is a complementary way to organize the same integers: ask whether they can be the local data of one rational elliptic curve. The four inputs are not unnamed fitting parameters. The thesis uses $S=5$ as the hypotenuse of its $(3,4,5)$ cell triple, $\sigma_1=4$ as the Brandt trace and the isotropic FCC frame coefficient, $Z_B=6$ as the cuboctahedron's square-face count, and $\beta_0=11=m_3$ as the matter integer and third $E_8$ Coxeter exponent. The proposal is to impose these as good-reduction point counts at the first four primes:

$$
\#E(\mathbb F_2)=5,\qquad
\#E(\mathbb F_3)=4,\qquad
\#E(\mathbb F_5)=6,\qquad
\#E(\mathbb F_7)=11.
$$

The census in notebook 17 checks 1,277 isogeny classes of conductor below $10^4$ with good reduction at these four primes. Exactly one class matches: $197\mathrm a$, represented by

$$
E_{197}:\quad y^2+y=x^3-5x+4.
$$

For this model, $c_4=240$ and the discriminant and conductor are both 197. Thus the root count of $E_8$ reappears as a Weierstrass invariant, while the conductor supplies the proposed electron level. The census establishes uniqueness of the **isogeny class within its stated range**, not uniqueness among all rational elliptic curves. Removing the point-count requirement at two, three, five or seven leaves respectively six, four, three or seven classes in that same census. Thus each of the four conditions actually reduces the candidate set. **[C; I for the electron identification]**

The same curve then gives

$$
\begin{aligned}
\#E_{197}(\mathbb F_{167})&=156=12\cdot13,\\
\#E_{197}(\mathbb F_{263})&=238=2\cdot7\cdot17,\\
\#E_{197}(\mathbb F_{349})&=370=2\cdot5\cdot(6^2+1).
\end{aligned}
$$

The factors retain their definitions from the finite construction. In $156=Z_A N_+$, twelve is the FCC coordination number and thirteen is the dimension of the $U$-even sector—not the positive index of the indefinite metric. In $238=\sigma_1^{(b)}b\,m_5$, two is the trace of the twelve-dimensional complementary sector, seven is the frustration integer $b=Z_A-S$, and seventeen is the fifth $E_8$ Coxeter exponent, also the Brandt dimension at conductor 197. The tau prescription is $370=\sigma_1^{(b)}S(Z_B^2+1)$: the same complementary trace, the cell's five, and the square of the six-face count plus one. Naming the ingredients does not derive why these particular products are the targets; it specifies the proposal precisely enough to test.

They can be used in the reverse direction, not merely evaluated at primes chosen beforehand. For a prescribed point count $N$, Hasse's bound confines the possible primes to

$$
(\sqrt N-1)^2\le p\le(\sqrt N+1)^2.
$$

Checking every good-reduction prime in these full intervals gives 167 alone for $N=156$, 263 alone for $N=238$, and 349 alone for $N=370$. Together with the conductor 197, this recovers the four-level tower. **[T, C]**

This gives a conditional selection algorithm rather than a separate prime assignment for each particle. The unresolved choice is why the physical system should impose these small-prime counts and target products. The lattice supplies their proposed meaning; point-counting determines their consequences.

### The same curve returns to the Coxeter geometry

The connection to $E_8$ does not stop at $c_4=240$. Its eight Coxeter exponents are

$$
\{1,7,11,13,17,19,23,29\}.
$$

They pair under the Coxeter number thirty:

$$
(1,29),\qquad(7,23),\qquad(11,19),\qquad(13,17).
$$

For the curve, write $a_p=p+1-\#E_{197}(\mathbb F_p)$. The products associated with these pairs are

$$
a_1a_{29}=7,\qquad
a_7a_{23}=9,\qquad
a_{11}a_{19}=-12,\qquad
a_{13}a_{17}=16.
$$

Here $a_1=1$ is the normalization of the associated modular form, not a Frobenius trace at a fictitious prime one. The other entries are genuine prime traces. This matters because the pairing comes from $E_8$, while the numbers being paired come from the curve: the calculation compares two specified structures, rather than searching over arbitrary products. **[C; I for the physical correspondence]**

The last three products contain a particularly useful return to the earlier construction:

$$
\begin{aligned}
9-12+16&=13,\\
9(-12)+9(16)+(-12)(16)&=-156,\\
9(-12)(16)&=-1728.
\end{aligned}
$$

Their sum is the positive-sheet dimension; their second elementary symmetric combination is minus the point count that selects level 167; and their product is minus the Gaussian CM value $j(i)$. Thus the curve introduced through the lattice counts returns both the vacuum target and one of the cosmological corners discussed in §5. These are exact arithmetic identities. Whether the Coxeter pairing is realized by physical states or couplings is the interpretation still to establish.

I also checked whether these products distinguish the curve rather than merely describe it after selection. Within the same conductor-below-$10^4$ census, restricted further to good reduction at the primes entering the pairs, the four ordered products $(7,9,-12,16)$ select $197\mathrm a$ alone even without imposing the four small-prime counts. They also leave only that class after each of the single-count omissions above. The extra good-reduction requirement is explicit: of the six, four, three and seven omission candidates, respectively four, three, two and six are eligible for this pair test. This supplies another bounded arithmetic discriminator, not a statistical independence claim or an explanation of why the physical system should impose those products. **[C]**

There is a related observation using point counts rather than paired traces. The local Euler factors at $s=1$, truncated to the first ten primes, give

$$
\prod_{p\le29}\frac{p}{\#E_{197}(\mathbb F_p)}
=\frac{7\cdot17\cdot19\cdot29}{2^{10}3^3\,23}.
$$

The Coxeter exponents surviving in the numerator sum to $7+17+19+29=72$; their complement in the exponent list sums to $1+11+13+23=48$. The thesis proposes a mass/mixing interpretation of this split, with forty-eight again the $F_4$ root count. The finite product and sums are the computed statements; the split does not itself construct mass and mixing operators, and the cutoff at twenty-nine is part of the prescription. **[C; I]**

The selected tower also has an exact two-pair structure:

$$
\{167,263\}\equiv3\pmod4,\qquad
\{197,349\}\equiv1\pmod4.
$$

The vacuum–muon pair is therefore inert in the Gaussian integers, while the electron–tau pair splits. The former also satisfies the two-CM-corner congruence $p\equiv11\pmod{12}$. This relates the levels arithmetically without requiring their matrices or spectra to embed into one another. **[T; I for the particle labels]**

### What the mass calculation tests independently of the curve

The curve prescription can be compared with the mass equation in §9. Chapter 5 records a census at all seventy-four primes $11\le p<400$. Keeping the muon's base depth, stiffness and digits fixed, only level 263 lies within the measurement's stated uncertainty; the nearest competing level is over 240 quoted error bars away. Under the analogous fixed-input tau test, twenty levels are admissible. The distinction is substantive: the tested muon equation discriminates strongly between levels, while the older tau equation does not. These statements use the experimental reference values recorded in the calculation, not a newly updated data comparison. **[C, conditional on the inputs]**

The later calculation replaces the fixed stiffness by the candidate rule

$$
c_\ell(p)=\frac{H(p)-17}{2}\frac{b_\ell}{144},
\qquad
b_\mu=\frac{144}{13},\quad b_\tau=\frac{305}{18},
$$

where $H(p)$ is the Brandt dimension and $b_\ell$ is the particle's base depth, not the frustration integer seven. At levels 263 and 349, $(H(p)-17)/2$ is respectively three and six. With the particle's base and digits still held fixed, the census below 400 again admits only 263 for the muon. For the tau it reduces the twenty candidates to two: 349 at about $-0.07\sigma$ and 311 at about $+0.41\sigma$. The latter passes the mass tolerance but fails the existing curve prescription: $\#E_{197}(\mathbb F_{311})=339$, not the stated tau target $370$. **[C; I for the stiffness rule and target selection]**

Two numerical details matter when comparing these results. The earlier level-dependent script counted distinct eigenvalues rather than their multiplicities; five competitor levels have repeated roots. Correcting this and rerunning all seventy-four levels preserves the candidate sets above. Separately, changing the electron anchor from $0.51099895069$ to $0.51099895000$ MeV shifts the muon prediction by approximately $-0.062\sigma$. At level 263 both stiffness prescriptions give $3/13$, so that shift comes from the anchor, not the stiffness. Notebook 173 checks both prescriptions with both anchors, using the characteristic-polynomial response to retain multiplicities automatically. **[C]**

I then extended the same level-dependent test to every prime $11\le p<1000$, adding ninety primes without retuning the backbones, digits, electron anchor or reference uncertainties. Across the combined 164-prime census, the muon still admits only 263. The tau admits sixteen levels if half-integer stiffness factors are allowed, or ten when the factor is required to be an integer. Thus the earlier two-candidate result is specific to the range below 400; the tau mass alone does not select its level. **[C; notebook 182]**

The curve condition is stronger than that finite mass scan. For a prescribed point count $N$, the Hasse bound confines every possible good-reduction prime to

$$
(\sqrt N-1)^2\le p\le(\sqrt N+1)^2.
$$

Checking every prime in these windows gives exactly 167 for the vacuum count 156, 263 for the muon count 238, and 349 for the tau count 370. These are exhaustive checks for the specified curve and targets, not merely a search below 1000. The existing mass and curve conditions therefore retain 263 and 349 together, even though the tau's mass-only alternatives increase. **[T for the bound; C for the point counts; notebook 182]**

That is the useful division of work between the two calculations. It is not an input-free derivation: the curve and its target counts, like the mass equation's other ingredients, remain part of the prescription. Nor does exhaustive prime selection for this curve establish global uniqueness of the curve itself or statistical independence of the two tests.

### What persists, and what changes, across levels

The Brandt dimensions at $167,197,263,349$ are respectively $15,17,23,29$. The constant mode persists by the row-sum identity, whereas the golden quadratic occurs at several—but not all—levels. Its presence alone cannot select 167. Nor do the particle modules arise by a proved nesting of their full spectra.

The distinction between level and frequency also matters here. On the level-167 module, the simple spectrum of $T_2$ means that every commuting Hecke operator away from the level is a polynomial in $T_2$. The thesis interprets the frequencies $q=2,3,5,7$ through electromagnetism, strong, weak and gravitational interactions, motivated by ramification in the Gaussian, Eisenstein, golden and discriminant-$-7$ quadratic rings. The polynomial relation is arithmetic; the interaction assignment still needs the corresponding physical couplings. **[T; I]**

### The colour-shell selector composes with the existing electron depth

The electron construction was already present before the colour-shell calculation and should
not be replaced by it. Chapter 7 gives the absolute electron depth by three exact routes,

$$
\boxed{
n_e^{\rm abs}
=Z_A n_c^2-1
=N_{B_6}-(Z_B^2+1)
=2F_{10}-F_4
=107.}
$$

The electron is separately the zero anchor of the relative charged-lepton ladder, and its
Brandt particle level is $p_e=197$, with $H(197)=17$. The prime $107$ has another established
role: it is the third golden-cascade level, with $H(107)=10=T_4$. These are distinct objects;
the shared integer is not permission to identify the electron particle level with the cascade
level.

The collective-closure construction uses the same absolute depth:

$$
N_e=\sigma_1n_e=4\cdot107=428,
\qquad
N_\gamma=\operatorname{lcm}(3,143)=429,
\qquad
N_\gamma-N_e=1.
$$

The new calculation attaches a colour-shell and chirality label to these existing data. For
the Eisenstein norm $N(x,y)=x^2-xy+y^2$, write $r_{A_2}(2p)$ for the number of pairs with
$N(x,y)=p$, equivalently squared $A_2$ root-lattice length $2p$. Then

$$
r_{A_2}(2p)=6\bigl(1+\chi_3(p)\bigr).
$$

Thus $p=3$ produces one ramified six-node hexagon, $p\equiv1\pmod3$ two oriented
hexagons, and $p\equiv2\pmod3$ no norm-$p$ shell. For primes $p>3$, the cyclotomic
Frobenius action on a sixfold winding is $k\mapsto pk\pmod6$, preserving its energy while
either preserving or reversing orientation. This winding statement excludes $p=2,3$;
the shell-count formula includes them.
At the already-derived depth/cascade prime,

$$
107\equiv2\pmod3,
\qquad
107\equiv5\pmod6,
$$

so there is no norm-$107$ $A_2$ colour shell and the winding orientation is reversed. This is
consistent with the earlier sector correction: the vacuum and lepton data are colour-neutral
and inert in the Eisenstein field, while the cubic colour tower belongs inside the node. It is
not a derivation of $107$ from the shell formula—the formula returns zero there—and it does not
identify the sixfold Frobenius phase with the separate period-$143$ collective-closure phase.

At the selected particle/vacuum levels, $167,197,263$ are likewise inert and
orientation-reversing, while $349$ is split and orientation-preserving. At the four force
frequencies $q=2,3,5,7$, the norm-$q$ shell counts are $0,6,0,12$: the strong frequency $3$
is the unique one-hexagon case and the gravity frequency $7$ carries the split double shell.
Chapter 11 receipt 192 checks the shell formula directly at every prime below $400$ and checks
the corrected electron-depth composition in **46/46 assertions**. The exact remaining problem
is to derive the microscopic coupling between this shell/chirality classifier and the existing
lepton, mixing and force operators. **[T/C for the finite arithmetic; I, open for the dynamical
coupling]**

This is the route back to the main argument: rotating geometry motivates a golden cell, the stated arithmetic requirements select a finite vacuum module, and a separate curve construction supplies a candidate level tower. The next question is no longer where the golden field appears, but how its actual heights enter an energy or mass calculation.

*Supporting notebooks: 06–08, 15–17, 19, 24–25, 37, 93–95, 108, 114–118, 133–136, 146, 155–157, 173, 182; Chapter 11 receipt 192.*

## 9. From Heegner heights to chemical potentials

The previous section identifies the finite object and asks why its level should be 167. Here I want to explain what its golden sector contributes beyond two suggestive eigenvalues. The CM discriminants that supply supersingular cells also organise an arithmetic mass ladder, but on opposite sides of a splitting condition. Hartnoll–Yang's chemical potentials let that distinction be read as a change in the same family of local factors.

The central connection is this: **the inert CM discriminants give twists whose central value is forced to vanish; the split discriminants can give Heegner points, whose height ratios are measured by the twisted central values.** The local lepton equation uses the same kind of charged-pair factors, but at a different level and at one Hecke place. The height scale is global; the self-consistent depth is local. The proposed mass interpretation brings these two calculations together without identifying them.

### One newform at two real places

The golden pair is one weight-two newform seen at the two real embeddings of its coefficient field,

$$
K_f=\mathbb Q(\sqrt5).
$$

It defines an abelian surface $A_f$ with real multiplication by $\mathbb Z[\varphi]$. This is a two-dimensional abelian variety, not the elliptic curve describing a cosmology's time torus. The two objects enter the construction in different roles. **[T, C]**

The golden newform has root number $-1$. The reported derivatives at its central zero are nonzero at both real places, approximately $0.8196$ and $1.1167$. If the analytic-rank hypothesis holds, the cited [Kolyvagin–Logachev result](#ref-kolyvaginlogachev1989) gives Mordell–Weil rank two. The numerical derivatives support that hypothesis; they are distinct from the theorem establishing its arithmetic consequence. **[C; T subject to the hypothesis]**

A non-torsion point $P$ then gives a $\mathbb Z[\varphi]$-line. Whether a chosen Heegner point generates the full Mordell–Weil module, or a subgroup of finite index, is an additional question.

### The height makes the two-place structure explicit

Because the real multiplication is self-adjoint for the height pairing, its two real eigenspaces separate the height:

$$
\widehat h(\varphi^nP)
=
h_1\varphi^{2n}+h_2\varphi^{-2n}.
$$

For arithmetic points, $n$ is an integer. The two terms grow and shrink in opposite directions. The regulator of the line spanned by $P$ and $\varphi P$ is

$$
\operatorname{Reg}=5h_1h_2.
$$

These are the identities behind the proposed mass interpretation: a mass squared could be associated with the height component at one real place, while the other place carries the conjugate component. The interpretation is not imposed by the height theorem. **[T; I for mass]**

There is a clear limitation. The observed muon–tau spacing in golden logarithms is not an integer, so the physical ladder cannot simply identify every lepton with an integral power of one rational point. The model extends a one-place expression to real depth. That extension is a modelling step, not a new rational point for every real exponent.

### The CM discriminants divide into two roles

The link to §5 is a distinction in splitting behaviour. For the Heegner construction on $X_0(167)$, the relevant negative discriminants satisfy a splitting condition at 167. By contrast, CM curves reduce to supersingular cells when the level is inert or ramified in the corresponding field.

Thus the same family of CM data enters on two sides: one set supplies supersingular cells, while the split set supplies Heegner points. The thesis reads these as vacuum configurations and matter data. The splitting distinction is mathematical; those physical names are the interpretation. **[T; I]**

[Gross–Zagier](#ref-grosszagier1986) relates the height contribution at each real place to a central derivative and a twisted central value. Suppressing the normalisation factors that are discussed below, the dependence on the discriminant is

$$
\widehat h_\sigma(y_D)
\ \propto\
\sqrt{|D|}\,
L'(f^\sigma,1)\,
L(f^\sigma\otimes\chi_D,1).
$$

The calculations compare both real places. This is why ratios across discriminants are useful: the common place-dependent scale can be separated from the changing point.

### The Heegner multipliers form a modular object

[Gross–Kohnen–Zagier](#ref-grosskohnenzagier1987) organises Heegner divisors into a modular generating series. On the golden line, the multipliers are encoded by a weight-$3/2$ form. The computed coefficients and the independently computed height ratios agree in the stated tests. **[T for the theorem; C for its implementation here]**

Below discriminant magnitude 200, the completed census reports thirty non-torsion points. Twenty-six are unit multiples of the reference point; the remaining four have multipliers involving $\sqrt5$ or two. The later coefficient census includes larger elements. The finite unit pattern should therefore not be read as a claim that every Heegner point is a unit multiple. **[C]**

For the golden newform's sign, the inert-discriminant coefficients vanish. These are among the discriminants whose CM curves become cells of the finite vacuum. This is the precise sense in which the note connects “your universes” with zeros: it is a statement about vanishing Fourier coefficients indexed by those discriminants, rather than zeros of the modular form at the cosmological points. **[T, C; I for the cosmological language]**

The Borcherds-product comparison is a related lead. The previously computed principal-part indices were tested against the same splitting conditions. Their proposed support on the CM configurations belongs to this arithmetic discussion; the product construction itself was not rebuilt in that check.

### What the absolute period does, and does not, settle

The height normalisation was investigated separately from the ratios. The reported real period is

$$
\Omega=7.33267199028673986\ldots,
$$

and it agrees to the stated precision with the ratio built from the central derivatives and the chosen regulator. The calculation was calibrated on elliptic-curve controls. **[C]**

Interpreting that agreement through BSD requires the surface's normalisation, torsion and index bookkeeping. The recorded solution sets the relevant factors to one under the stated assumptions. It is a conditional interpretation of the period agreement, not an unconditional proof that the Heegner point generates the module. **[I, open]**

The electron anchor is another independent issue. An observed mass fixes a product of a height-to-mass conversion and a depth factor. A second absolute datum is needed to separate them. No such datum has yet been supplied.

### Hartnoll–Yang's variables give the same factors another meaning

At an unramified prime $q$, a weight-two eigenform has inverse local factor

$$
1-a_q u+qu^2.
$$

Writing $a_q=2\sqrt q\cos\theta_q$ and $r=\sqrt q\,u$ gives

$$
1-2r\cos\theta_q+r^2.
$$

This is the charged-pair factor used in the conformal primon-gas comparison. The two phases can be described as conjugate imaginary chemical potentials. The local polynomial identity is exact; identifying the systems physically is the interpretation. **[T; I]**

A quadratic twist gives an explicit operation on those phases. At a prime unramified in both the form and the twisting field, $\chi_D(q)=-1$ replaces $a_q$ by $-a_q$, so $\theta_q\mapsto\pi-\theta_q$: the two fugacity phases are shifted by $\pi$ and exchanged. If $\chi_D(q)=+1$, the pair is unchanged. At a prime dividing the fundamental discriminant $D$ but not the level, the twisted local factor is one, so that pair is removed. The explicit $\sqrt{|D|}$ in the height formula remains; the claim is that the *twisted Euler factors* change through these phase shifts and removals.

At a fixed real embedding, Gross–Zagier therefore separates a common response $L'(f^\sigma,1)$ from the $D$-dependent twisted value. Dividing by the reference discriminant $D_0=-20$ gives the measurable arithmetic statement

$$
\frac{\widehat h_\sigma(y_D)}{\widehat h_\sigma(y_{-20})}
=
\frac{\sqrt{|D|}\,L(f^\sigma\otimes\chi_D,1)}
{\sqrt{20}\,L(f^\sigma\otimes\chi_{-20},1)}.
$$

The period and the common height normalisation cancel. In the recorded calculations, the ratios are:

| Discriminants $D$ | Matter-place ratio | Conjugate-place ratio |
|---|---:|---:|
| $-20,-23,-35,-39$ | $1$ | $1$ |
| $-15,-40$ | $\varphi^{-2}$ | $\varphi^2$ |
| $-43$ | $\varphi^2$ | $\varphi^{-2}$ |

Thus the golden rungs can be recovered from the twisted central values without first calculating an absolute height. The exchange of the two columns is the Galois exchange of the chemical-potential sets. The rung labels used for the weight-$3/2$ coefficients are at the conjugate place; their signs reverse when read at the matter place. **[T for the height-ratio identity; C for the table]**

The split/inert distinction also has a precise sign mechanism. For fundamental $D<0$ coprime to 167,

$$
\varepsilon(f\otimes\chi_D)
=\varepsilon(f)\chi_D(-167)
=\left(\frac{D}{167}\right).
$$

An inert discriminant preserves the odd functional equation and forces the central value to zero. A split discriminant gives even parity, allowing—but not guaranteeing—a nonzero value. Notebook 137a checks both real embeddings for all fifteen fundamental discriminants from $-3$ to $-43$: the eight inert cases vanish numerically, and the seven split cases are nonzero. The larger census includes split cases with zero coefficients, so the qualification matters. **[T, C]**

This is the connection I would ask Hartnoll to interpret: the same operation on chemical potentials distinguishes CM data that become vacuum cells from CM data that can carry a nonzero height. At $s=1$, the golden form has its central zero while the Eisenstein factor $\zeta(s)$ has its pole. Reading the height response as a matter order parameter at the photon threshold is my physical proposal, not a consequence of Gross–Zagier alone. The central values here belong to analytically continued $L$-functions, not to a convergent positive thermal trace at that point; in particular, the finite $L'(f,1)$ must not be replaced by the singular logarithmic derivative $L'/L$.

The charged-boson factors and the reciprocal fermionic index are the two constructions in [Hartnoll–Yang, §§6.1 and 6.3](https://arxiv.org/html/2502.02661v2#S6). Their application to this weight-two Hecke system is the comparison being made here, not an assertion that its newforms are their original BKL states.

### The lepton equation is a local self-consistency condition

The mass construction uses a different level for each lepton. Let $d_p=\dim B_2(p)$, and write

$$
Z_p(x)=\operatorname{Tr}\!\left[x(xI-B_2(p))^{-1}\right].
$$

The proposed depth equation is

$$
n_*=b+\delta+c\,[Z_p(\varphi^{n_*})-d_p].
$$

Here $b$, $c$, $\delta$ and the level are specified framework inputs. The electron mass is the anchor. The notebooks certify contraction on stated intervals for the muon and tau equations. **[C]**

The resolvent has the identity

$$
Z_p(x)-d_p
=
\sum_a\frac{u\lambda_a}{1-u\lambda_a}
=
-u\,\partial_u\log\det(I-uB_2(p)),
\qquad
u=x^{-1}.
$$

This supplies the occupation-number reading: the mass sets the depth, the depth sets the hopping weight, and the spectral occupation corrects the mass's own depth equation. Negative eigenvalues give signed contributions, so the finite occupation sum must not automatically be interpreted as an ordinary positive particle-number distribution. **[T for the identity; I for the physical reading]**

The substitution

$$
u=\frac{t}{1+2t^2},
\qquad
t=2^{-s},
\qquad
x=2^s+2^{1-s}
$$

connects the linear determinant to the charged-pair pencil:

$$
\det(I-uB)
=
\frac{\det(I-tB+2t^2I)}{(1+2t^2)^{d_p}}.
$$

For a cuspidal mode, the numerator factor is the four-state charged-fermion index
$1-r e^{i\theta_a}-r e^{-i\theta_a}+r^2$, with signs $+,-,-,+$ for the empty, singly occupied and doubly occupied states. Its reciprocal is the charged-boson factor. The Eisenstein eigenvalue $3$ is exceptional: its quadratic factor is $(1-t)(1-2t)$, not a pair with real cuspidal angle. Notebook 164 reconstructs the finite index and its normalisation directly. **[T, C]**

Differentiation also carries a normalisation and a Jacobian; dropping them would not reproduce the mass equation. With
$D_a=1-\lambda_a t+2t^2$ and $\mathcal N_a=(\lambda_a t-4t^2)/D_a$,

$$
Z_p-d_p=
\frac{\displaystyle\sum_a\mathcal N_a+
4d_p t^2/(1+2t^2)}
{(1-2t^2)/(1+2t^2)}.
$$

For the cuspidal modes, $\mathcal N_a$ is the charged pair's signed occupation. The identity sums over the level's eigenforms at the *single prime two*, whereas a global $L$-function takes one eigenform through *all primes*. Those are different directions through the Hecke data. **[T]**

There is also a positive counting description of the total correction. Regrouping the determinant by primitive directed walk orbits gives, for $x>3$,

$$
Z_p(x)-d_p=\sum_{d\ge1}\frac{d\,\pi_d^{(p)}}{x^d-1},
$$

where $\pi_d^{(p)}$ counts primitive directed orbits of length $d$. The eigenmode contributions can have either sign, while this orbit expansion has nonnegative integer multiplicities. The thesis checks this regrouping separately for the lepton levels and for the vacuum level 167. It makes the common content concrete: both the lepton correction and the spectral part of $\alpha$ are sums over the same kind of walk orbit, at their respective levels and costs per transition. These graph transitions are distinct from the involutive symmetry operations of §2. The base, stiffness and digit term are not supplied by that regrouping. **[T, C]**

### The scale is global; the rung is local

In the proposed height interpretation, write
$m_\ell^2=\mathcal C\,h_1\varphi^{2n_\ell}$, with $\mathcal C$ the height-to-mass conversion. The factors come from different calculations:

| Quantity | Arithmetic input | Role |
|---|---|---|
| $h_1$ | Golden form at level 167, central derivative and twisted value, all places | Reference height scale |
| $n_\ell$ | Resolvent at the particle's level, Hecke place two | Self-consistent displacement along the ladder |
| $\mathcal C$ and the electron offset | Absolute mass–height matching | Physical anchoring, not fixed separately by $m_e$ |

This is not an equation identifying the local occupation with a Heegner height. It is a proposed assembly of a global scale and a local depth, each expressed through the same kind of local factors. The unestablished step is their physical matching, not the existence of either arithmetic construction.

The local response to a chemical phase is already calculable. Holding $b,c,\delta$ fixed and writing $F_n$ for the derivative of the fixed-point map,

$$
\frac{\partial n_*}{\partial\theta_a}
=
-\frac{2\sqrt2\,c\,x\sin\theta_a}
{(x-\lambda_a)^2(1-F_n)}.
$$

So changing a phase moves a mass rung by a definite susceptibility. Chapter 7 also checks matrix-deformation responses; these are local sensitivities, not a derivation of physical mass running. **[T for the identity; I for the mass interpretation]**

The finite departure from the Kesten–McKay average is encoded by traces such as $\operatorname{tr}B$ and $\operatorname{tr}B^2$. Those are exactly the finite details the mass equation retains. That is why the comparison is relevant to the masses, rather than merely another representation of the same determinant.

### Why the golden era map is suggestive

The inverse golden branch of the BKL era map has the Fibonacci matrix

$$
M=\begin{pmatrix}
0&1\\
1&1
\end{pmatrix}.
$$

At its golden fixed point, its automorphy factor satisfies

$$
j(M^n,1/\varphi)=\varphi^n.
$$

The inverse factor is therefore the hopping law $u=\varphi^{-n}$. Its absolute square gives the Jacobian magnitude at that point. This supplies a half-density interpretation of the amplitude-to-density step. **[T for the identities; I for hopping as a half-density]**

The distinction between pointwise density and cylinder measure is explicit. The all-ones cylinder of $n$ eras has length $1/(F_{n+1}F_{n+2})$, whereas the Jacobian magnitude at the golden point is exactly $\varphi^{-2n}$. Their ratio is not one. Continuation along the hyperbolic one-parameter subgroup through $M^2$ gives the same automorphy identity at real depth; it does not produce a rational point for each real $n$.

This also writes the two-place height as
$h_1 e^\ell+h_2 e^{-\ell}$, where $\ell=2n\log\varphi$ and $u=e^{-\ell/2}$. Its minimum is $2\sqrt{h_1h_2}$ at
$n_0=\tfrac14\log_\varphi(h_2/h_1)$. Thus the previously discussed floor and crossing rung have a geometric expression, but no particle is thereby assigned to that minimum. **[T for the identities; I for the physical reading]**

The place and weight choices have also been tested. Under the proposed integer-stiffness law $c=k b/144$, the recorded muon comparison favours place two over the tested places $3,5,7,11,13$. Replacing the hopping factor by its square requires a very different stiffness. These are conditional comparisons with the observed mass, not a derivation from the billiard. For the tau, the simple integer choice $k=6$ gives $c=305/432$, whereas the older $33/46$ was calibrated to reproduce the central value. Chapter 7 receipts 92–94 and the corrected census in §8 distinguish that calibration from the integer-rule prediction.

### What this contributes to the digit system

There is a second use of chemical potentials in Chapter 6, and it bears directly on the determinant discussed next. On the electron curve $E_{197}$, the phases at the first three good primes are $\theta_2=3\pi/4$ and $\theta_3=\theta_5=\pi/2$. Their doubled phases give $-i$ and $-1$, explaining the appearance of fourth-root evaluations in the digit polynomial $g$. They do not generate its mod-three rows. Those come from the other modular corner, the order-three subgroup at $\rho$. Together the two corner character systems give the six value constraints; the derivatives $g'(\pm1)$ supply the two remaining moments. **[T, C for the phase and character identities; I for their physical assignment]**

The digit correction itself also has a precise place in the gas description. At level 167, put $z=\alpha^{-1}$ and $\nu=\log z$. The existing effective potential is

$$
\mathcal A(\nu)=e^\nu-(137+\delta)\nu
-\log\det(I-e^{-\nu}B_2(167)).
$$

Its stationary equation is
$z=137+\delta+\operatorname{Tr}[B_2(167)(zI-B_2(167))^{-1}]$.
Equivalently, writing the determinant in the $zI-B$ form, $\delta$ shifts the coefficient of $\log z$ from $122$ to $122+\delta$. This is the established sense in which the digit term changes the charge conjugate to the scale. It is not an additional local occupation obtained by dropping the shift into the resolvent. **[T for the identities; I for the effective interpretation]**

These results narrow the remaining question. The chemical potentials explain part of the evaluation geometry; the modular corners organise the rows; Gross–Zagier relates twisted central values to height ratios; and the determinant supplies the spectral response. There is also a concrete arithmetic route to the two derivative moments: the thesis's thermal and electron-depth prescriptions fix the two coefficient directions left by the six corner values. Section 10 gives this calculation, and a separate test of whether the coefficient positions can themselves be selected.

The question I would put to you and Hartnoll is whether a boundary state or charge observable explains those coefficient assignments and the six corner values together. The arithmetic connection exists; its physical selection remains to be established. Separately, the integer electron depth $107$ does not fix the absolute origin of the Heegner ladder: the height-to-mass conversion and the offset discussed above remain distinct inputs.

*Supporting notebooks: 63, 65–69, 97, 103–111, 137–164, 170–171 and 174; canonical Chapter 6 §6.4.6 and receipts 15–19; Chapter 7 §7.3.1b–c and receipts 92–94. All nineteen original links, their calibration controls, failed alternatives and numerical details remain in original §2d of the detailed record.*

## 10. Numerical proposals and their inputs

The numerical proposals bring the preceding constructions together. I separate the inputs from their consequences here: which values were calibrated, which follow from specified arithmetic rules, and which physical identifications remain open.

### The three layers of the fine-structure construction

The first layer is the framework's walk-based backbone:

$$
\beta_{\mathrm{base}}=144-7=137.
$$

The second adds the matrix resolvent. Its fixed point, without the digit correction, is approximately $137.031867$. The third adds $\delta$:

$$
\beta_*
=
137+\delta+
\operatorname{Tr}\!\left[B(\beta_*I-B)^{-1}\right],
\qquad
\alpha_{\mathrm{model}}=\beta_*^{-1}.
$$

The correction uses the eight coefficients

$$
(c_1,\ldots,c_8)=(1,-2,16,-8,-97,113,35,-26),
\qquad
\delta=\sum_{k=1}^{8}\frac{c_k}{240^k}.
$$

They are the unique solution of the chosen eight-constraint system, whose determinant is $-768$. Uniqueness after choosing the system is an algebraic fact; selecting its right-hand side is the least-derived input. **[T for the algebra; open for the selection law]**

The resulting value is $137.03599908399999785\ldots$. The alpha fit targets **2018 CODATA**, $137.035999084(21)$, not CODATA 2022. Reconstructing the calibrated vector through the identities below is a consistency result, not an independent prediction of that same measurement. Numerical precision of the fixed point is also distinct from experimental precision.

The corner construction in §5 explains a structure in the rows of the constraint matrix: they can be organised through the characters associated with the two modular stabilisers. It does not derive the eight right-hand integers. The tests of corner theta series and alternative digit constructions that failed are retained in the record.

### Where the two determinants come from

The response determinant and the digit determinant play different roles. For the response, start with the finite hopping kernel $K(u)=I-uB$, where $u=1/\beta$. Then

$$
\mathcal D(u)=\det(I-uB)=u^{15}P_{167}(u^{-1}),
\qquad
-u\,\partial_u\log\mathcal D(u)
=\operatorname{Tr}\!\left[\frac{uB}{I-uB}\right].
$$

This is the same resolvent that enters the closure. Expanding about $u=0$ gives the closed-walk traces; the determinant packages them into one finite polynomial. Its origin is the chosen hopping operator, not a scalar number inserted to obtain alpha. At level 167, $\det B=-27$; this is distinct from both the variable determinant $\mathcal D(u)$ and the $-768$ below. The auxiliary determinant action discussed in §3 reproduces this response, while its microscopic physical origin remains a separate question. **[T, C; I for the action's physical interpretation]**

For the digits, put $g(z)=\sum_{k=1}^{8}c_kz^k$. The matrix $A$ is obtained by applying eight linear functionals to the coefficient vector:

| Functional | Coefficient of $c_k$ in its row | Prescribed value |
|---|---|---:|
| $g(1)$ | $1$ | $32$ |
| $g(-1)$ | $(-1)^k$ | $122$ |
| $g'(1)$ | $k$ | $243$ |
| $g'(-1)$ | $k(-1)^{k-1}$ | $-625$ |
| $\operatorname{Re}g(i)$ | $\operatorname{Re}(i^k)$ | $-145$ |
| $\operatorname{Im}g(i)$ | $\operatorname{Im}(i^k)$ | $-147$ |
| $\sum_{k\equiv1\ (3)}c_k$ | $\mathbf1_{k\equiv1\ (3)}$ | $28$ |
| $\sum_{k\equiv2\ (3)}c_k$ | $\mathbf1_{k\equiv2\ (3)}$ | $-125$ |

With slots $k=1,\ldots,8$ and this row order, direct calculation gives $\det A=-768$. Thus the determinant comes from the evaluation-and-derivative matrix itself. Its value is independent of the right-hand column. The fourth-root evaluations and the mod-three projectors are the corner-character construction explained in §5; the two derivatives supply additional moments. They are not eight unrelated numerical constraints, but neither are all eight rows obtained from the electron curve's Satake phases: those doubled phases generate the order-four part, while the order-three data use the other modular corner.

There is a useful direct explanation of uniqueness. If all eight functionals vanish, then $g$ has double zeros at $1,-1$, simple zeros at $i,-i$, and zeros at the two primitive cube roots of unity. Hence

$$
(z^2-1)^2(z^2+1)(z^2+z+1)\mid g(z).
$$

The divisor has degree eight and nonzero constant term. Since $\deg g\le8$ and $g(0)=0$, necessarily $g=0$. This explains why the matrix is invertible, without merely quoting its determinant. The specific value $-768$ additionally depends on the displayed basis and row normalization. **[T, C]**

The right-hand values are expressed in the thesis as

$$
(2^5,\ \sigma_1\sigma_3+1-H,\ n_c^5,\ -S^4,\
-(Z_A^2+1),\ -n_cb^2,\ \sigma_1b,\ -S^3).
$$

At level 167 these evaluate to the table's entries, and solving $Ac=\mathrm{rhs}$ gives the eight displayed digits exactly. The calculation therefore has two distinct claims: the corner functionals explain the form of $A$, and the chosen geometric and walk expressions supply its right-hand side. The remaining physical selection question concerns why those expressions, moments and normalizations are required together—not whether the resulting linear system has a unique solution.

### Testing whether the corner data select the moments

To test what the corner data actually select, notebook 101 identifies the two directions invisible to the six corner-value rows. With all six values fixed at their prescribed numbers, the general integer freedom is

$$
g(z)\longmapsto g(z)+z(z^4-1)(z^2+z+1)(a+bz),
\qquad a,b\in\mathbb Z.
$$

This changes neither $g(\pm1)$, $g(i)$ nor the mod-three sums. It changes the derivative moments by

$$
\Delta g'(1)=12(a+b),\qquad
\Delta g'(-1)=4(a-b).
$$

The corner geometry therefore identifies where the missing information lives. It does not itself require $g'(1)=243$ and $g'(-1)=-625$. The associated change in the evaluation at $1/240$ changes alpha, although the backbone, Brandt operator and all six corner values remain fixed.

Notebook 174 makes this finite. Requiring integer coefficients in the balanced interval $-120\le c_k<120$ leaves **7,645** vectors with those same six values. Every one has the same even coefficient sum and therefore belongs to the integer $D_8$ sublattice of $E_8$. Six also have the stated norm squared $24404$. For example,

$$
(1,-3,15,-9,-97,114,36,-25)
$$

preserves all six corner values, but its moments are $(255,-629)$ and its alpha fixed point is approximately $137.035981654645$. This is a counterexample to selection by the corner values and lattice membership alone, **not** to uniqueness after all eight equations are imposed. **[T, C]**

The proposed moments do have concrete arithmetic content. Starting at a vertex of the three-regular Brandt graph, there are $3^5=243$ five-step open walks; on the five-regular icosahedron there are $5^4=625$ four-step open walks. I checked these directly. The question is why these two counts—with those walk lengths, the relative sign and the stated normalization—must be the moments of the same digit polynomial. The alternative walk-polynomial expressions for the digits also reproduce them at the actual Brandt moments; that is a genuine agreement of explicit prescriptions, but still leaves their physical selection to explain.

Only the thesis vector in this bounded two-parameter family satisfies the recorded 2018 alpha interval. Since that is the calibration target, this is a consistency check, not independent validation. The depth prescriptions provide a second way to recover the vector, without consulting alpha during the calculation, as follows. **[C]**

### The depths, the corner determinant, and the remaining selection

Chapter 5 gives the relevant quantities directly on the operators. The golden pair has eighth power sum $L_8=47$, and the electron-level traces give
$n_e=2\operatorname{tr}(B_2(197)^2)+\operatorname{tr}B_2(197)=2(53)+1=107$.
Here 197 is the electron's level, while 107 is the proposed depth. At the vacuum level, $T_{47}=7I$ on the golden sector: the thermal prime also returns the frustration integer subtracted in $144-7$. Notebook 175 verifies these identities directly. **[T, C for the arithmetic; I for the physical assignments]**

There is an actual corner Gram determinant behind the depth relation:

$$
G_{\rm corner}=
\begin{pmatrix}2&1\\1&84\end{pmatrix}
=
\begin{pmatrix}2&1\\1&n_e-(L_8-1)/2\end{pmatrix},
\qquad
\det G_{\rm corner}=2n_e-L_8=167.
$$

The full rank-four lattice has determinant $167^2$. The block in Chapter 5's Weil construction is integrally equivalent to this one. These Gram determinants are distinct from the hopping determinant $-27$ and the digit-constraint determinant $-768$. Writing the Gram block in depth variables is exact, but does not independently select those physical depths.

The link to the digit system is the pair of existing prescriptions

$$
c_5=-(\sigma_2+L_8)=-97,\qquad
c_8=-\sigma_1^{(b)}(e_1\sigma_1+1)=-26=2n_e-240.
$$

On the corner-preserving family above, $\Delta c_5=a$ and $\Delta c_8=b$. Fixing these two coefficients therefore removes both freedoms. Solving the six corner-value equations with these two coefficient equations recovers the entire vector and then gives $g'(1)=243$, $g'(-1)=-625$, without supplying either derivative value. The coefficient-row system has determinant $8$; converting its last two independent conditions to the derivative conditions contributes a determinant $-96$, giving $-768$. The level relation $2n_e-L_8=167$ alone fixes only one direction; both individual depth assignments are needed. **[T, C]**

The determinant itself can also be derived from the corner geometry. Values and first derivatives correspond to remainders modulo $(z-1)^2$, $(z+1)^2$, $z^2+1$ and $z^2+z+1$. Their six pairwise resultants are $16,4,9,4,1,1$, whose product is $2304$. Converting the cube-root remainder to the two mod-three coefficient sums divides by three; the displayed row ordering supplies the minus sign. Thus $\det A=-2304/3=-768$. This explains the number without first naming it as $48\times16$. That factorisation alone does not establish a binary-octahedral action on the constraint space. **[T, C; notebook 176]**

I also tested the coefficient positions rather than assuming them. Keeping the six corner values and placing $-97$ and $-26$ in every ordered pair of distinct slots gives 56 systems: 16 inconsistent and 40 with integer solutions, five within the balanced bounds. The thesis placement is not selected by those conditions alone. It is, however, the **unique minimum of the squared digit norm among all 40 integer solutions**: $24404$, against $29160$ for the next solution.

This gives a concrete variational lead: the two depth-derived coefficient values, together with the corner values and a least-norm condition, select the original slots, digits and moments. The least-norm condition is an exploratory hypothesis, not a principle derived from the cell action. Without the two coefficient-value conditions, least norm gives a different vector, as notebook 174 already shows. The physical task is now specific: explain both the imposed values and why this norm, in this digit basis, should be minimized. Recovering the calibrated alpha value does not by itself establish that principle.

### From the digit norm to field actions

The least-norm result suggests testing actions built from the existing geometry. The golden fold and, separately, the Coxeter construction in Chapter 4 give symmetric eight-dimensional operators satisfying $M^2+M-I=0$. For each construction, minimizing $\|(3I-M)c\|^2$ over those same 40 solutions selects the thesis digits uniquely. These tests use the existing coordinate conventions, without a rotation chosen to improve the result. **[C; notebook 177]**

The spectral exchange $M\mapsto-I-M$ gives a particularly simple identity:

$$
(3I-M)^2+(4I+M)^2=27I.
$$

Thus an equally weighted pair of these positive squares gives exactly $27\sum_k c_k^2$. For the Coxeter construction, each square separately selects the same digits, so every positive relative weighting does too. The coefficient values remain essential: removing them and minimizing with only the six corner conditions selects a different vector. **[T, C]**

The thesis offers a second route that does not try to put all eight coordinates into one golden pair. Before averaging to fifteen cells, it retains 240 root channels. Its existing structure factor supplies the linearized amplitude map $\psi_r=r\cdot c$. Writing the roots as rows of $X$, the exact second-moment identity is $X^TX=60I_8$. The previously discussed mirror-momentum product is 16 on every root, so its proposed quadratic mode action pulls back to

$$
S_{\rm mirror}[Xc]=\frac12\,c^TX^T(16I_{240})Xc
=480\sum_k c_k^2.
$$

There is also a literal graph-square realization: on the 56-regular root graph, $AX=28X$, so $X^T(56I-A)^2X=47040I_8$. Both positive actions therefore select the same digits under the stated constraints. In the existing partition into fifteen sets of sixteen, averaging annihilates $X$ exactly: these amplitudes are internal modes, not one scalar average per cell. This supplies an explicit root-level field map, while explaining why the fifteen-dimensional scalar comparison misses it. **[T, C; notebook 178]**

The golden exchange itself is already present in the two-step Hecke operator $T_4=B_2^2-2I$, which restricts to $-I-M$. Its constant eigenvalue is seven, however, so a Ward-zero two-step operator is $7I-T_4$, not $3I-T_4$. The corrected square pair is $75I+8M$ rather than $27I$; it still selects the thesis digits in both eight-dimensional constructions. **[T, C]**

Taken together, these are two routes to the same conditional selection. With the six corner values $(32,122,-145,-147,28,-125)$ and the two values $-97,-26$ fixed, but their coefficient positions left open, both the golden-operator action and the root-channel action uniquely select

$$
c_*=(1,-2,16,-8,-97,113,35,-26)
$$

from all 40 integer placement solutions. The selected slots are $(5,8)$, and the moments $g'(1)=243$, $g'(-1)=-625$ follow rather than being imposed. This agreement survives the Ward correction described above. **[C; notebooks 176–178]**

These are not two independent physical derivations: they share the same corner/depth inputs, and the root-channel actions reduce exactly to positive multiples of the digit norm. I would distinguish these finite constructions from a derivation of your interacting scalar theory. Identifying the digit coefficients with the linearized root amplitudes, choosing the physical kernel, and imposing the corner and depth-derived values remain assumptions. The root geometry now explains how the digit norm can arise in a field action; it does not yet explain why the physical field is restricted to that sector and those constraints.

### Masses and magnetic moments

The next question is whether this arithmetic does more than reproduce the electromagnetic coupling. The lepton construction uses the same spectral response, but at each particle's own level. In §9 the mass fixes a hopping weight, and the resulting occupation sum corrects the depth that set that weight. With the electron mass as the scale, the closing step is

$$
n_\ell=\log_\varphi(m_\ell/m_e),\qquad
m_\ell=m_e\varphi^{n_\ell}.
$$

Here the muon and tau depths are both measured relative to the electron; the tau backbone is not an additional displacement above the muon. The inputs to the newer stiffness proposal are

| particle | level $p$ | depth backbone $b$ | integer $k$ | stiffness $c=kb/144$ |
|---|---:|---:|---:|---:|
| muon | 263 | $144/13$ | 3 | $3/13$ |
| tau | 349 | $305/18$ | 6 | $305/432$ |

The base-240 corrections are retained from the mass construction: the muon digits are $(0,-1,-22,35,9,-85,-53,116)$ and the tau digits are $(0,-21,-34,-49,89,-103,-116,86)$. With $m_e=0.51099895000$ MeV, the fixed points give

$$
m_\mu=105.6583753573\ldots\ {\rm MeV},\qquad
m_\tau=1776.8515388986\ldots\ {\rm MeV}.
$$

The tau value makes the distinction between calibration and prediction concrete. The older stiffness $33/46$ was chosen to reproduce the reference central mass and gives $1776.8599976007\ldots$ MeV. Replacing it by the integer-rule value $305/432$ lowers the result by approximately $8.46$ keV. This is a conditional numerical prediction of the proposed rule, with the other inputs held fixed—not a parameter-free mass derivation. The muon stiffness already obeys the rule exactly; the remaining physical question is what selects the integers three and six. **[C; I for the stiffness rule; Chapter 7 receipt 92]**

The level tests have a similarly precise role. Changing the prime while retaining a particle's backbone, digits and stated stiffness prescription tests whether that assembled equation distinguishes its assigned level. In the extended census of §8, the integer-stiffness mass test retains 263 alone for the muon but ten possibilities for the tau; imposing the existing curve targets leaves 263 and 349. This tests the construction's consistency without deriving all its inputs together. Nor does the alpha digit-selection result above automatically select these different lepton digit arrays.

**The magnetic moments use the same spectrum in a different way.** The mass equation closes a logarithmic depth; here the iterated variable is the anomalous moment itself, $a_\ell=(g_\ell-2)/2$. Let $P_p(u)=\det(I-uB_2(p))$. Its logarithmic derivative gives the response

$$
\mathcal R_p(u)=-u\frac{P_p'(u)}{P_p(u)}
=\operatorname{Tr}\!\left[uB_2(p)(I-uB_2(p))^{-1}\right].
$$

Starting from the Schwinger value, the proposed closure is

$$
a_\ell=\frac{\alpha}{2\pi}
\left[1+\frac{\mathcal R_p(a_\ell)+\delta_{\ell,g2}}{144}\right].
$$

The correction therefore has two parts: the level's spectral response and a particle-dependent source $\delta_{\ell,g2}$, distinct from the mass digits above. Clearing the determinant denominator gives

$$
uP_p'(u)+\left[\mu u-(144+\delta_{\ell,g2})\right]P_p(u)=0,
\qquad
\mu=\frac{288\pi}{\alpha},\qquad u=a_\ell.
$$

The resulting degrees are 18, 24 and 30 at levels 197, 263 and 349. This gives a precise comparison with the loop formulation: once its inputs are fixed, the construction specifies a root of a finite polynomial over $\mathbb Q(\alpha,\pi)$, rather than a truncated series. Whether that polynomial represents the QED amplitude or its resummation remains open. **[C for the polynomial construction; I for its physical assignment]**

**What fixes the source terms?** Chapter 7 supplies the arrays explicitly:

$$
\begin{aligned}
\delta_{\ell,g2}&=\sum_{k=0}^{7}\frac{c_{\ell,k}}{240^{k+1}},\\
c_e&=(-53,97,60,87,52,14,-45,94),\\
c_\mu&=(134,-85,19,6,59,90,-70,9).
\end{aligned}
$$

There is a concrete arithmetic connection at the leading slot. The electron carries its own two-step walk count, $-53=-\operatorname{Tr}B_2(197)^2$. The muon carries $134=\operatorname{Tr}B_2(167)^4-144=278-144$, also the pion's first mod-three constraint in the spectrum derivation. I read these as an electron self-response and a muon coupling to the hadronic sector. The equalities are exact; the physical reading, and the selection of the remaining digits, are not consequences of those equalities. The source engine supplies these arrays rather than deriving them through the mass-sector constraint solve. **[C for the identities; I for the source prescription]**

With the historical input $\alpha^{-1}=137.035999084$, the roots are

| particle | fixed-input root $a_\ell$ | comparison or prescription |
|---|---:|---|
| electron | $0.001159652181280000\ldots$ | reproduces the stored reference $0.00115965218128$ to its quoted digits |
| muon | $0.001165920590000000\ldots$ | differs by approximately $-2.0\times10^{-11}$ from the stored comparison $0.00116592061$ |
| tau | $0.001161438803663874\ldots$ | no fitted tau array: $\delta_{\tau,g2}=0$ |

The electron reproduces the stored reference to its quoted digits; the muon retains the small offset shown in the table. Higher computational precision—“247 digits” or “800-bit precision” in the record—does not increase experimental confirmation or independent predictive accuracy. For any chosen target $a$, the equation can be inverted to supply $\delta=\mu a-144-\mathcal R_p(a)$. An accurate root therefore cannot, on its own, establish an independent origin for the digits or adjudicate hadronic vacuum polarization. **[C; Chapter 7 receipts 09 and 85; correspondence notebook 183]**

**Why set the tau source to zero?** Two arithmetic distinctions motivate the choice. At $349\equiv1\pmod{12}$ neither of the special curves $j=0,1728$ is supersingular: the framework's chiral-vertex counts at the three lepton levels are $(2,4,0)$. The imaginary quadratic fields $\mathbb Q(\sqrt{-H(p)})$ give a second distinction: their discriminants $(-68,-23,-116)$ have symbols $(+1,+1,-1)$ at the vacuum prime 167. The tau alone is inert there among these three choices. Chapter 7 uses these distinctions, together with the degree-ladder reading, to motivate a vanishing extra source. They do not by themselves prove that every magnetic-moment source must vanish. **[C for the counts and symbols; I for the zero-source rule]**

Importantly, zero source does not mean zero spectral correction. At the tau root, $\mathcal R_{349}(a_\tau)=0.00360440585\ldots$, so the predicted moment is not simply $\alpha/(2\pi)$. The tau value is a conditional prediction of the selected level, coupling and zero-source rule, without a fitted tau magnetic moment.

The action-level question is particularly concrete here. On the pole-free positive branch the same equation is the stationarity condition of

$$
\mathcal A_{g2}(u)=\log P_p(u)+\mu u-(144+\delta_{\ell,g2})\log u.
$$

The three computed roots are local minima. Writing this potential is an exact reformulation, not yet a microscopic derivation of its source or an electromagnetic vertex. That is the missing connection I would like to understand: can a common cell action select these particle-dependent sources while retaining the finite determinant response? The separate loop-coefficient comparisons belong to Chapter 9; convergence of this polynomial closure alone does not derive continuum QED renormalization.

I keep the hadron results separate from these lepton closures. Some backbone integers also have exact walk expressions—for example, $34\,Q_b'(1)=34\times54=1836$ for the proton backbone—but the stated hadron backbones are the nearest integers to measured mass ratios. Their arithmetic realization is worth explaining; it is not an independent prediction of the measured masses.

What I would most value from an action-level treatment is therefore not another fit: it is a reason for the particle-dependent levels, stiffness integers and source terms to appear together. That would connect the finite calculations to a mass mechanism rather than leave the mechanism inferred from their outputs.

### Two cosmological comparisons

There are two places where the construction meets your cosmology particularly directly: the light-neutrino masses and primordial tensor modes. The first is a compatibility; the second is a disagreement. I would not want the numerical agreement in the first to obscure the sharper test in the second.

**Neutrinos.** The thesis proposes normal ordering with $\sum m_\nu\approx0.06$ eV. Your [CPT-symmetric-universe paper with Latham and Kieran](https://arxiv.org/abs/1803.08928) predicts a massless lightest neutrino. On the normal-ordering branch, imposing $m_1=0$ and using the measured splittings adopted in notebook 36 gives

$$
m_2=\sqrt{\Delta m_{21}^2}\approx0.00868\ \mathrm{eV},
\qquad
m_3=\sqrt{\Delta m_{32}^2+\Delta m_{21}^2}\approx0.05030\ \mathrm{eV},
$$

and hence $\sum m_\nu\approx0.05898$ eV. That explains why the two numbers are close: the thesis value lies near the minimal normal-ordering sum. It does not establish that my construction selects an exactly massless state, or derives the Majorana character predicted in your model. The measured splittings are inputs here, not outputs of the Brandt matrix.

**Primordial tensors.** Here the thesis makes a different proposal:

$$
r=\frac{S^2}{n_c^6}=\frac{25}{729}\approx0.0343,
\qquad S=5,\quad n_c=3.
$$

Your model predicts no primordial long-wavelength gravitational waves. If the thesis fraction is the primordial tensor-to-scalar ratio, these are genuinely different observational claims. For a dated reference point, the [2021 BICEP/Keck analysis](https://arxiv.org/abs/2110.00483) reported $r_{0.05}<0.036$ at 95% confidence under its stated cosmological and foreground assumptions. The proposed value lies just below that historical limit; this is not a statement about its status under later data combinations.

The unresolved step is not the fraction's arithmetic but its identification with a primordial power-spectrum ratio: I have not derived the tensor spectrum, its scale dependence, or the matching to an observational pivot. Once that identification is specified, a sufficiently strong upper limit below $25/729$ would reject this proposal under the matching assumptions. Unlike the neutrino comparison, this is a place where agreement with your cosmology cannot simply be claimed.

Two further numerical relations belong alongside these comparisons, but have a different status. The Planck-depth relation is a postdiction:

$$
m_{\mathrm{Pl}}\approx m_e\varphi^{107}\sqrt{\frac{27}{25}}.
$$

It connects the electron scale to the proposed gravitational depth, but the residual fractional-depth discrepancy remains; the attempt to make the measured Planck mass an exact arithmetic origin did not succeed. The baryon-asymmetry proposal uses the thermal depth $47$ discussed earlier:

$$
\eta_B=\left(\sigma_1+\frac{n_c}{4Z_A}\right)\varphi^{-47}
=\left(4+\frac{3}{48}\right)\varphi^{-47}
\approx6.115\times10^{-10}.
$$

The recurrence of that depth is why I include the expression, alongside its numerical proximity to the inferred baryon abundance. A baryogenesis calculation would still need to supply the production dynamics, the sign of the asymmetry, and its survival through the thermal history. Could your leptogenesis mechanism give this thermal-depth expression a physical interpretation, or does it expose a reason the comparison fails?

*Supporting notebooks: 22, 26–31, 36, 46, 92, 98–101, 137–160, 174–178. Original §§5, 7b and 8b retain the complete input lists and comparisons.*

## 11. What I would most like you to examine

The reason for putting these calculations together is to ask whether their shared structure can acquire a physical mechanism. The finite operator, its symmetries and the arithmetic relations are explicit enough to test. The harder question is whether the proposed substrate selects them, and whether they survive the passage to an interacting field theory and a cosmology. Your work gives me specific places to ask that question, rather than treating numerical agreement as the end of the argument.

### Can the finite square support the interacting theory?

Sections 2–3 give nontrivial admissible observables and transitions, kinetic and determinant actions, and a finite auxiliary-square candidate with explicit cubic and quartic vertices. Its spatial FCC limit recovers a Gram numerator, but the bare Brandt spectral vertices do not admit that momentum interpretation in general. Could a physical four-dimensional parent select the candidate response and protect its relative coefficients? Formal nilpotent symmetry and constant-mode decoupling alone leave that question open.

This is the first place I would value your judgment: is the finite construction a useful setting in which to test that mechanism, or is there a structural obstruction before one reaches the continuum limit?

### Can the boundary comparison become a variational statement?

Sections 4–5 supply both a nodal comparison and a finite Gaussian calculation: the golden sector vanishes on the specified cells, and its covariance survives the tested boundary operations. To connect this result to your boundary problem requires a map from the graph variables to the cosmological fields and an action under which their admissible variations can be compared. A Dirichlet condition and vanishing canonical momentum are distinct conditions; the map would have to account for that distinction.

The floor question in §6 is part of this, not an alternative name for your continuation through the bang. The ECKS comparison now specifies a coefficient conditional on the comoving spin-carrying density, and the shear calculation separates a surviving mean bounce from an admissible shear-free boundary. What could select that density and those boundary data from the proposed substrate? The effective equations do not derive them, and a stationary cut does not forbid continuation. Nonlinear backreaction, stability and higher-spin boundary conditions remain beyond what I have established here.

The sheet construction now includes reflected tetrahedra, an axis-conditioned face-to-Brandt map, and an explicit effective phase free energy with a height mode that softens at the chosen extremality threshold. The next question is not whether such a model can be written, but whether its couplings can be justified microscopically and its boundary fields can reproduce the protected covariance. Can that completion make the sheet an admissible cosmological or horizon boundary? The unit-lapse diagnostic shows why mirror parity alone is insufficient. The spinor and CT lift in §7 is a further question, not an assumed consequence.

### What would turn the geometric flow into gravity?

Section 6 separates a proposed gravitational scale, checked finite channel data, and candidate dynamics. The static $K$-linear Hecke-equivariant eight- and four-dimensional reductions are excluded, and the tested channel diagonal fails the local scalar source relation. These are restrictions on particular constructions, not a no-go theorem for emergent gravity. The sourced graph has now been tested under an explicit edge-lift prescription, and the pressure–volume model gives a conditional local route from quadratic mode energy to tetrahedral compression. The next step is to justify and connect those two prescriptions, rather than to begin with an unspecified source.

The covariant effective action in §6 supplies field equations and a conservation test, but it includes the Einstein term rather than deriving it from the graph. The microscopic connection still needs a derivation of the source map, mobility and energy normalization, a depth-to-flow relation, and a continuum tensor geometry with conserved stress and Bianchi identities. The physical-strength flow test makes the normalization issue concrete: inserting the golden coupling directly into the order-one numerical flow does not resolve a change. A spatially coupled cell action must also connect the independent jitterbug and sheet-height coordinates and produce the propagating band and causal metric needed to distinguish a horizon from terminal rank loss. The heat-kernel-to-walk-count bridge remains unfinished, as does the relation between the graph's negative fixed-point curvature and the proposed positive cosmological vacuum fraction. These are specific requirements for a controlled limit.

### What selects the particle-dependent arithmetic?

The heights, twists and local determinants explain how the mass equations are organized. The level constraints and corner calculations narrow several choices; the digit constructions also provide explicit constrained actions. But a constrained solution is not yet a reason for nature to impose those constraints. I still need a mechanism selecting the particle-dependent level, prime, stiffness integer and source terms, together with the physical normalization that makes a dimensionless response a mass. Likewise, the exact local comparison with Hartnoll–Yang does not by itself explain a change of level or select the hopping prime.

Latham, the complementary geometric question is whether the FCC colour permutation extends to the actual triality algebra, rather than only matching representation content (§7; Q27). A constructive map—or an obstruction to one—would tell me whether the proposed cell geometry can carry the fermion organization, rather than merely resemble it.

Throughout these comparisons, I have kept the distinct objects separate: graph flow and Hartnoll's RG, the golden abelian surface and the cosmological time torus, and the weight-zero Maass problem and weight-two Brandt spectrum. The finite bounce likewise remains an effective model, not a scale factor derived from the substrate. Numerical agreement does not settle these connections, and exact arithmetic does not by itself rule out choices made after looking at the data.

Nothing in this note claims a proof of the Riemann hypothesis, a derivation of the Standard Model, or a Yang–Mills continuum limit. The finite results have to stand on their own terms.

The wider thesis nevertheless carries the framework through every particle sector treated
there, the charged-lepton generation ladder, quark and hadron tables, electroweak and flavour
mixing angles, the four force assignments, and finite running-coupling calculations. Those are
not all claims of the same kind: the exact finite identities and enumerations are marked
**[T/C]**, while the particle assignments, phenomenological comparisons and interpretation of
the running iteration are marked **[I]** with their inputs exposed. I have not tried to reproduce
that full phenomenology in this letter.

The narrower claim here is that a substantial exact structural chain is already available for
inspection, including the existing electron depth and generation construction. The exact
microscopic derivation—from one specified cell action and boundary law to the particle
assignments, mixing, force couplings and their running—remains in progress. The new colour-shell
result composes with that existing construction; it does not stand in for it.

If you only have time to address one point, I would most welcome your view on the interacting-square question in §3 or the boundary-and-floor comparison in §§5–6. The appendix preserves the other questions for whichever connection catches your interest; I am not expecting a response to all of them.

More broadly, I would value a frank assessment of where the construction breaks, which identifications are misconceived, and whether any part is worth pursuing further. A reason it cannot work would be useful; so would a smaller result that has value independently of the thesis. If anything here suggests something for your own work, please use it.

Thank you for writing back, and for the room to send this.

## Appendix A. Questions for discussion

The main questions are in the sections where they arise. This appendix keeps the full set of 38, grouped by subject rather than by the order in which I found the connections. The question numbers are retained so they can still be compared with the detailed record.

### The protected square and the finite model

**Q1 — Ghost parity.** Section 2 constructs admissible observables that are not functions of the Hamiltonian and a normalized nontrivial transition experiment. Does the independent pair $J=\operatorname{sign}(S)$ and $U$ capture part of hidden ghost parity? What interacting dynamics, measurement prescription and physical observable algebra are needed to turn these finite examples into a meaningful test of your theorem?

**Q2 — A geometric parent.** Do an identity-protected zero mode, a Deligne gap and the computed constant-curvature endpoint together provide a useful discrete example of the protection you describe? If not, what is the minimal missing property?

**Q3 — The cubic vertex.** The auxiliary-square candidate has explicit vertices and a spatial FCC limit with the Gram numerator, but its Brandt spectral triples do not generally admit conserved Euclidean momenta. What four-dimensional construction could recover the required soft structure, and what parent symmetry would select and protect the candidate response against other shift-invariant deformations?

**Q11 — Double copy.** Could the protection of the four-derivative scalar be understood through colour–kinematics duality? More specifically, is its conformally flat gravitational parent related to the conformal-factor sector of the $(DF)^2\otimes\mathrm{YM}$ construction, or am I comparing different squares?

**Q12 — The continuum calculation.** What would the scalar theory's renormalisation constants become in a controlled finite approximation with a resolvent propagator? What limit would have to exist before the finite calculation could be compared with your identities among the $Z$-factors?

**Q13 — Positivity.** Is there a useful connection between the amplitude–conjugate-amplitude square in the Born rule and the kinematic square of double copy? If so, what relates weak ghost symmetry of an observable to the conditions on gauge-theory numerators? I do not assume these are the same operation.

### The bang, the mirror and the boundary

**Q4 — Extremality.** What becomes of the black-mirror construction at extremality, where the two horizon roots coincide and $T_H=0$? Could the reflected tetrahedral packings of §6 supply local gluing data, once a null metric and a global horizon construction are specified?

**Q6 — The special cosmologies.** Does gravitational entropy or the boundary condition distinguish the flat lemniscatic time torus beyond its convenient periods? At $x=3$ the degree-two quotient has $j=0$, but the full time torus has $j=54000$; which curve's data, if either, enter the physical selection?

**Q9 — A discrete boundary condition.** Can a boundary action for the tetrahedral face fields select the physical Brandt projection and reproduce the protected golden covariance? Separately, what spacetime map makes the sheet satisfy either the spacelike free-boundary momentum condition or a justified null-boundary condition? The proposed Hecke horizon at $q=13$ remains another candidate to compare, not an identification already supplied by the sheet.

**Q14 — The ergosphere.** How does CPT gluing act on the ergosphere of a rotating black mirror? At extremality, does it induce an involution on a mode space that could be compared with $J$, with $U$, or with neither?

**Q16 — The cuboctahedral saddle.** Can the cuboctahedral configuration be represented within your conformally regular admissible geometries? Only after that identification, would the jitterbug collapse be a useful discrete model of the BKL behaviour your boundary condition excludes?

**Q18 — Can the boundary be a floor?** The ECKS comparison fixes the negative stiff coefficient conditional on a comoving fermion density. The Bianchi-I calculation permits a mean bounce below a shear threshold, but nonzero shear violates the finite gravitational boundary condition. Can a microscopic matter boundary action select nonzero density, shear-free data and a one-sided domain, rather than merely permit an isotropic cut? Stability and the link to the ghost-parity sector remain open. This differs from the positive-curvature bounce branch already present in your radiation–vacuum solutions.

**Q21 — Integer scaling dimension.** Retaining the finite near-singularity terms gives spreading, not a delta function, in the tested $\Delta=2$ BTZ packet. Is there nevertheless a controlled comparison between the banner's leading integer-dimension phase and your dimension-zero primordial scalar, once the different field theories, finite terms and state spaces are included?

**Q23 — Strong CP.** Can the tetrahedral reflection be lifted from face states to spinors and gauge fields so as to realize your cosmological CT action? The test must specify the normal's causal character, the left–right representations, the antilinear operation and its constraints on Yukawa couplings. A spatial inversion or the finite $\Theta$ alone does not establish a vanishing strong-CP phase.

**Q26 — The two-dimensional gluing sector.** The golden values occur as the real eigenvalue of the banner matrix at two different phases, not as the spectrum of one matrix. Can a justified two-mode or two-frequency construction produce an actual map to our root-number-odd golden sector?

### Hartnoll's moduli and automorphic states

**Q29 — The two corners.** The degree-two quotient reaches the two elliptic corners at $x=0,3$; the full physical time-torus family does not. A separate comparison places the flat universe's spatial shape at $j=0$ and its time torus at $j=1728$. Can either distinction acquire meaning in the entropy or boundary problem, beyond the shared modular geometry? An elliptic fixed point is not by itself a fixed billiard trajectory.

**Q30 — The elliptic term.** The same congruence that makes the two special CM reductions supersingular removes the elliptic contribution at these levels. Does this arithmetic cancellation have an interpretation in the cosmological boundary problem?

**Q31 — Space and time moduli.** The flat universe supplies a spatial-shape modulus and a distinct time-dependence modulus. Does your formulation see them separately in a way that could support the proposed Gaussian-time and Eisenstein-space interpretation of the cells? This is the physical identification on which the stronger reading of the connection depends.

**Q33 — Partial decoupling and the correct spectrum.** Does a configuration with three decoupled cells and twelve interacting ones have a meaning between the conformal-quantum-mechanical and Einstein descriptions? Separately, what is the appropriate weight-zero Maass Hilbert space on the level-167 cover, and which combination of reflection parity and Fricke sign belongs in it? Our weight-two Brandt spectrum does not answer those questions.

### Latham's geometry, triality and fermions

**Q5 — The Lorentzian splitting.** Which of the four inequivalent spacetime/internal splittings of $II_{9,1}$ preserves the $E_8$ structure used in the fold? Does the Lorentzian construction distinguish its two 600-cell shells?

**Q10 — Representation content.** Can the FCC colour permutation be compared explicitly with the order-three triality action on the representations in your construction? The matching representation content is the starting point, not an algebra isomorphism.

**Q15 — The higher ladder.** Does the symmetric cut-and-project construction extend to $II_{25,1}$, and what replaces the finite reflection-group seed and its inflation unit there? Can $II_{9,1}$, $II_{17,1}$ and $II_{25,1}$ be treated as one ladder?

**Q19 — Scale at infinity.** Is the quasicrystal's discrete scale invariance usefully described as an archimedean counterpart of Frobenius? Can such a statement be made uniformly across levels, rather than separately at each prime?

**Q24 — Fermion discretisation.** Would a direct comparison between the polyform/Kähler–Dirac construction and our Wilson-term calculation be useful? The tests should compare the operators and their continuum limits, not just the disappearance of doublers.

**Q25 — The null Weyl vector.** Does the null Weyl vector of $II_{25,1}$ survive the cut-and-project map as a distinguished lightlike direction? If it does, what additional dynamics would turn that geometric fact into a masslessness statement?

**Q27 — The algebraic identification.** Beyond Q10's representation comparison, can the FCC $C_3$ action be extended to the actual triality algebra $\operatorname{tri}(\mathbb O)=\mathfrak{so}(8)$? This remains the question I would most like Latham's help with.

**Q28 — Pati–Salam.** Can we construct the algebra, representation and symmetry-breaking map needed for a genuine comparison with your fermion organisation? Failure of our tested first-order condition does not by itself select Pati–Salam.

**Q32 — The icosian billiard.** Is there a quantisation of the higher-dimensional icosian billiard suitable for testing the proposed golden-conjugation sector? That would let us ask whether the arithmetic connection extends beyond the two-dimensional modular billiard.

**Q38 — Borcherds products.** Is there a role in the Lorentzian-lattice or cosmological construction for a Borcherds product whose divisor is supported on the relevant CM points? What would be needed to turn “the divisors are the universes” into a defined physical statement?

### Entropy, scale and cosmological tests

**Q7 — The tilt coefficient.** Is there a formulation in which the 7 in your tilt calculation is a count of a structure comparable to our frustration count? The shared integer is not enough to identify the calculations.

**Q8 — Temperature and zeros.** Is there a testable relation between negative gravitational temperature and partition-function zero locations? Which partition function and which thermodynamic variable should be compared with the finite graph's object?

**Q17 — Geometric flow and RG.** Can an RG trajectory in your formulation end at a geometry, rather than only at coupling values? Given the static Hecke-equivariant obstruction in §6, is a changing graph with a channel source a useful alternative? What source map and scale identification would connect its golden-depth coupling to your flow, without equating graph-flow time, complex time and physical time by assumption?

**Q39 — The chiral bulk clock.** Receipt 198 now proves that the selected golden plane's oriented circulation, the tetrahedral compression normal and the collective equal-Kerr-spin vector are all $[111]$-aligned, and that the minimal $S_3$-invariant shear square has precisely this line as its Euler kernel. Can your Weyl-symmetric or black-mirror action derive that spin-sector square, rather than append it, and identify the golden phase rate with the stationary angular potential in $G=H-\Omega J-\Phi_QQ$? The required construction should retain the paired time-reversed branches, use a genuine axial Noether or boundary charge rather than a local scalar $J(x)$, preserve the constant photon/Ward mode, and either derive a monotone bulk branch or exhibit an obstruction to doing so.

**Q20 — Tensor modes.** Is the absence of primordial long-wavelength gravitational waves an exact zero, or a suppression with a specified scale dependence? Our quoted nonzero tensor ratio makes this a potentially decisive distinction, independently of its dated observational comparison.

**Q22 — Three generations.** Does a fourth generation violate a structural requirement beyond anomaly cancellation in your construction? That would provide a sharper comparison with our proposed exhaustion of the exceptional-group ladder.

### Chemical potentials, heights and the mass equation

**Q34 — Twists and self-consistency.** Does twisting the charged gas by a quadratic character have a natural physical interpretation, including the parity-forced zeros at the CM discriminants? Separately, can a state fix its own spectral parameter through a closure like our mass equation, rather than taking that parameter as an external input?

**Q35 — The local index.** Is the charged-fermion index evaluated on the modes of one finite level at one prime a useful object in your formulation? Its exact relation to our determinant is local; could its finite-level departure from the ensemble average encode a physical correction?

**Q36 — Half-densities and selection.** Does Wheeler–DeWitt quantisation assign a half-density to an era history in a way that reproduces the proposed hopping amplitude? The pointwise Jacobian and the integrated cylinder measure must remain distinct. What, separately, could select the prime 2 and change the level from the vacuum to a lepton?

**Q37 — Stiffness.** Can a level-dependent charged multiplicity or a change of statistics produce the stiffness in the mass equation? With $c=kb/144$, the unresolved choice is now the integer $k$, not an arbitrary real coefficient; the mechanism still needs to select it.

## Appendix B. Calculations and the detailed record

The notebooks and saved outputs remain the computational reference. The older collection has not been rerun wholesale for this revision; the new boundary comparison in notebook 170 passed 127 named checks, notebook 171 passed 29 elliptic-curve checks, and notebook 172 passed 56 checks (44 exact and 12 numerical). These are targeted audits, not a rerun of the entire thesis. In the correspondence directory they live under **notebooks/**, with outputs under **notebooks/_out/**. The scripts use Sage 10.x; a typical invocation from the notebook directory is:

~~~sh
sage NN_name.sage > _out/NN_name.out.txt
~~~

The [complete pre-redraft note](8_letter_before_narrative_redraft.md) preserves every original link, table, alternative, failed test and notebook description. Its section numbers belong to that version. In particular, its §2d retains the full nineteen-link arithmetic chain, and its §11 is the detailed notebook inventory through 164. The table below is a navigation guide, not a replacement for that inventory.

| In this note | Detailed record | Main calculation groups |
|:--|:--|:--|
| §§1–3: finite model and protection | §§0, 2, 2c, 7, 7b | Operator, parity, deterministic CHSH/Born controls, two-cell Ward square, prism transporter, flow and loop checks |
| §4: field counts and boundary covariance | §3; notebook 170 | Anomaly nullspace, level splits and squared-kernel boundary tests |
| §5: bang and Hartnoll | §§4, 4c | 02–03; 67–107; CM and moduli checks |
| §6: gravity, bounce and sheet | §§4b, 7, 7c; thesis-relation report §§12–15 | Entropy, sourced flow, compression, sheet geometry and effective field equations |
| §7: Boyle's geometry | §§5b, 6, 6b | 04; 40–41; 84, 90, 136 |
| §8: substrate and levels | §§1, 2b, 4d, 5 | Amplitudes, cell geometry and selection |
| §9: heights and chemical potentials | §2d, Links 1–19 | 63–69; 97, 103–111; 137–164 |
| §10: numerical results | §§5, 7b, 8b | Coupling, mass and loop receipts |
| §11: what is missing | §§8–9 | Mechanisms, limitations and negatives |
| Appendix A: questions | §10 | All 38 question numbers retained |
| Appendix C: references | §12 | Original bibliography, regrouped |

Within the latest arithmetic group, notebooks 137–139 concern chemical potentials, twists and the mass closure; 140–144 concern the local index, era map and determinant identities; 145–147 concern divisors and the Heegner census; 148–150 concern periods and normalisation; and 151–164 test the coupling, electron anchor, level selection and related index constructions. Their saved outputs distinguish exact calculations, numerical checks and unsuccessful proposed identifications more fully than the narrative can.

The new [boundary-correlator comparison](notebooks/170_boundary_correlator_comparison.md) includes its exact conventions, derivation, local counterexample and reproducible invocation. Its [saved output](notebooks/_out/170_boundary_correlator_comparison.json) records all 127 checks. It closes the stated finite Gaussian comparison, not the continuum or interacting scalar problem.

The [floor and banner audit](notebooks/172_boundary_floor_banner_audit.md) gives the full effective-bounce derivation, the shear counterexample, the finite-term integer-dimension calculation and the reconstructed corner rows. Its [saved output](notebooks/_out/172_boundary_floor_banner_audit.json) records the 56 checks, including three independent Gamma-product reconstructions at 80-digit working precision. The corrections are incorporated in §§5–6 and the corresponding questions; the original letter remains an archival record, not the authority for the superseded no-spreading or full-time-torus claims.

[Notebook 183](notebooks/183_magnetic_moment_input_audit.md) audits the magnetic-moment source arrays against Chapter 7 and its spectrum derivation. Its [saved output](notebooks/_out/183_magnetic_moment_input_audit.json) records 46 checks, including 320/900-bit root comparisons, the leading walk identities, and the tau's signed quadratic-field distinction. It preserves the historical coupling and comparison values; it does not derive the remaining source-selection rule.

The [auxiliary-square follow-up](notebooks/finite_auxiliary_square_vertex_audit.md) now supplies explicit finite vertices and the FCC spatial-limit test. Its [saved rerun](notebooks/_out/finite_auxiliary_square_vertex_audit.out.txt) passes all assertions; the report distinguishes stationary elimination from a convergent auxiliary integral and leaves the protecting symmetry open.

The final Chapter 11 calculation chain is recorded individually rather than hidden inside the narrative:

- [Receipt 184, deterministic shared-path CHSH](../../11_qm_brandt_arithmetic/sage/184_deterministic_shared_path_chsh.sage), with its [full report](notebooks/deterministic_shared_path_chsh_report.md) and [198/198-check output](../../11_qm_brandt_arithmetic/sage/_out/184_deterministic_shared_path_chsh.json), verifies the Bell table, no-signalling, deterministic global sampler and exhaustive Bell-local obstruction. It does not derive the global boundary-conditioned map from the substrate.
- [Receipt 185, Born-square uniqueness](../../11_qm_brandt_arithmetic/sage/185_born_square_uniqueness_and_half_density.sage), with its [full report](notebooks/born_probability_derivation_audit.md) and [382/382-check output](../../11_qm_brandt_arithmetic/sage/_out/185_born_square_uniqueness_and_half_density.json), checks adjoint round trips, the binary exponent argument, projector-measure consequences and the golden half-density Jacobian. Gleason's theorem is used under its stated hypotheses; their physical realization remains open.
- [Receipt 186, Brandt golden-sector Bell construction](../../11_qm_brandt_arithmetic/sage/186_brandt_golden_sector_bell_derivation.sage), with its [full report](notebooks/brandt_golden_sector_bell_derivation_report.md) and [166/166-check output](../../11_qm_brandt_arithmetic/sage/_out/186_brandt_golden_sector_bell_derivation.json), extracts the two-state sector, its local $M_2$ algebra, tensor embedding, coevaluation projector and exact CHSH experiment. Physical tensor composition is not assumed proved.
- [Receipt 187, positive golden Ward square](../../11_qm_brandt_arithmetic/sage/187_golden_pair_ward_square.sage), with its [full report](notebooks/golden_pair_ward_square_report.md) and [29/29-check output](../../11_qm_brandt_arithmetic/sage/_out/187_golden_pair_ward_square.json), proves the two positive mismatch squares, their robust unique kernel and the pair-projector reconstruction. It is a finite gluing identity, not the continuum gravitational Ward identity.
- [Receipt 188, magic-angle source](../../11_qm_brandt_arithmetic/sage/188_magic_angle_generates_golden_ward_square.sage), with its [full report](notebooks/magic_angle_golden_ward_square_report.md) and [30/30-check output](../../11_qm_brandt_arithmetic/sage/_out/188_magic_angle_generates_golden_ward_square.json), derives the transverse tight frame and its exact sum into both Ward channels. The microscopic bond map remains open.
- [Receipt 189, $S_3/E_8$ bond and polar map](../../11_qm_brandt_arithmetic/sage/189_s3_e8_bond_action_and_polar_map.sage), with its [full report](notebooks/s3_e8_bond_action_and_polar_map_report.md) and [43/43-check output](../../11_qm_brandt_arithmetic/sage/_out/189_s3_e8_bond_action_and_polar_map.json), derives the common transverse stiffness, correct metric normalization and rank obstruction to hiding the pair field inside the scalar square.
- [Receipt 190, prism-cell transporter](../../11_qm_brandt_arithmetic/sage/190_prism_cell_color_transport.sage), with its [full report](notebooks/prism_cell_color_transport_report.md) and [25/25-check output](../../11_qm_brandt_arithmetic/sage/_out/190_prism_cell_color_transport.json), proves the vectorized intertwiner identity and the aligned/rotated frame transport laws. Derivation from the seven physical prism boundaries remains open.
- [Receipt 191, $A_2$ colour walk and confinement energy](../../11_qm_brandt_arithmetic/sage/191_a2_color_walk_and_confinement_energy.sage), with its [full report](notebooks/a2_color_walk_and_confinement_energy_report.md) and [48/48-check output](../../11_qm_brandt_arithmetic/sage/_out/191_a2_color_walk_and_confinement_energy.json), derives the unique 50/50 other-colour walk, transverse projector, six-root hexagon, squared-difference energy and winding spectrum. Linear confinement is conditional on the additive microscopic local term and defect-persistence law.
- [Receipt 192, prime selection on the $A_2$ hexagon](../../11_qm_brandt_arithmetic/sage/192_prime_selection_on_a2_hexagon.sage), with its [full report](notebooks/prime_selection_on_a2_hexagon_report.md) and [46/46-check output](../../11_qm_brandt_arithmetic/sage/_out/192_prime_selection_on_a2_hexagon.json), attaches exact shell and Frobenius labels to the existing electron depth, generation, collective-closure and level constructions. The microscopic coupling among these data remains open.

These Chapter 11 receipt numbers are chapter-local. They are distinct from Chapter 4 receipts with the same numbers below.

The [matter-and-shear follow-up](notebooks/finite_floor_free_boundary_scalar_shear_diagnostic.md) and its [21-check output](notebooks/_out/finite_floor_free_boundary_scalar_shear_diagnostic.json) give the conditional source coefficient, Bianchi-I threshold and boundary obstruction. The [integration controls](notebooks/square_floor_integration_controls.py) separately check the auxiliary contour and the unit and boundary conventions used in the letter and thesis. These are targeted finite/conditional checks, not proofs of a microscopic cosmology or a four-dimensional quantum theory.

The gravity integration in §6 uses [Chapter 12 receipt 25](../../12_cosmology_gravity/sage/25_gravity_depth_and_the_two_place_height.sage) for the scale and prefactor, [Chapter 11 receipt 181](../../11_qm_brandt_arithmetic/sage/181_gravity_q7_projection_audit.sage) for the channel/projection comparison, and [Chapter 11 receipt 182](../../11_qm_brandt_arithmetic/sage/182_e8_bridge_and_field_equation_obstruction.sage) for the invariant-subspace obstruction and failed scalar-source identification. These **chapter receipts are distinct from correspondence notebooks with the same numbers**. Their derivations and interpretation are collected in [§§13–14 of the thesis relation report](../../OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md). No Navier–Stokes continuum result is being inferred from these finite tests.

The added compression bridge uses [Chapter 4 receipt 184](../../04_substrate/sage/184_tetrahedron_rides_jitterbug_compression.sage), whose [saved output](../../04_substrate/sage/_out/184_tetrahedron_rides_jitterbug_compression.json) records 54 exact checks of the embedded tetrahedron, golden load, contracting edge and conditional pressure–volume law. The complementary sourced-flow test is [Chapter 11 receipt 183](../../11_qm_brandt_arithmetic/sage/183_phi_q7_sourced_ricci_horizon_test.sage), with [16 recorded checks](../../11_qm_brandt_arithmetic/sage/_out/183_phi_q7_sourced_ricci_horizon_test.json). Its rescaled scan and physical-normalization limit are described in the thesis-relation report's §15.7; §§14.10–14.14 distinguish the proposed band, horizon and terminal-degeneration interpretations. These saved results have been integrated here without a new execution or a change to the rerun totals below.

The [gravity and sheet rerun](notebooks/gravity_sheet_rerun_2026-09-08.md) records a fresh execution of twelve existing scripts: **514/514 named checks passed**, and the separate gravity-depth H1–H8 audit completed, including its bounded negative relation search. The [manifest](notebooks/_out/gravity_sheet_rerun_2026-09-08.json) records source hashes, counts and execution details. No scientific code or assertions were changed to obtain a pass. The checks reproduce the finite sheet geometry, equivariant maps, conditional mechanical responses, gravity-source obstructions and boundary covariance; passing an obstruction test preserves the obstruction, not the failed physical identification. The face-field action and its kernel/covariance matching, the spacetime boundary construction and the spinor/gauge CT lift remain open. **[C for the rerun; I, open for those physical connections]**

Two subsequent Chapter 4 receipts are additional to that twelve-script manifest: [189, the phase free energy and sheet limit](../../04_substrate/sage/189_cascade_free_energy_kerr_newman.sage), records [34/34 checks](../../04_substrate/sage/_out/189_cascade_free_energy_kerr_newman.json), and [190, the parent projection and composite channels](../../04_substrate/sage/190_e8_projection_235_resonance_embedding.sage), records [77/77 checks](../../04_substrate/sage/_out/190_e8_projection_235_resonance_embedding.json). These establish the finite and conditional results summarized in §6; they are not included retroactively in the 514-check count.

Section 6 also uses [Chapter 4 receipt 191](../../04_substrate/sage/191_euler_phase_gravity_field_equations.sage) for phase transport, the effective covariant action and the local conservation obstruction. Its [saved output](../../04_substrate/sage/_out/191_euler_phase_gravity_field_equations.json) records 20 symbolic checks, separate from the rerun manifest. These concern the stated effective equations, not a derivation of gravity from the finite graph.

[Chapter 4 receipt 192](../../04_substrate/sage/192_maxwell_phase_bianchi_closure.sage) supplies the Maxwell--phase stress-exchange identity and its no-smuggling controls. Its [saved output](../../04_substrate/sage/_out/192_maxwell_phase_bianchi_closure.json) records 21 exact checks and the source hash. It closes covariant conservation for the displayed charge-coupled effective action; it does not derive the rotational sector or the Kerr--Newman charge ratio.

[Chapter 4 receipt 193](../../04_substrate/sage/193_stationary_axial_noether_currents.sage) derives stationary and axial Killing currents from the conserved total stress, retains the off-shell residual and a varying-angular-velocity obstruction, and checks the complex-time grand generator. Its [saved output](../../04_substrate/sage/_out/193_stationary_axial_noether_currents.json) records 12 exact checks and the source hash. It is conditional on stationary axisymmetry and does not establish Kerr--Newman matching.

[Chapter 4 receipt 194](../../04_substrate/sage/194_perfect_square_maxwell_bianchi_completion.sage) expands the interacting scalar square, derives its auxiliary-field equations and checks the scalar stress-divergence identity from independent polynomial jets. Its [saved output](../../04_substrate/sage/_out/194_perfect_square_maxwell_bianchi_completion.json) records 20 exact checks and the source hash. It establishes the classical coefficient and common-action identities, not a quantum Ward theorem, lattice derivation, continuum limit or Kerr--Newman solution.

[Chapter 4 receipt 195](../../04_substrate/sage/195_e8_exponential_generator_continuum_bridge.sage) constructs the 240 minimal $E_8$ roots as translation directions, checks their second- and fourth-moment tensors, and derives the leading finite-spacing correction to the exponential generator. Its [saved output](../../04_substrate/sage/_out/195_e8_exponential_generator_continuum_bridge.json) records 18 exact checks and the source hash. It proves the stated local Euclidean smooth-field limit for that stencil; it does not identify the stencil with the finite root or Brandt graphs, construct the global action or derive a Lorentzian gravitational theory.

[Chapter 4 receipt 196](../../04_substrate/sage/196_elser_sloane_projected_moment_bridge.sage) applies both exact Chapter 4 projection maps to all 240 canonical $E_8$ roots and checks their distinct row spaces together with the complete, seven-shell, spatial and complex-time second- and fourth-moment tensors. Its [saved output](../../04_substrate/sage/_out/196_elser_sloane_projected_moment_bridge.json) records 44 exact number-field checks and the source hash. It proves isotropy for both complete linear projected multisets and their algebraic Wick continuation, not physical equivalence of the two maps, isotropy of an unspecified acceptance-window neighbour set or a dynamical Lorentzian theory.

[Chapter 4 receipt 197](../../04_substrate/sage/197_miller_plane_zone_axis_a2.sage) separates Miller plane notation from direct-lattice directions and checks the $[111]$ zone law, the three primitive $\{110\}$-type orientations, their six-root rank-two $A_2$ normal system, and the projected $120°$ face-diagonal triple. Its [saved output](../../04_substrate/sage/_out/197_miller_plane_zone_axis_a2.json) records 16 exact rational checks and the source hash. It proves the cubic-lattice geometry, not the physical color, Kerr or graph-channel assignments.

[Chapter 4 receipt 198](../../04_substrate/sage/198_golden_chiral_111_bulk_alignment.sage) combines the axis-selected face quotient, tetrahedral height flow, equal-spin Kerr geometry, stationary rotational chemical potential and actual level-167 Brandt operators. Its [full derivation](../../04_substrate/sage/198_golden_chiral_111_bulk_alignment.md) and [saved output](../../04_substrate/sage/_out/198_golden_chiral_111_bulk_alignment.json) record 48 exact checks. It proves the symmetric-plus-transverse color decomposition, the cycle-even/reflection-odd chirality, the shared finite $[111]$ axis, the $S_3$-invariant projector square and its Euler kernel, the time-reversal-even $-\Omega\cdot J$ pairing, the golden transverse image and the Ward photon. It does not derive the shear coefficient from the microscopic action, identify the golden rate with the Kerr angular potential, construct the Lorentzian photon map or produce a Kerr solution.

[Chapter 11 receipt 192](../../11_qm_brandt_arithmetic/sage/192_prime_selection_on_a2_hexagon.sage) checks the $A_2$ prime-shell formula, Frobenius winding action, selected-level and force-frequency tables, and its composition with the pre-existing electron data. Its [full report](notebooks/prime_selection_on_a2_hexagon_report.md) and [saved output](../../11_qm_brandt_arithmetic/sage/_out/192_prime_selection_on_a2_hexagon.json) record **46/46 exact assertions**, including the three routes to absolute depth $107$, $4\cdot107=428=429-1$, the distinct electron level $197$, and the saved cascade datum $H(107)=10=T_4$. It attaches shell and chirality labels to the existing construction; it does not derive their microscopic coupling or replace the particle and generation selectors. This Chapter 11 receipt is distinct from Chapter 4 receipt 192 above.

The targeted pair-chain QC reran Chapter 11 receipts 190–192 after correcting the transporter
orientation claim: **25/25, 48/48 and 46/46 assertions passed**. Receipt 190 now explicitly
checks that both $I$ and $-I$ preserve orientation and define the same normalized projector;
positive trace is an extra representative convention. The separate
[pair-chain integration controls](notebooks/pair_chain_integration_controls.py) pass **12/12**
checks covering the convex CHSH bound, distinct operator symbols, Casimir/Hamiltonian sign,
transporter sign and the $p>3$ winding condition. These counts are separate from the older
gravity manifest and do not establish the proposed microscopic dynamics.

The narrative is intended to make this record easier to approach: first the physical question, then the finite object, then the arithmetic needed to test the proposed connection.

The four figures were drawn specifically for this note. Their [source and export guide](figures/README.md) accompanies the SVG masters, individual vector PDFs and PNG previews. Figure 1 separates the physical schematic from its braid example; Figures 2–3 display the finite state counts and boundary comparison; Figure 4 distinguishes unfolding from two planar coordinate limits. No older thesis figures were reused.

## Appendix C. References

References are grouped by subject, with one entry per work wherever the source is identified. Bracketed citation tags retain existing thesis bibliography keys where available; additional tags are local to this note. Preprint and publication years are distinguished where recorded. Entries marked † retain incomplete source information from the original write-up rather than supplying guessed details.

### CPT cosmology, scalar fields and spacetime quasicrystals

- <a id="ref-boylefinnturok2018"></a>**[boylefinnturok2018]** Boyle–Finn–Turok, “[CPT-Symmetric Universe](https://arxiv.org/abs/1803.08928)”. PRL 121, 251301, 2018.
- <a id="ref-boylefinnturok2022"></a>**[boylefinnturok2022]** Boyle–Finn–Turok, “[The Big Bang, CPT, and Neutrino Dark Matter](https://arxiv.org/abs/1803.08930)”. Annals Phys. 438, 168767, 2022.
- <a id="ref-boyleturok2021a"></a>**[boyleturok2021a]** Boyle–Turok, “[Two-Sheeted Universe, Analyticity and the Arrow of Time](https://arxiv.org/abs/2109.06204)”. 2021.
- <a id="ref-boyleturok2021b"></a>**[boyleturok2021b]** Boyle–Turok, “[Cancelling the vacuum energy and Weyl anomaly in the standard model with dimension-zero scalar fields](https://arxiv.org/abs/2110.06258)”. 2021, v2 Oct 2022.
- <a id="ref-boyleteuscherturok2022"></a>**[boyleteuscherturok2022]** Boyle–Teuscher–Turok, “[The Big Bang as a Mirror: a Solution of the Strong CP Problem](https://arxiv.org/abs/2208.10396)”. 2022.
- <a id="ref-turokboyle2024"></a>**[turokboyle2024]** Turok–Boyle, “[Gravitational entropy and the flatness, homogeneity and isotropy puzzles](https://arxiv.org/abs/2201.07279)”. PLB 849, 138443, 2024.
- <a id="ref-boyleturok2024"></a>**[boyleturok2024]** Boyle–Turok, “[Thermodynamic solution of the homogeneity, isotropy and flatness puzzles (and a clue to the cosmological constant)](https://arxiv.org/abs/2210.01142)”. PLB 849, 138442, 2024.
- <a id="ref-turokboyle2023"></a>**[turokboyle2023]** Turok–Boyle, “[A Minimal Explanation of the Primordial Cosmological Perturbations](https://arxiv.org/abs/2302.00344)”. 2023.
- <a id="ref-btv2025"></a>**[btv2025]** Boyle–Turok–Vaibhav, “[Fixed points of classical gravity coupled with a Standard-Model-like theory](https://arxiv.org/abs/2509.09346)”. 2025.
- <a id="ref-blackmirrors2024"></a>**[blackmirrors2024]** Tzanavaris–Boyle–Turok, “[Black Mirrors: CPT-Symmetric Alternatives to Black Holes](https://arxiv.org/abs/2412.09558)”. 2024, v2 May 2025.
- <a id="ref-tzanavarisboyleturok2026"></a>**[tzanavarisboyleturok2026]** Tzanavaris–Boyle–Turok, “[The free boundary problem in general relativity](https://arxiv.org/abs/2606.18128)”. 2026.
- <a id="ref-batemanturok2026"></a>**[batemanturok2026]** Bateman–Turok, “[Escape from Ostrogradsky via Hidden Ghost Parity](https://arxiv.org/abs/2607.00096)”. 2026.
- <a id="ref-anderson2026"></a>**[anderson2026]** Anderson–Bateman–Herzog–Turok, “[On divergences in a four-derivative scalar field theory](https://arxiv.org/abs/2608.12210)”. 2026.
- <a id="ref-boyle2026"></a>**[boyle2026]** Boyle–Mygdalas, “[Spacetime Quasicrystals](https://arxiv.org/abs/2601.07769)”. Feb 2026.
- <a id="ref-boyledeng2025"></a>**[boyledeng2025]** Boyle–Deng, “[CPT-Symmetric Kähler–Dirac Fermions](https://arxiv.org/abs/2511.11548)”. Nov 2025.
- <a id="ref-holdom2024"></a>**[holdom2024]** Holdom, “[Making sense of ghosts](https://arxiv.org/abs/2408.04089)”. Nuclear Physics B 1008 (2024), 116696.

### Rotating cells and scattering amplitudes

- <a id="ref-myersperry1986"></a>**[myersperry1986]** Myers–Perry, “[Black holes in higher dimensional space-times](https://doi.org/10.1016/0003-4916(86)90186-7)”. Annals of Physics, 172, 304–347 (1986).
- <a id="ref-ahh2017"></a>**[ahh2017]** Arkani-Hamed–Huang–Huang, “[Scattering amplitudes for all masses and spins](https://arxiv.org/abs/1709.04891)”. JHEP 11 (2021), 070.
- <a id="ref-aho2020"></a>**[aho2020]** Arkani-Hamed–Huang–O'Connell, “[Kerr black holes as elementary particles](https://arxiv.org/abs/1906.10100)”. JHEP 01 (2020), 046.
- <a id="ref-gov2018"></a>**[gov2018]** Guevara–Ochirov–Vines, “[Scattering of spinning black holes from exponentiated soft factors](https://arxiv.org/abs/1812.06895)”. JHEP 09 (2019), 056.
- <a id="ref-kmoc2018"></a>**[kmoc2018]** Kosower–Maybee–O'Connell, “[Amplitudes, observables, and classical scattering](https://arxiv.org/abs/1811.10950)”. JHEP 02 (2019), 137.
- <a id="ref-mow2014"></a>**[mow2014]** Monteiro–O'Connell–White, “[Black holes and the double copy](https://arxiv.org/abs/1410.0239)”. JHEP 12 (2014), 056.
- <a id="ref-newmanjanis1965"></a>**[newmanjanis1965]** Newman–Janis, “Note on the Kerr spinning-particle metric”. Journal of Mathematical Physics, 6, 915–917 (1965).
- <a id="ref-emparanreall2008"></a>**[emparanreall2008]** Emparan–Reall, “[Black holes in higher dimensions](https://arxiv.org/abs/0801.3471)”. Living Rev. Relativ., 11, 6 (2008).
- <a id="ref-gibbons2005"></a>**[gibbons2005]** Gibbons et al., “[The general Kerr-de Sitter metrics in all dimensions](https://arxiv.org/abs/hep-th/0404008)”. J. Geom. Phys., 53, 49–73 (2005).
- <a id="ref-ferrarakalloshstrominger1995"></a>**[ferrarakalloshstrominger1995]** Ferrara–Kallosh–Strominger, “$N=2$ extremal black holes”. Physical Review D, 52, R5412–R5416 (1995).
- <a id="ref-moore1998"></a>**[moore1998]** Moore, “[Arithmetic and Attractors](https://arxiv.org/abs/hep-th/9807087)”. (1998).
- <a id="ref-borsten2012"></a>**[borsten2012]** Borsten–Duff–Lévay, “[The black-hole/qubit correspondence: an up-to-date review](https://arxiv.org/abs/1206.3166)”. Class. Quantum Grav., 29, 224008 (2012).
- <a id="ref-pacheco2023"></a>**[pacheco2023]** de Freitas Pacheco et al., “Quasiextremal primordial black holes are a viable dark matter candidate”. Physical Review D, 107, 123525 (2023).
- <a id="ref-mummery2025"></a>**[mummery2025]** Mummery–Silk, “[Black hole supercolliders](https://arxiv.org/abs/2506.01437)”. Physical Review Letters 134 (2025), 221401.
- <a id="ref-coldea2010"></a>**[coldea2010]** Coldea et al., “Quantum criticality in an Ising chain: experimental evidence for emergent E8 symmetry”. Science, 327, 177–180 (2010).

### Brandt operators, automorphic forms and spectral geometry

- <a id="ref-deuring1941"></a>**[deuring1941]** Deuring, “[Die Typen der Multiplikatorenringe elliptischer Funktionenkörper](https://doi.org/10.1007/BF02940746)”. Abhandlungen aus dem Mathematischen Seminar der Universität Hamburg, 14, 197–272 (1941).
- <a id="ref-brandt1943"></a>**[brandt1943]** Brandt, “Zur Zahlentheorie der quaternionen”. Jahresbericht der Deutschen Mathematiker-Vereinigung, 53, 23–57 (1943).
- <a id="ref-eichler1955"></a>**[eichler1955]** Eichler, “[Zur Zahlentheorie der Quaternionen-Algebren](https://doi.org/10.1515/crll.1955.195.127)”. Journal für die reine und angewandte Mathematik (Crelle's Journal), 195, 127–151 (1955).
- <a id="ref-pizer1980"></a>**[pizer1980]** Pizer, “[An algorithm for computing modular forms on $\Gamma_0(N)$](https://doi.org/10.1016/0021-8693(80)90151-9)”. Journal of Algebra, 64, 340–390 (1980).
- <a id="ref-pizer1990"></a>**[pizer1990]** † Pizer 1990 (Ramanujan graphs from quaternion algebras).
- <a id="ref-yang2009"></a>**[yang2009]** Yang, “[Heisenberg groups, theta functions and the Weil representation](https://arxiv.org/abs/0905.1865)”. (2009).
- <a id="ref-jacquetlanglands1970"></a>**[jacquetlanglands1970]** Jacquet–Langlands, “Automorphic Forms on GL(2)”. Springer-Verlag, 114 (1970).
- <a id="ref-shimura1958"></a>**[shimura1958]** Shimura, “[Correspondances modulaires et les fonctions $\zeta$ de courbes algébriques](https://doi.org/10.2969/jmsj/01010001)”. Journal of the Mathematical Society of Japan, 10, 1–28 (1958).
- <a id="ref-shimura1971"></a>**[shimura1971]** Shimura, “Introduction to the Arithmetic Theory of Automorphic Functions”. Princeton University Press (1971).
- <a id="ref-deligne1974"></a>**[deligne1974]** Deligne, “La conjecture de Weil. I”. Publications Mathématiques de l'IHÉS, 43, 273–307 (1974).
- <a id="ref-bass1992"></a>**[bass1992]** Bass, “The Ihara-Selberg zeta function of a tree lattice”. International Journal of Mathematics, 3, 717–797 (1992).
- <a id="ref-hashimoto1989"></a>**[hashimoto1989]** Hashimoto, “Zeta functions of finite graphs and representations of $p$-adic groups”. Advanced Studies in Pure Mathematics, 15, 211–280 (1989).
- <a id="ref-hartnoll2025"></a>**[hartnoll2025]** Hartnoll–Yang, “[The Conformal Primon Gas at the End of Time](https://arxiv.org/abs/2502.02661)”. (2025).
- <a id="ref-dchy2507"></a>**[dchy2507]** De Clerck–Hartnoll–Yang, “[BKL billiards over Bianchi groups](https://arxiv.org/abs/2507.08788)”. (2025).
- <a id="ref-blacker2026"></a>**[blacker2026]** Blacker–Hartnoll, “[Holographic Banners](https://arxiv.org/abs/2604.02514)”. (2026).
- <a id="ref-matsuuraohta2022"></a>**[matsuuraohta2022]** Matsuura–Ohta, “[Kazakov-Migdal model on the graph and Ihara zeta function](https://arxiv.org/abs/2204.06424)”. Journal of High Energy Physics, 2022, 178 (2022).
- <a id="ref-julia1990"></a>**[julia1990]** Julia, “Statistical theory of numbers”. Number Theory and Physics, 47, 276–293 (1990).
- <a id="ref-ogg1975"></a>**[ogg1975]** Ogg, “Automorphismes de courbes modulaires”. Séminaire Delange–Pisot–Poitou, Théorie des nombres 16 (1974–1975), exposé 7, 1–8.
- <a id="ref-duncanono2015"></a>**[duncanono2015]** Duncan–Ono, “[The Jack Daniels Problem](https://arxiv.org/abs/1411.5354)”. arXiv:1411.5354, revised 2015.
- <a id="ref-duncanfrenkel2009"></a>**[duncanfrenkel2009]** Duncan–Frenkel, “[Rademacher sums, moonshine and gravity](https://arxiv.org/abs/0907.4529)”. arXiv:0907.4529, revised 2012.
- <a id="ref-conwaynorton1979"></a>**[conwaynorton1979]** Conway–Norton, “[Monstrous Moonshine](https://doi.org/10.1112/blms/11.3.308)”. Bulletin of the London Mathematical Society, 11, 308–339 (1979).
- <a id="ref-flm1988"></a>**[flm1988]** Frenkel–Lepowsky–Meurman, *Vertex Operator Algebras and the Monster* (1988).
- <a id="ref-bkl1970"></a>**[bkl1970]** Belinsky–Khalatnikov–Lifshitz, “Oscillatory approach to a singular point in the relativistic cosmology”. Advances in Physics, 19, 525–573 (1970).
- <a id="ref-damourhenneaux2003"></a>**[damourhenneaux2003]** Damour–Henneaux–Nicolai, “Cosmological billiards”. Classical and Quantum Gravity, 20, R145–R200 (2003).
- <a id="ref-damour2002"></a>**[damour2002]** Damour–Henneaux–Nicolai, “[$E_{10}$ and a small tension expansion of M theory](https://doi.org/10.1103/PhysRevLett.89.221601)”. Phys. Rev. Lett., 89, 221601 (2002).
- <a id="ref-spector1990"></a>**[spector1990]** Spector, “Supersymmetry and the Möbius inversion function”. Communications in Mathematical Physics, 127, 239–252 (1990).
- <a id="ref-chamseddineconnes1996"></a>**[chamseddineconnes1996]** Chamseddine–Connes, “[The Spectral Action Principle](https://arxiv.org/abs/hep-th/9606001)”. Communications in Mathematical Physics, 186, 731–750 (1997).
- <a id="ref-chamseddineconnesmarcolli2007"></a>**[chamseddineconnesmarcolli2007]** Chamseddine–Connes–Marcolli, “[Gravity and the Standard Model with Neutrino Mixing](https://arxiv.org/abs/hep-th/0610241)”. Advances in Theoretical and Mathematical Physics, 11, 991–1089 (2007).
- <a id="ref-witten2007"></a>**[witten2007]** Witten, “[Three-dimensional gravity reconsidered](https://arxiv.org/abs/0706.3359)”. (2007).
- <a id="ref-brownhenneaux1986"></a>**[brownhenneaux1986]** Brown–Henneaux, “Central charges in the canonical realization of asymptotic symmetries: an example from three-dimensional gravity”. Communications in Mathematical Physics, 104, 207–226 (1986).
- <a id="ref-maloney2007"></a>**[maloney2007]** Maloney–Witten, “[Quantum gravity partition functions in three dimensions](https://arxiv.org/abs/0712.0155)”. Journal of High Energy Physics, 02, 029 (2010).
- <a id="ref-witten2026"></a>**[witten2026]** Witten, “[A Note on Corrections to Entanglement Wedge Reconstruction](https://arxiv.org/abs/2606.18639)”. (2026).
- <a id="ref-bekenstein1973"></a>**[bekenstein1973]** Bekenstein, “Black holes and entropy”. Physical Review D, 7, 2333–2346 (1973).
- <a id="ref-hawking1975"></a>**[hawking1975]** Hawking, “Particle creation by black holes”. Communications in Mathematical Physics, 43, 199–220 (1975).
- <a id="ref-sugiyama2019"></a>**[sugiyama2019]** Sugiyama, “[On the space of theta functions for a prime level](https://arxiv.org/abs/1904.08581)”. (2019).

### Magnetic moments, loop geometry and double copy

- <a id="ref-schwinger1948"></a>**[schwinger1948]** Schwinger, Phys. Rev. 73 (1948) 416.
- <a id="ref-petermann1957"></a>**[petermann1957]** Petermann, Helv. Phys. Acta 30 (1957) 407.
- <a id="ref-sommerfield1957"></a>**[sommerfield1957]** † Sommerfield 1957.
- <a id="ref-laportaremiddi1996"></a>**[laportaremiddi1996]** Laporta–Remiddi, Phys. Lett. B 379 (1996) 283.
- <a id="ref-laporta2017"></a>**[laporta2017]** Laporta, Phys. Lett. B 772 (2017) 232.
- <a id="ref-aoyama2012"></a>**[aoyama2012]** Aoyama–Hayakawa–Kinoshita–Nio, PRL 109 (2012) 111807, and later revisions.
- <a id="ref-volkov2019"></a>**[volkov2019]** Volkov, Physical Review D 100 (2019), 096004.
- <a id="ref-volkov2024"></a>**[volkov2024]** Volkov, Physical Review D 110 (2024), 036001. [arXiv:2404.00649](https://arxiv.org/abs/2404.00649).
- <a id="ref-kharel2008"></a>**[kharel2008]** Kharel–Lynker–Schimmrigk, “String modular motives of mirrors of rigid Calabi–Yau varieties”. Fields Institute Communications, 54, 47 (2008).
- <a id="ref-hassett2000"></a>**[hassett2000]** Hassett, “Special cubic fourfolds”. Compositio Mathematica, 120, 1–23 (2000).
- <a id="ref-schimmrigk2025"></a>**[schimmrigk2025]** Schimmrigk, “Special Fano geometry from Feynman integrals”. Physics Letters B, 864, 139420 (2025).
- <a id="ref-blochvanhove2015"></a>**[blochvanhove2015]** Bloch–Vanhove, “[The elliptic dilogarithm for the sunset graph](https://arxiv.org/abs/1309.5865)”. Journal of Number Theory 148 (2015), 328–364.
- <a id="ref-bonisch2022"></a>**[bonisch2022]** † Bönisch–Klemm–de la Ossa–Kreuzer 2022.
- <a id="ref-bcj2008"></a>**[bcj2008]** Bern–Carrasco–Johansson, Physical Review D 78 (2008), 085011.
- <a id="ref-bcj2010"></a>**[bcj2010]** Bern–Carrasco–Johansson, “Perturbative quantum gravity as a double copy of gauge theory”. Physical Review Letters, 105, 061602 (2010).
- <a id="ref-klt1986"></a>**[klt1986]** Kawai–Lewellen–Tye, Nucl. Phys. B 269 (1986) 1.
- <a id="ref-johanssonnohle2017"></a>**[johanssonnohle2017]** Johansson–Nohle, [arXiv:1707.02965](https://arxiv.org/abs/1707.02965) (conformal gravity from gauge theory).
- <a id="ref-johanssonmogullteng2018"></a>**[johanssonmogullteng2018]** Johansson–Mogull–Teng, JHEP 09 (2018) 080.
- <a id="ref-menezes2022"></a>**[menezes2022]** Menezes, “[Color-kinematics duality, double copy and the unitarity method for higher-derivative QCD and quadratic gravity](https://arxiv.org/abs/2112.00978)”. JHEP 03 (2022), 074.
- <a id="ref-anastasiou2014"></a>**[anastasiou2014]** Anastasiou–Borsten–Duff–Hughes–Nagy, PRL 113 (2014) 231606, [arXiv:1408.4434](https://arxiv.org/abs/1408.4434).
- <a id="ref-anastasiou2018"></a>**[anastasiou2018]** Anastasiou et al., "Gravity as gauge theory squared: a ghost story", [arXiv:1807.02486](https://arxiv.org/abs/1807.02486).
- <a id="ref-borsten2020"></a>**[borsten2020]** Borsten, Riv. Nuovo Cim. 43 (2020) 97 (review).
- <a id="ref-chy2014"></a>**[chy2014]** † Cachazo–He–Yuan 2014.
- <a id="ref-cheungshen2017"></a>**[cheungshen2017]** Cheung–Shen, “[Symmetry and Action for Flavor-Kinematics Duality](https://arxiv.org/abs/1612.00868)”. Physical Review Letters 118 (2017), 121601.
- <a id="ref-kazakovmigdal1993"></a>**[kazakovmigdal1993]** † Kazakov–Migdal 1993.
- <a id="ref-nicolis2009"></a>**[nicolis2009]** Nicolis–Rattazzi–Trincherini, PRD 79 (2009) 064036 (Galileon).

### Geometric flow, entropy and the bounce

- <a id="ref-perelman2002"></a>**[perelman2002]** Perelman, [arXiv:math/0211159](https://arxiv.org/abs/math/0211159) (2002).
- <a id="ref-friedan1985"></a>**[friedan1985]** Friedan, Ann. Phys. 163 (1985) 318.
- <a id="ref-liyau1986"></a>**[liyau1986]** Li–Yau, Acta Math. 156 (1986) 153.
- <a id="ref-bauer2015"></a>**[bauer2015]** Bauer–Horn–Lin–Lippner–Mangoubi–Yau, J. Diff. Geom. 99 (2015) 359.
- <a id="ref-munch2017"></a>**[munch2017]** † Münch, “[Li–Yau inequality on finite graphs via non-linear curvature dimension conditions](https://arxiv.org/abs/1412.3340)” (preprint, 2014). The original note’s 2017 publication date remains to be checked.
- <a id="ref-ollivier2009"></a>**[ollivier2009]** Ollivier, J. Funct. Anal. 256 (2009) 810.
- <a id="ref-tosatti2014"></a>**[tosatti2014]** Tosatti–Weinkove–Yang, “[Collapsing of the Chern-Ricci flow on elliptic surfaces](https://arxiv.org/abs/1302.6545)”. Mathematische Annalen, 362, 1223–1271 (2015).
- <a id="ref-poplawski2010"></a>**[poplawski2010]** Popławski, “Cosmology with torsion: An alternative to cosmic inflation”. Phys. Lett. B, 694, 181–185 (2010).
- <a id="ref-poplawski2010b"></a>**[poplawski2010b]** Popławski, “Radial motion into an Einstein-Rosen bridge”. Phys. Lett. B, 687, 110–113 (2010).
- <a id="ref-poplawski2011"></a>**[poplawski2011]** Popławski, “Matter-antimatter asymmetry and dark matter from torsion”. Phys. Rev. D, 83, 084033 (2011).

### Exceptional algebras and triality

- <a id="ref-viazovska2016"></a>**[viazovska2016]** Viazovska, “The sphere packing problem in dimension 8”. Annals of Mathematics, 185, 991–1015 (2017).
- <a id="ref-bannai1981"></a>**[bannai1981]** Bannai–Sloane, “Uniqueness of certain spherical codes”. Canadian Journal of Mathematics, 33, 437–449 (1981).
- <a id="ref-conwaysloane1999"></a>**[conwaysloane1999]** Conway–Sloane, “Sphere Packings, Lattices and Groups”. Springer, 290 (1999).
- <a id="ref-wybourne"></a>**[wybourne]** † Wybourne, “Exceptional Lie Groups in Physics,” Jucys Memorial Volume. Publication year and full details remain to be checked.
- <a id="ref-bartonsudbery2003"></a>**[bartonsudbery2003]** Barton–Sudbery, Adv. Math. 180 (2003) 596.
- <a id="ref-freudenthal1954"></a>**[freudenthal1954]** † Freudenthal (1954). Magic-square reference; exact work to be identified.
- <a id="ref-tits1966"></a>**[tits1966]** † Tits (1966). Magic-square reference; exact work to be identified.
- <a id="ref-springerveldkamp2000"></a>**[springerveldkamp2000]** Springer–Veldkamp, *Octonions, Jordan Algebras and Exceptional Groups* (2000).
- <a id="ref-baez2002"></a>**[baez2002]** Baez, “The Octonions”. Bulletin of the American Mathematical Society 39 (2002), 145–205.
- <a id="ref-mckay1980"></a>**[mckay1980]** † McKay 1980.
- <a id="ref-hurwitz1898"></a>**[hurwitz1898]** † Hurwitz 1898.
- <a id="ref-cartan1914"></a>**[cartan1914]** † Cartan 1914.
- <a id="ref-farnsworthboyle2015"></a>**[farnsworthboyle2015]** Farnsworth–Boyle, “[Non-Associative Geometry and the Spectral Action Principle](https://arxiv.org/abs/1303.1782)”. JHEP 07 (2015), 023.
- <a id="ref-boyle2020"></a>**[boyle2020]** Boyle, “[The Standard Model, the exceptional Jordan algebra, and triality](https://arxiv.org/abs/2006.16265)”. (2020).
- <a id="ref-furey2018"></a>**[furey2018]** Furey, “$SU(3)_C \times SU(2)_L \times U(1)_Y\,(\times U(1)_X)$ as a symmetry of division algebraic ladder operators”. The European Physical Journal C, 78, 375 (2018).
- <a id="ref-vogan2007"></a>**[vogan2007]** Vogan, “The Character Table for E8”. Notices of the American Mathematical Society (2007).

### Quasicrystals and lattice projections

- <a id="ref-elser1987"></a>**[elser1987]** Elser–Sloane, “[A highly symmetric four-dimensional quasicrystal](https://doi.org/10.1088/0305-4470/20/18/016)”. Journal of Physics A: Mathematical and General, 20, 6161–6168 (1987).
- <a id="ref-coxeter1973"></a>**[coxeter1973]** Coxeter, “Regular Polytopes”. Dover (1973).
- <a id="ref-baakegaehler"></a>**[baakegaehler]** † Baake–Gähler (symmetry of the Elser–Sloane quasicrystal).
- <a id="ref-dechant2016"></a>**[dechant2016]** Dechant, “The $E_8$ geometry from a Clifford perspective”. Advances in Applied Clifford Algebras, 27, 397–421 (2017).
- <a id="ref-schmidt2026"></a>**[schmidt2026]** Schmidt–Irwin–Urakhchina, “Radial Dual Lattice Graphs via Admissible Inversion: Exact Folding Operators for Eisenstein, Hurwitz, and $E_8$ Lattices — A Clifford-Algebraic $\mathrm{Cl}(8)$ Formulation”. Quantum Gravity Research / Cold Hammer R&D preprint (2026).
- <a id="ref-lehmer1933"></a>**[lehmer1933]** † Lehmer 1933.
- <a id="ref-coxetersalem"></a>**[coxetersalem]** † Gross; Hironaka; McMullen. Work on Coxeter elements of $II_{9,1}$ and Salem numbers. Separate works are intended; exact citations to be identified.

### Indefinite inner products and higher derivatives

- <a id="ref-bognar1974"></a>**[bognar1974]** Bognár, Indefinite Inner Product Spaces (1974).
- <a id="ref-azizoviokhvidov1989"></a>**[azizoviokhvidov1989]** Azizov–Iokhvidov, Linear Operators in Spaces with an Indefinite Metric (1989).
- <a id="ref-paisuhlenbeck1950"></a>**[paisuhlenbeck1950]** Pais–Uhlenbeck, Phys. Rev. 79 (1950) 145.
- <a id="ref-stelle1977"></a>**[stelle1977]** Stelle, PRD 16 (1977) 953.

### Other connections retained from the original note

- <a id="ref-duboisviolettetodorov2016"></a>**[duboisviolettetodorov2016]** † Dubois-Violette–Todorov (2016), exceptional Jordan-algebra comparison. Exact joint reference to be identified; Boyle’s separate triality paper is listed as [boyle2020](#ref-boyle2020).
- <a id="ref-chester2023"></a>**[chester2023]** † Chester–Marrani–Rios 2023 (magic star).
- <a id="ref-feruglio2017"></a>**[feruglio2017]** † Feruglio 2017 (modular-form Yukawas).
- <a id="ref-cosmohedron2026"></a>**[cosmohedron2026]** Ardila-Mantilla–Arkani-Hamed–Figueiredo–Vazão (2026). [arXiv:2603.03425](https://arxiv.org/abs/2603.03425). The original note records the Catalan-number comparison as not a forced bridge.

### Heegner heights and modular generating series

- <a id="ref-grosszagier1986"></a>**[grosszagier1986]** Gross–Zagier, “[Heegner points and derivatives of L-series](https://people.math.harvard.edu/~gross/publications.html)”. Inventiones Mathematicae 84 (1986), 225–320.
- <a id="ref-grosskohnenzagier1987"></a>**[grosskohnenzagier1987]** Gross–Kohnen–Zagier, “[Heegner points and derivatives of L-series II](https://people.math.harvard.edu/~gross/publications.html)”. Mathematische Annalen 278 (1987), 497–562.
- <a id="ref-kohnenzagier1981"></a>**[kohnenzagier1981]** Kohnen–Zagier, “[Values of L-series of modular forms at the center of the critical strip](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/BF01389166/fulltext.pdf)”. Inventiones Mathematicae 64 (1981), 175–198.
- <a id="ref-kolyvaginlogachev1989"></a>**[kolyvaginlogachev1989]** Kolyvagin–Logachev, “[Finiteness of the Shafarevich-Tate group and the group of rational points for some modular abelian varieties](https://m.mathnet.ru/php/archive.phtml?jrnid=aa&option_lang=eng&paperid=47&wshow=paper)”. Algebra i Analiz 1, no. 5 (1989), 171–196.
- <a id="ref-borcherds1996"></a>**[borcherds1996]** Borcherds, “[Automorphic forms with singularities on Grassmannians](https://arxiv.org/abs/alg-geom/9609022)” (preprint, 1996).

### Observational inputs cited in this note

- <a id="ref-codata2018"></a>**[codata2018]** Tiesinga–Mohr–Newell–Taylor, “[CODATA recommended values of the fundamental physical constants: 2018](https://journals.aps.org/rmp/abstract/10.1103/RevModPhys.93.025010)”. Reviews of Modern Physics 93 (2021), 025010. This is the 2018 adjustment used for the alpha calibration, not CODATA 2022.
- <a id="ref-parker2018cs"></a>**[parker2018cs]** Parker et al., “Measurement of the fine-structure constant as a test of the Standard Model”. Science, 360, 191–195 (2018).
- <a id="ref-morel2020rb"></a>**[morel2020rb]** Morel et al., “Determination of the fine-structure constant with an accuracy of 81 parts per trillion”. Nature, 588, 61–65 (2020).
- <a id="ref-fan2023electron"></a>**[fan2023electron]** Fan et al., “Measurement of the Electron Magnetic Moment”. Physical Review Letters, 130, 071801 (2023).
- <a id="ref-fermilab2023muon"></a>**[fermilab2023muon]** Aguillard et al., “Measurement of the Positive Muon Anomalous Magnetic Moment to 0.20 ppm”. Physical Review Letters, 131, 161802 (2023).
- <a id="ref-pdg2022"></a>**[pdg2022]** Workman et al., “Review of Particle Physics”. Progress of Theoretical and Experimental Physics, 2022, 083C01 (2022).
- <a id="ref-planck2018"></a>**[planck2018]** Aghanim et al., “Planck 2018 results. VI. Cosmological parameters”. Astronomy & Astrophysics, 641, A6 (2020).
- <a id="ref-bicepkeck2021"></a>**[bicepkeck2021]** BICEP/Keck Collaboration, “[Improved Constraints on Primordial Gravitational Waves using Planck, WMAP, and BICEP/Keck Observations through the 2018 Observing Season](https://arxiv.org/abs/2110.00483)” (2021). Historical tensor bound used in §10.
