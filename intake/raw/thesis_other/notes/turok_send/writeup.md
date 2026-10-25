# Letter to Neil Turok — the email body (2026-08-30, v5). DRAFT — Tom edits before sending.

Subject: two sign typos in 2608.12210, and some examples for your §5

To: Neil Turok, Maegan Anderson, Sam Bateman, Franz Herzog (all as To, not cc)

Hi Neil, Maegan, Sam, Franz,

I went through the arXiv version of "On divergences in a four-derivative scalar field theory"
(2608.12210) carefully enough to redo the RG consistency of §6 in sympy, and I think two signs in the
tables are off. In (6.14) the two-loop λ₄³ term of β₄ is printed as −(80/9)λ₄³; the +40/(9ε) pole in
(6.11) gives +(80/9), and with the minus sign the trajectory λ₄ = −½λ₃² isn't preserved at two loops
(β₄ + λ₃β₃ leaves 20λ⁶/9 behind). In (6.12) the 1/ε² coefficient of λ₄³ is printed as −5600/27 and I get
+5600/27 — that's the one change that makes δ₂ reduce to your (6.19) on the perfect-square line, and it's
what the pole recursion gives once β₄ is fixed. Everything else checks to zero residual (δ_σ, δ₁, β₃, γ_σ,
the 1/ε³ terms, the six-loop lift through g = −3λ²), and (6.20) then holds at three loops exactly. Script
attached; apologies if this is already fixed in a later version.

I also noticed the line in §5 about wanting other examples of a gravitational Ward identity protecting a
structural property of a flat-space theory. I think I have some. They come out of my own work, so I have
to say what that is first.

My hypothesis is that spacetime is made of very small black holes — Kerr, or really Myers–Perry in eight
dimensions, with several spin axes — packed in a lattice. I've been drawing on your work, on
Arkani-Hamed's (Kerr as the minimally coupled spinning object), on Hartnoll's (the primon gas from BKL)
and on others to put it together. I know how this reads: fitting, crank city. I didn't start out like
this. But what I keep finding, and it is well out of my depth, is that the geometry and the action of
these Planck-sized black holes seem to be doing number theory rather than just being described by it.
The same objects keep landing on the Leech lattice and the Monster, and the route to them runs through
your own CPT mirror — I'll come to it below. There are also hints toward string theory that I don't have
the training to run down. So I'll give you the math and you can decide what it is.

The cell first, because it's where the numbers start. An equal-spin Myers–Perry black hole in d
dimensions has extremality ratio r₊/a = 1/√(d − 3), and that is golden — 1/√5 = 1/(φ + 1/φ) — at d = 8
and at no other even dimension; the rotation group SO(7) has rank three, so the cell has three equal
spins and one axis left over. Those are elementary facts. Setting three spins equal enhances the
isometry from U(1)³ to U(3) = U(1) × SU(3) — a GR theorem (Emparan–Reall; Gibbons–Lü–Page–Pope) — and I
read the SU(3) as colour and the U(1) as the photon. The cell is extremal, so its Hawking temperature is
exactly zero and it doesn't evaporate; by Arkani-Hamed–Huang–Huang and Arkani-Hamed–Huang–O'Connell it
is the unique elementary minimally-coupled spinning object; and it saturates the BPS bound, so by
Ferrara–Kallosh–Strominger and Moore its near-horizon moduli are attractor points — algebraic, CM points
in class fields — which is the mechanism behind everything arithmetic that follows. Every integer below
is introduced where it is computed — a row sum, a trace, a count of curves, a genus, a class number, a
walk count — and I'll try not to use one before it has been earned.

The arithmetic of the lattice is a graph: the supersingular elliptic curves mod 167, 15 of them, each
joined to 3 neighbours by degree-2 isogenies. Its adjacency matrix B₂(167) is a 15×15 non-negative integer
matrix with row sums 3 — Sage builds it in one line, `BrandtModule(167).hecke_matrix(2)`. Why elliptic
curves, and why supersingular, is a reading but a concrete one: equatorial orbits round a Kerr geometry
are elliptic-integral curves, so the 15 curves are the cell's 15 stable orbital topologies and a
2-isogeny is a period doubling; and inside the ergosphere frame-dragging makes the angular-momentum
algebra non-commutative, which is exactly what "supersingular" means — the endomorphism ring is a
maximal order in a quaternion algebra rather than a commutative one. The 15 also comes from the cell's
own isometry: the adjoint of SU(4) has dimension 15, and under the equal-spin U(3) it branches as
1 + 8 + 3 + 3̄ = 1 + 14 — a singlet, which is the photon, and a 14, which is the genus of X₀(167) and the
dimension of the cuspidal space. (The branching is representation theory; that the cuspidal space is
that 14 is my identification.) Each of the 15 curve types carries exactly 16 of the 240 E₈ roots — one
SO(10) generation — and the 240 roots partition into 15 independent sets of 16, verified on the root
system. By Eichler's basis theorem and Jacquet–Langlands the cuspidal eigenvalues of B₂(167) are the
Hecke eigenvalues of the weight-2 newforms at level 167, so Deligne's theorem bounds every non-trivial
eigenvalue by 2√2: it's a Ramanujan graph. The spectrum is 3, a golden pair {1/φ, −φ}, and twelve
algebraic numbers with Galois group S₁₂, and it has eight positive and seven negative eigenvalues — hold
on to that (8, 7), because most of what follows is that one split read at different scales. There's one
such matrix T_q for each prime q (degree-q maps instead of degree-2), they all commute, and by Eichler
they are the inner automorphisms of the quaternion order — which in Connes' language are the gauge
transformations, so the four forces below are four commuting gauge transformations of one algebra.
Everything from here on is a theorem about the matrix or a computation on it; the black holes are how I
got to it, not something the math depends on.

Why 167, since that's the first question. It isn't chosen; it's where a construction stops. The golden
pair {1/φ, −φ} is an exact eigenpair of the 2-isogeny matrix at exactly four primes — 23, 67, 107, 167 —
whose graph sizes 3, 6, 10, 15 are the dimensions of so(3), so(4), so(5), so(6): each rung adds one shell
of rotation planes, with steps 3, 4, 5, and the tower stops at 15 because so(6) ≅ su(4) is the cell's
isometry; no golden prime has 21. 167 is the terminus of that rule. The construction itself runs at every
prime, and the other primes do work: the prime is the level, and the level picks the particle — the
forces sit at the degree of the maps, q = 2, 3, 5, 7, on one graph, and the levels 197, 263 and 349 are
the electron, muon and tau. Two checks I'd offer rather than more selection criteria. Run the α
fixed-point map (defined below; its integer part is a walk count, not the measured value) at every prime
from 11 to 691 with no selection, and the fixed point sorts by p mod 12: the primes where j = 1728 is
supersingular (p ≡ 7, 11) land at 137.030–137.036, the others at 137.002–137.010, and the four that
actually cross the measured value are all ≡ 11, as at 167. And a single elliptic curve picks out the same
four levels from the other side: impose the FCC coordination counts 5, 4, 6, 11 as point counts at 2, 3,
5, 7 and exactly one curve of good reduction below conductor 10⁴ satisfies them — y² + y = x³ − 5x + 4,
conductor 197, c₄ = 240 — and its point counts at 167, 263, 349 are 156 = 12·13, 238, 370. Against the
Heegner neighbour 163, for what it's worth: the class number of ℚ(√−167) is 11 (at 163 it is 1), both CM
curves j = 0 and j = 1728 are supersingular (p ≡ 11 mod 12; at 163 only j = 1728), the wild factor is a
single S₁₂-irreducible (at 163 it splits 5 ⊕ 7), the genus is 14 (13 at 163), and the 6-walk count is
144 (117 at 163; 144, 159, 141 across the three genus-14 primes 167, 173, 181). Those were checked with
167 already in hand, so they are a comparison and not a selection, and I haven't shown any of them
minimal. The lepton levels have no golden pair; the remainder when you divide their characteristic
polynomials by T² + T − 1 grows with the lepton mass.

Before the examples, the picture, so the words mean something. The cell's three-dimensional slice is the
cuboctahedron — twelve vertices, the FCC coordination shell — and it isn't rigid: Fuller's jitterbug,
v(t) = (±1, ±t, 0) and cyclic permutations, runs the same twelve points through the icosahedron at t = φ
and down to the octahedron at t = 0, exact in ℚ(√5). The cuboctahedron at t = 1 is flat space, and it's
a saddle — the Higgs saddle: pushed through the golden fold of E₈ it is the only jitterbug state that
sits on both shells at once, six roots rational and six golden, half Euclidean and half Lorentzian. Roll
off it one way, toward the icosahedron, and you're in the shear channel that carries α; roll off the
other way, toward the octahedron and on down to a point, and you're in compression, which is gravity,
with the BKL collapse at the far end — the regime your free boundary condition excludes. Time is the axis
this happens along. The cells have one dynamical property, spin, and the bulk's spin has a handedness;
that handedness is the ABC stacking of the FCC, and the [111] body diagonal it picks out is the arrow of
time, the axis gravity compresses along, and the photon — the constant vector is the [111] direction.
Each individual spin axis sits at the magic angle to it (cos² = 1/3) and the three colour directions,
the face diagonals, at cos² = 2/3; the three colours sum to exactly twice the time axis, so
colour-neutrality is alignment with time, and a single coloured excitation cannot propagate forward in
time on its own — confinement as geometry, before any dynamics. Colour is what's left when you pin the
axis: the stabiliser of a unit imaginary octonion inside G₂ is SU(3), a theorem, and the three colour
directions are the imaginary octonions orthogonal to [111] — time acts as the projection, and what
projects out perpendicular to it is colour. And mass, in this picture, is closure failing: a collective
mode has to close the colour cycle (period 3) and the phase cycle (period 12² − 1 = 143) together, which
the photon does at lcm(3, 143) = 429 cells; the electron's mode spans 4 × 107 = 428, one cell short, and
the phase it fails to return by, 2π/143, is its rest energy. Light is what closes; mass is what doesn't.

What makes this more than a picture is that the flat-space physics comes out of one integer identity.
The twelve FCC neighbour vectors are a tight frame, Σ n̂ ⊗ n̂ = 4·I₃, and with the frame weight 3/12 the
identity d·σ₁/Z_A = 3 × 4/12 = 1 gives the Minkowski interval and γ = (1 − v²/c²)^{−1/2} exactly; the
same neighbour sum gives the Schrödinger equation with coefficient 1/(2d) (the lattice dispersion matches
k²/2d to six figures), its transverse part gives Maxwell's equations in Coulomb gauge, its Green's
function gives the 1/r potential, and its non-backtracking 2-walk count, 20, is the Einstein–Hilbert
coefficient in the spectral action of the operator. The speed of light is c = q + 1 = 3 in lattice units
— the row sum, which is the Ward identity — and v < c is Deligne's theorem, since no non-trivial
eigenvalue reaches the row sum. The same number does one more job: the Tsirelson bound on quantum
correlations, 2√2, and the Ramanujan bound on this graph's eigenvalues at q = 2 are the same number, so
Bell's inequality is a theorem about the graph. The objection you will raise first — how can a lattice be
Lorentz invariant — has a three-part answer. The 240 roots of E₈ form a spherical 7-design
(Bannai–Sloane; Venkov), so every moment through degree seven is exactly isotropic, the structure factor
is 240 + 30|q|² + (3/2)|q|⁴ + … with the first possible anisotropy at degree 8; the pixel is
Planck-scale, some seven orders below the fast-radio-burst and GW170817 dispersion bounds; and every
observer, clock and probe is itself an excitation of the same medium, so the preferred direction is not
one anyone can see from inside. Why three dimensions: the only square Fibonacci number is 144
(Ljunggren–Cohn), and 12 is the only kissing number whose square is Fibonacci, so the golden arithmetic
is self-consistent only at d = 3 — with Hales' theorem, the crystallographic restriction and Perelman's
d = 3 geometrisation saying the same thing from their sides. All of that is computation on the actual
vectors and matrix; "= the metric" is the reading.

Here are the examples.

The first is the Ward identity itself. Treat the graph as a lattice gauge theory — by Matsuura–Ohta its
Ihara zeta is a Kazakov–Migdal partition function, with the isogenies as the link variables — with
Hamiltonian (q+1)I − T_q. The photon is the constant vector, at eigenvalue exactly zero, because the rows
sum to q+1. That's an identity, exact at every vertex and every level. Every other state sits above
(√q − 1)² by Deligne. So you have a massless photon and a mass gap, both flat-space statements, one
protected by an identity and the other by an inequality, and the gap between the two kinds of
protection is the mass gap. The row-sum identity is doing what your (5.8) does: the T_q commute, there's
one coupling, nothing independent to renormalise. It also fixes the positivity the rest needs — with
Gershgorin it forces H = 3I − B ⪰ 0, which is what makes the Krein quantisation below unitary.

The second is where the gravity comes in. Put the Ollivier–Ricci curvature on the edges and run the Ricci
flow. Perelman's entropy monotonicity — the diffeomorphism-invariant identity of the
Einstein–Hilbert-plus-dilaton action, which by Friedan constrains the RG flow of a non-gravitational sigma
model — has a discrete form due to Münch, and on this graph it's monotone by Deligne ⇒ Li–Yau ⇒ Münch,
every link published. Along the flow three bridge edges collapse and the graph splits, 15 = 12 + 3: a
12-vertex core that keeps the golden pair, plus three isolated vertices. Twelve is the cuboctahedron's
vertex count, and I read the core as the flat slice — the flow producing it rather than my assuming it.
The gap doesn't close along the flow; it grows, by about 1.2× at q = 3. That's the shape of your sentence
as I understand it: the identity lives in the gravitational parent, what it protects is a property of
the flat gauge theory, and it holds for all t rather than order by order. The flow also sorts the
coupling: the 6-walk count 144 needs all fifteen vertices, including the three the flow strips, while
the golden pair's discriminant 7 lives entirely in the core — so α⁻¹ = 144 − 7 is UV walks minus IR
geometry, the modes that are not pure geometry. Run the same curvature at the other frequencies and the
four forces sort themselves: the mean curvature is −0.175 at q = 2, −0.031 at 3, −0.022 at 5, +0.167 at 7,
and across every prime q up to 167 it changes sign exactly once, at q = 7, where I place gravity; the
last negatively curved edge disappears at q = 13. At q = 2 the flow strips the three matter vertices off
the core — confinement, and it runs 5.4 times faster than the heat kernel mixes, which is why geometry
crystallises before it thermalises — and at q = 7 the same bridge edges carry negative curvature and
grow, so the gravitational flow binds the matter the electromagnetic flow stripped. The compression
happens once and then the core breathes between cuboctahedron and icosahedron without disconnecting:
gravity is the compression, electromagnetism the breathing. One more half of "why gravity is weak" comes
from the same spectrum read as kinematics: the phase of the golden pair on the Ramanujan circle gives
cos²θ = 1/8 at q = 2 and 25/28 at q = 7, which reads as 12.5% rest mass for the electromagnetic
condensate and 89% for the gravitational one — gravity's condensate has almost nothing left to
propagate. And reading the gap at each q as a redshift gives a Schwarzschild profile with the horizon at
q = 13; at the level prime itself T_p is the Atkin–Lehner involution, whose fixed-point count is
Deuring's count of 𝔽_p-rational supersingular curves — a class-number formula — and at the seven levels
it comes out 3, 2, 6, 11, 5, 13, 7: the singularity of each level is a class number, and the vacuum's is
11 again.

The third is your ghost parity, and it's the one I'd most like you to look at, because it's the same
(8, 7) doing everything your Ostrogradsky programme needs. Weight-symmetrise the matrix, S = D^{−1/2} B
D^{1/2} with D the automorphism weights, and the energy form ⟨x, Sy⟩ has inertia (8, 7) and is
non-degenerate: a Pontryagin space Π₇, fundamental symmetry κ = sign(S), κ² = 1, seven negative
directions carried rather than discarded, and the golden pair straddling the sign, 1/φ on the positive
side and −φ on the negative. The pair is also the root-number −1 sector of the level — the one newform
orbit with L(f, 1) = 0 exactly, rank one — while the twelve wild forms have root number +1; so the
CPT-odd sector is an L-function fact before it is a physics reading. Now the four-derivative operator on
that space is H² = (3I − B)². Its unique zero mode is the photon. Its sector energies are integers: the
two-derivative energies Σ(3 − λ) over photon, golden pair, wild twelve are 0, 7, 34 — the 7 is the
144 − 137 of α and the 34 the proton's integer — and the four-derivative ones Σ(3 − λ)² are 0, 27, 134,
the golden pair's 27 being |det B|. (I'll say honestly that the four-derivative energy lands on a
framework integer only at q = 2 and q = 5; at q = 3, 7 it is prime and I don't read it.) H² commutes
with the Atkin–Lehner involution W, and that's what decouples the ghost — your route to unitarity, on a
finite matrix; the Stelle curvature-squared coefficient of the spectral action is a₄ = 38 = 27 + 11, and
the Chamseddine–Connes gravitational coefficients that go with it are 18, 11 and 30 (Weyl², Pontryagin,
normalisation). And the seven negative modes do three things at once. In the primon-gas partition
function Π 1/(1 − qλ) the eight positive modes condense — the first pole is the photon, at q = 1/3 —
while the seven negative ones never do, since 1/(1 + q|λ|) < 1 for every q: they're the stable floor at
every coupling, the reason the collapse can't complete. In a toy Friedmann model they play the role of
the a⁻⁶ torsion term in Popławski's ECKS cosmology and produce a bounce; independently, the curvature is
capped, because the curvature is the spectral gap and Deligne bounds it by 3 + 2√2 — a singularity isn't
avoided, it's unrepresentable. So in one sentence: gravity forms because the eight condense, the universe
bounces because the seven cannot, and the theory is unitary because the seven are carried rather than
discarded. The 8 − 7 = 1 is the one time direction. And the same 8 > 7 is vacuum stability: the Hessian
of the effective action at its saddle is positive because the eight positive modes outweigh the seven
negative. That's a theorem about the eigenvalue count; the ergosphere reading of the indefinite metric is
mine.

The fourth is the Wick rotation, and with it the double copy. The Elser–Sloane fold E₈ → H₄ ⊕ φH₄ is a
4×8 matrix whose entries are the units of ℤ[φ] — forced, because E₈ is the icosian ring, rank four over
ℤ[φ], and the fold is a change of scalars — and it is conformal, RRᵀ = (5 + √5)I₄. It puts the 240 roots
on two shells, |Rr|² = 4 and 4φ², eight of each per curve type; the central shell of the full projection
has 144 roots, which is the fifth independent reading of the 144 in α (walk count, kissing number
squared, E₈ fourth moment, 7-design constant, central shell). The product of the two shell norms, root by
root, is the field norm 16. So the rotation between the periodic sector and the golden one is the Galois
conjugation √5 → −√5, and the only invariant you can build from the projected momenta is rational and
flat. I should be exact about what that does and doesn't give you for your dimension-zero scalar: the
bare four-derivative Green's function on the graph is not scale-invariant (its diagonal spread is 3.1 at
q = 2, because two of the fifteen cells have extra automorphisms), so the flatness is not a property of
the arithmetic alone; it lives in the CPT-invariant observable, the field norm, and the one premise is
that the rotated roots are the dim-0 momentum modes. The same conjugation gives the curvature its
universal part: the FCC magic angle has tan² = q, the fold's angle has tan² = φ², and the deficit φ² − q
is +1/φ at q = 2 and −1/φ² at q = 3 — it changes sign between electromagnetism and the strong force,
exact in ℚ(√5), and the unit step from q = 2 to q = 3 is golden-sectioned, 1/φ + 1/φ² = 1. Add the
level-specific part, the norm of the golden newform's eigenvalue at q, and the curvature is −2, 0, 12, 34
at q = 2, 3, 5, 7: the strong vacuum is Ricci-flat, and 34 at the gravitational frequency is the proton's
integer. The double copy shows up on the walk counts as colour-kinematics squares, 4·5 → 25 and 3·6 → 36,
the latter your Fradkin–Tseytlin count — and the factor of two itself is the Atkin–Lehner mirror:
electromagnetism is the amplitude going out, gravity is the amplitude going out and coming back, which is
your rapidity doubling w → 2w and, at the quantum scale, the Born rule (an amplitude times its
time-reverse). One involution, three scales.

What made me take any of this seriously is that the numbers follow from the same structure, with the
electron mass as the only input, and that one small machine runs for every one of them. Let me put the
machine on the table first, because it's the joint everything else hangs on. Each quantity is an integer
backbone — a walk count on the graph — times the anchor mass, plus a correction written as eight digits in
base 240, the E₈ root count. The eight digits are the unique solution of Ac = r, where A is an 8×8
integer matrix that contains no data at all: its rows are eight fixed linear functionals of the digit
generating function g(x) = Σ c_k x^k — the values g(1) and g(−1), the derivatives g′(1) and g′(−1), the
real and imaginary parts of g(i), and the two mod-3 sums; the ℤ/12 = ℤ/4 × ℤ/3 channels of the graph —
with det A = −768 = −48·16, and it is the same A for every particle. The right-hand side r is the
particle's eight constraint values. For α those eight are derived from walk-count polynomials on the
graph, and CODATA was used afterwards only as the check: its first five digits agree with the derived
ones, and digits four through eight are a stake I can lose. For the masses the eight values are integers
of the graph's vocabulary, one per channel — g(1) = 8·5 = 40 for the proton, 2⁵ = 32 for α, and so on —
and I'll say exactly where that leaves things: the rule producing each particle's eight values as
functions is identified channel by channel, not derived, so for the masses "forced" means forced given
r. What carries the masses is that one A produces sub-ppm values for the pion, proton, neutron, Z and
Higgs at once, and that the particles reference each other inside their digits in ways a per-particle
fit has no reason to produce — I'll give you those below. So: for α the residual-absorption objection is
closed; for the masses it is answered by simultaneity and cross-reference, not by derivation, and I'd
rather you saw that boundary than not.

And before the numbers, where they die, since a list of matches proves less than one thing that can fail.
The five-loop QED coefficient: the framework gives C₅ = −3 C₄ ≈ 5.74, with the ratio −n_c a conjecture
rather than a derivation (the derivation would be Picard–Fuchs on the five-loop variety, and I don't have
it), against Volkov's 2024 value 5.89 ± 0.06 — 2.5σ, and it stands or falls when that calculation is
settled. Dark energy: Ω_Λ = 13/19 = 0.684 with w = −1 and no dynamics — 0.07σ from Planck, 1.8σ high
against DESI+CMB, and if DESI's preference for dynamical dark energy hardens this is wrong. The neutrino
sum, 0.06 eV with the lightest massless — yours too; DESI's bound is 0.072 and falling. The tau anomalous
moment, a_τ = 0.00116144, with no adjustable term. A second scalar at 95.7 GeV (95.3 from the tree
backbone) against the 95.4 GeV diphoton excess — Run 3 decides. Exactly four leptoquark flavours, where
SU(5) says six and SO(10) twelve. And the polylogarithm arguments at five loops, which should be drawn
from {1/2, 1/7, 1/9, 1/26, 1/28} — I'll explain that one when I get to QED. Each of these is someone
else's measurement or calculation.

Start with the coupling the Ward identity fixes. The integer first, because it's a computation and not an
input: the closed non-backtracking 6-walks number 144 (the Chebyshev recurrence f_k = B f_{k−1} − 2 f_{k−2}
on the matrix), the golden pair's Hashimoto discriminant at q = 2 is Tr(a₂)² − 8 = −7 — the seven modes
that can't close, and Deligne's bound is what makes it 7 — and 144 − 7 = 137. Yes, 144 − 7 is one
combination of the graph's integers, and you're right to ask why that one; the two answers I have are the
selection-free fixed-point scan above and a second route to the same integer from the gauge side, in a
moment. The photon is the identity mode; its coupling to the rest of the graph is the resolvent, β ↦
137 + Tr[B(βI − B)⁻¹], a contraction with rate 1/5808, and α⁻¹ is its fixed point: the resolvent adds
0.0319, the forced digits [1, −2, 16, −8, −97, 113, 35, −26] — an E₈ lattice vector, as it happens — add
0.0041, and the total is 137.035999. The gauge-side route, which I like better as physics: the FCC
Voronoi cell holds spherical harmonics up to some l_max with (l_max + 1)² modes, 144 = 12² forces l_max =
11 (and only in three dimensions, Ljunggren–Cohn again), the cubic group blocks exactly six of those
harmonics on the cell's twelve rhombic faces — the A₂ sector at l = 3, 6, 7, 9, 10, 11, a character
computation — plus the one [111] time mode, so seven are trapped and 137 propagate. The pure-gauge
β₀ = 11 is the cap and the six-flavour β₀ = 11 − 4 = 7 is the blocked count: the matter prime and the
frustration are one cap read twice. And one diagnostic I'd point at: push α through the bound-state
formula every mass uses — backbone plus digits, no resolvent — and you get 137.004, 232 ppm off, while
every bound state lands at sub-ppm without a resolvent. The engine says on its own that α runs and
masses don't.

Run the same fixed point at q = 3 and you get the strong coupling: the backbone is the trace of T₃², which
is 72 = 12·6 = 8·9, so α_s = 1/√72 = 0.1179 against 0.1180(9). The two condensates differ only in density
— the strong one's partition shift is about sixty times the electromagnetic 0.032, with the opposite sign
on its correction — and both are contractions from any start. All four forces are this. The gap (q+1) −
max|λ_cusp| at q = 2, 3, 5, 7 on this graph is 0.361, 0.635, 1.793, 3.194, increasing with q, so gravity
at q = 7 is the most deeply condensed of the four and the weakest at low energy for exactly that reason;
the strong/electromagnetic gap ratio is 1.76 ≈ √3, the colour factor. They're woven rather than
independent: Tr(T₂T₇) = Tr(T₃T₅) = 22 and Tr(T₂T₅) = Tr(T₃T₇) = 16, so swapping {2, 5} ↔ {3, 7}
exchanges electromagnetism with the strong force and the weak force with gravity at once. The traces of
T_q² are 50, 72, 136, 192, and Tr(T₅²) + 1 = 137 — the α backbone read off the weak spectrum; none of
these hold at the lepton levels. The weak force and gravity then have algebraic characters I find hard to
argue with. At q = 5, which is the discriminant of the golden polynomial, 5 ramifies in ℚ(√5) and the
golden pair collapses to (T + 1)²: the golden irrationality dies at exactly the weak frequency, the
Hashimoto phase there is the only rational one of the four (|Δ₅| = 16 = 4²), and the gap is 4/φ². At
q = 7, which is inert in ℚ(√5), the golden factor becomes T² + 5T + 5 — shifted, still irrational. The
weak force breaks the golden structure; gravity deforms it. The frustrated fraction of each force's
angular budget, |Δ_q|/4q, is 7/8, 11/12, 4/5 and 3/28 — gravity has almost nothing left unfilled, the same
statement as the 89% above. And the four split into two tiling pairs by the Chebyshev value 2cos(π/n) at
n = 4, 6, 5, 7: √2 and √3 tile three-space, φ and 2cos(π/7) don't. Confinement is a tiling closing;
electroweak breaking is a tiling failing.

Λ_QCD comes out three ways that agree. The running between the q = 2 and q = 3 scales gives 213 MeV; the
closed form m_e φ¹⁴ (145/144)/2 gives 216.9 against 217 ± 16, with 14 = dim G₂ the exponent; and the
three-flavour non-perturbative value m_p · 7/20 = 328 MeV against 332 ± 17, where 7/20 is the
frustrated-to-propagating ratio that reappears in the Higgs vev and in the Z-pole vertex correction. The
β-function coefficients are spectral data: β₀ = 11 is the cubic power sum of the twelve wild eigenvalues,
β₁ = 102 = 2·3·17, and 7 + 11 + 37 + 47 = 102 is the total subtracted from 144 across the coupling, the
Higgs, the electron (144 − 37 = 107) and the Z (144 − 47 = 97) — four backbones that are 144 minus a prime
each, and that 4-partition of 102 into particle backbones is unique. The glueballs are Λ_QCD times 8,
11, 12 and 7 — dim SU(3), β₀, the kissing number, the frustration: 1704, 2343, 2556, 1491 MeV against
1710(50), 2390(120), 2560(120), 1505(30), the four tiling classes of the crystallographic restriction,
with string tension σ = 4Λ² and m₀₊₊/√σ = 4. The Chamseddine–Connes gravitational coefficient (−18 C² +
11 R*R*)/30 has all three integers here — 18 = 3·6, 11, 30 = h(E₈) — and its Weyl/Pontryagin split is
the per-force curvature above: at q = 3 the conformal +1 and the matter −1 cancel, which is why the
strong vacuum is Ricci-flat and the glueballs sit on a flat point. Held lower, because it identifies
coefficients and does not derive the form: the five Bethe–Weizsäcker coefficients are ratios of these
integers — a_V = 63/4, a_S = 89/5, a_P = 5√5 exactly on the AME-2020 figures, the other two within 1.3% —
and the magic numbers 20 and 50 are the graph's non-backtracking and closed 2-walk counts.

Then your own objects, starting with BTV's fixed point (12, 48, 36, 0), because every integer in it has a
home here and the homes are related. 12 is the core the flow leaves — and it's forced, since the twelve
gauge bosons and the cell's twelve nearest neighbours are the same twelve (8 + 3 + 1 under the colour
stabiliser). 48 is the three stripped vertices times the 16 roots each carries, and also the sum of the
four levels' class numbers, 11 + 10 + 13 + 14. 36 is three things that agree: the colour-kinematics
square above; the Brandt module with orientation data (42-dimensional) minus its six interface modes;
and the total CPT asymmetry of the tower, which I'll explain in a moment. Your three anomaly conditions
have a one-dimensional nullspace, and its ray is exactly (n_A : n_F : n_{s,1} : n_{s,0}) = (1 : 4 : 0 : 3)
— four mutual nearest neighbours and three colours — and your 1 : 4 : 6, which you note is the N = 4
ratio, is here 1 : σ₁ : Z_B, one site, four mutual nearest neighbours, six square plaquettes; you see
supersymmetry, I see FCC coordination, and it may be why this thing looks near-supersymmetric without
anyone imposing it. Your residual β_{1/G} coefficient is 36 again. And n₀ = 0 — no fundamental scalar — is
what the graph says too, and it says how. The Higgs mechanism here is the convergence of the α
iteration: the cuboctahedron is the symmetric unstable saddle, the iteration rolls off it and converges
to β* = α⁻¹, the broken vacuum, and the masses crystallise at their walk-count backbones. The order
parameter is the closure defect of the colour braid — zero at the cuboctahedron, a Mexican hat below it —
and the photon is its Goldstone mode, the lepton its radial mode. The Higgs mass is the radial stiffness
of that fixed point — 133 = 144 − 11 proton masses at tree level, 133.49 with its digits, 125.25 GeV — and
α is the angular rate, the photon running round the brim; same hat, two modes, one massive and one not.
The effective action −z + log det(zI − B) + 122 log z has its stationary point at α⁻¹ and its Taylor
coefficients are the walk counts (the 122 is the one integer in it I haven't derived). Your
dimension-zero (□φ)² scalar has a cosmological output: its scale-invariant spectrum's tilt is
n_s = 27/28, the golden pair's four-derivative energy over dim SO(8), 0.9643 against Planck's
0.9649 ± 0.0042. And your group's own quasicrystal is here too: Boyle–Mygdalas' Salem scale factor on
II_{9,1}, 1.17628, sits 0.2% from φ^{1/3} — one third of a golden fold per step, one colour at a time.

Now the CPT mirror, which is where the entropy, the Leech lattice, and your cosmology come in together.
The Atkin–Lehner involution W commutes with the matrix, so every mode has a definite W = ±1. At 167 the
photon and all twelve wild modes are W = +1 — time-symmetric — and the golden pair {1/φ, −φ} is exactly
the W = −1 sector, the only part of the spectrum that flips under the mirror; the photon is W = +1 at
every level, and the W = −1 sector is exactly the golden polynomial T² + T − 1 at 167 and at 107 and at
no lepton level. That split is your universe / anti-universe pair on a finite object — and Boyle–Deng's
two-sheeted Kähler–Dirac fermions, with the reality condition pairing every particle on one sheet with
its mirror on the other, are the same ±1 split with the root-number pairing as the reality condition.
W = +1 is the CPT-symmetric background, W = −1 is the chiral sector that tells forward from backward,
and the asymmetry at the vacuum, 13 − 2 = 11, is the QCD coefficient. Across the four levels the
asymmetries N₊ − N₋ are 11, 5, 13, 7, and they sum to 36 — that's the third face of your Fradkin–Tseytlin
count: the 36 scalars that make gravity UV-finite are the 36 modes of CPT asymmetry the mirror
produces. Your ℤ₂ that keeps the dark-matter neutrino stable and this W are the same order-2 involution,
one read cosmologically and one arithmetically; the dark-matter mass itself comes out on the lepton
ladder, 3φ⁵⁵ m_e = 4.8 × 10⁸ GeV, 0.3% from your 2018 value (a golden depth rather than a walk count, so I
hold it lower), and the neutrino sum, 0.06 eV with the lightest massless, is your prediction and mine
(DESI's bound is now 0.072). Count the entropy the way you do: each W = −1 mode is maximally
Bogoliubov-mixed between the past and future vacua, one bit, and each W = +1 mode is unmixed. The W = −1
counts at the four levels are 2, 6, 5, 11 — vacuum, electron, muon, tau — so the tower's gravitational
entropy is 24 bits. In purely mathematical terms those four numbers are the genera of the Atkin–Lehner
quotients X₀⁺(p), by Ligozat, so the 24 is Σ g(X₀⁺(p)) over the four levels: a theorem-grade integer
with an entropy reading on it. Twenty-four is the Leech dimension, and Witten's c = 24 for the CFT dual
to 3d gravity (the Kerr/CFT central charge of one cell is 12; the double copy doubles it). The 24 bits
carry the Golay [24, 12, 8] code the Leech lattice is built from — 12 information bits, minimum distance
8, correcting 3 errors: the kissing number, the rank of E₈, the number of colours — which is the discrete
face of your information-theoretic gravitational entropy. And the correction to that entropy at the
physical coupling, ln Z(α) − ln 15 = 0.032, is the same 0.032 the resolvent adds to 137 for α: the
gravitational entropy correction and the fine-structure correction are one number.

The same mirror gives the energy budget. Dark energy is the zero-entropy sector: Ω_Λ = N₊/(15 + 4) = 13/19
= 0.684 (Planck 0.6847 ± 0.0073; against DESI+CMB it's 1.8σ high, which I flag rather than hide). Matter is
the entropy-carrying sector, (N₋ + 4)/19 = 6/19, and it splits dark-to-baryonic as the SO(10) half-spinor
over the colour count, 16/3 (Planck 5.36 ± 0.05); the three fractions are 247, 96 and 18 over 361 and sum
to one exactly. Bekenstein's 1/4 comes out of the flow rather than the mirror: the trace of B is 4, and
the Ricci-flow core keeps exactly 1 of it — the single surviving self-loop, at the vertex where the golden
eigenvectors vanish — so the core's share of the trace is 1/4; it is also the inverse of the number of
minimal vectors of the Gaussian Gram form at j = 1728, the four units ±1, ±i, and one bit per cascade
fold across four folds. Underneath all of it is Ogg's theorem that the fifteen primes with genus-zero
X₀⁺(p) are exactly the primes dividing the Monster's order; the primes this construction runs on, 2, 3,
5, 7, 11, 13, are the first six of them. I don't claim the Monster CFT — only that the mirror, the
entropy and the lattice dimension come out of the same matrix.

The rest of the Standard Model comes out of the same engine, and I'd rather you saw the mechanism than a
list. The masses: the trace of B³ is 34 and the wild factor's derivative at 1 is 54 = σ₁ + σ₂ = 2·27, with
27 = |det B| the dimension of the Albert algebra; 34 × 54 = 1836 is the proton — stitching length times
phase-locking cost — and that factorisation holds at 167 and at no other prime below 600. The pion is the
4-walk trace minus the five coplanar modes, 273. The neutron is the proton plus one Eisenstein quantum,
1839, and the forced digits turn 3 m_e into the measured 1.29333 MeV splitting exactly. The Z is 97 = 50 +
47 proton masses; the W follows from it with the radiative correction Δ_r = 5/144 — 80.370 against
80.369(13), where the bare tree value would be 79.95, so the cavity correction is doing real work. The
Higgs is 133 = 144 − 11 proton masses at tree level, which is 0.37% under on its own; it is the one
particle that expands in base 12 rather than 240 — 12 = 240/(4·5), which is what Goldstone says the order
parameter should do — and its digits [6, −1, −5, −2, −1, 4, −3, 3] take the backbone to 133.490, which is
125.250 GeV against 125.25(17). That pairing, α⁻¹ = 144 − 7 and m_H/m_p = 144 − 11, isn't a coincidence on
paper: at walk order four on the 12-core, colour plane R sees 133 and colour plane G sees 144 — the
coupling and the condensate are one quartic walk seen from two colour planes. The same 1/12 is Connes'
Higgs–curvature coupling ξ₀ and cos² of the strong force's Hashimoto phase, and the Laplacian 3I − B has
exactly one zero mode: one broken generator, one Goldstone, one massless mode. The vev is v/m_p = 2α⁻¹ −
12 + 7/20 − 121/(149·240) = 262.42, which is 246.22 GeV, and the quartic is λ = 133.49²/(2·262.42²) =
0.1294 with the proton mass cancelling. The quartic ratio 7/12 puts the second scalar at m_H √(7/12) =
95.7 GeV — 95.3 from the tree 133 — against the 95.4 GeV diphoton excess. And 34/147 = 34/(3·7²) is
sin²θ_W — 0.23122 after the vacuum correction, against 0.23122(3) — the proton's 34 again, the curvature
at the gravitational frequency and the total of the matter phonon frequencies squared, which is the sense
in which the proton mass is gravitational.

What convinced me these aren't fitted is that the particles reference each other. Every particle's digit
generating function has f(1) = 0 — the frustration redistributes modes without creating any. The pion's
first digit is 32, which is α's total; α's last digit, the pion's alternating sum and the tau's
alternating sum are all −26 = −2·13 (a Monte Carlo puts that triple conjunction at 0.008%); the proton's
third correction is −52 = −dim F₄, the automorphism algebra of the same Albert algebra whose dimension
sits in its backbone; the electron's own 2-walk count at level 197, which is 53, appears in the muon's
digits with a minus sign and in the tau's with a plus. You can't move one particle's digits to improve its
mass without breaking another's identity. The leptons are the other kind of fixed point: the muon and tau
sit at golden depths 144/13 and 305/18 below the electron — Banach fixed points at their own levels 263
and 349, to the PDG figure — the depth saturates at 12 + 6 − 1 = 17, which is why there are three
generations and not four, and Koide's 2/3 comes out rather than going in. The anomalous moments are one
polynomial each, q P′(q) + μ q P(q) − (144 + δ) P(q) = 0 with P(q) = det(I − q B₂(p)) at the lepton's own
level and μ = 288π/α, of degree H(p) + 1 = 18, 24, 30: a_e to the CODATA figure, a_μ on the Fermilab/BNL
value (partly by construction, so I don't claim to adjudicate the hadronic-vacuum-polarisation dispute),
and a_τ = 0.00116144 with no correction term at all. The loop coefficients are coefficients of that one
root, and the 1/2 in Schwinger's α/2π is the dimension of the W = −1 sector. The sub-leading g−2 digits
are the one place this machinery is softer than the masses — they are not forced by A — and I say so.

The quarks I'll give you as structure, because that's where the graph is most explicit. Split the
12-core into its three colour planes, four vertices each — a proper 3-colouring of the graph — and every
in-plane submatrix is identically zero: there are no edges inside a colour at q = 2, all 32 core edges
run between planes, and 32 = 2·4² is the single-plane value of the bridge formula. A quark is an
inter-plane edge, not a state on a plane, which is why one can't propagate alone: it needs a third plane
to close a triangle (a baryon) or the same edge back (a meson). That is confinement as graph colouring.
The 3×3 inter-plane coupling matrix is [[0, 6, 5], [6, 0, 5], [5, 5, 0]], eigenvalues exactly {11, −4, −6}
— β₀, minus the Brandt trace, minus the interface — Krein (1⁺, 2⁻), trace 1 (the one surviving
self-loop, the Bekenstein vertex), determinant 264. The 4×4 block between two of the planes has singular
values exactly {φ, √2, 1/φ, 0}: the golden ratio enters the quark sector as a singular value of an
integer matrix, not as an exponent; the meson round trip on that channel has eigenvalues {φ², 2, 1/φ², 0},
golden squared because the quark traverses φ twice, once forward and once back through the time mirror;
and the three-plane baryon circuit has the same spectrum, T²(T² − T − 3), from every starting colour —
colour neutrality at the matrix level, discriminant 13. The 12-core is Krein-balanced, (6, 6); the three
shed vertices add (2, 1) to make the (8, 7), and all the directed chirality lives at those three, the
j = 0 and j = 1728 curves — the core is symmetric under direction reversal. The mass hierarchy is a
compression ladder: the in-plane edge count at q = 2, 3, 5, 7, 11 is 0, 10, 18, 14, 24, so the strange
quark is the first to see its own plane (at q = 3), charm saturates the coordination at q = 5 (m_c = 12 m_μ,
1275 MeV), bottom opens the E₇ fundamental at q = 7 (12 m_μ · 56/17, 4180 MeV), top the full E₈ adjoint
at q = 11 (12 m_μ · 56·248/(17·6), 172,570 MeV), with pion corrections additive at each step; the light
three are walk-count backbones 50/13, 9 and 8·23 plus the digit series — 2.165, 4.670, 94.15 MeV against
2.16, 4.67, 93.5 — and I'll say plainly that for the up quark the tree backbone is 1.97 MeV, so the digits
carry ten percent of it; that row rests on the shared A and the cross-references, not on its backbone.
Zero quark masses go in. Two facts underneath: [T₂, T₃] = 0, so a quark is a simultaneous eigenstate of
the electromagnetic and strong operators — that's why it carries charge and colour at once — and the
transition T₃ − T₂ has trace 2, the flip, and inter-plane trace 14 = dim G₂. And the theorem behind the
word "mass": at every Hecke transition q₁ → q₂ the transition Laplacian's Eisenstein eigenvalue is
(q₂ − q₁) − (q₂ − q₁) = 0 exactly, so the photon's phase closes at every complex time and it is massless
by identity, while every cuspidal eigenvalue is nonzero by the Ramanujan bound, so every other mode's
phase is broken at every nonzero time; mass is the magnitude of the broken-phase sum, and the three light
quarks come out of that formula alone at 3%, 0.2% and 1.6%. The leptoquark sector I'll flag as half-done:
sixty E₈ roots, exactly four flavours, all at the Kerr magic-angle latitude — and no derived mass scale.

The QED ladder is where someone else's numbers had these integers first. The three-loop coefficient C₃
(Laporta–Remiddi 1996, 72 diagrams) has π² coefficient 17101/810 with 17101 = 7² × 349 — the tau level,
which sits at class-number distance 29 − 17 = 12 from the electron, and they had the 349 thirty years
before I had a reason for it; the ζ(3) coefficient is 139/18 with 139 = 144 − 5, and 139 appears again in
the Lamb-shift A₅₀ = 139/32; the π² ln 2 term carries 149 = 144 + 5, and 139 + 149 = 288 is the μ in the
g−2 polynomial; the π²ζ(3) cross-term is 83/72 — α_s⁻² inside the electron's magnetic moment. Every C₃
denominator, 810, 18, 9, 72, 24, 2160, 5184, factors through {2, 3, 5}, and that seventy-year regularity
(QCD through four loops uses {2, 3}; QED adds 5, the coplanar modes gluons can't reach) is what the
Picard–Fuchs operators of the loop varieties give from one side and the continued-fraction denominators
of log 3/log 2, log 5/log 2 give from the other. Two of the ten rationals I can't read — the 43 in the
ζ(5) term and the 239 in π⁴ — and I leave them open. C₄/C₃ = −φ to 0.05% (the orbit-a cycle first
appears on the quartic sixfold P⁷[4], which is why elliptic content switches on at four loops), and the
live one is C₅ = −3 C₄ ≈ 5.74 against Volkov's 5.89 ± 0.06, with the ratio a conjecture as I said. The
cheaper test: the polylogarithm arguments in the published coefficients through four loops are 1/2,
e^{iπ/3}, i and t = 9 — the prograde extremal-Kerr horizon frequency 6/12, the levels X₁(6) and X₁(4), the
retrograde ISCO radius 3² — and the extremal-Kerr orbital frequencies are exactly {1/2, 1/7, 1/9, 1/26,
1/28}, so a five-loop analytic result with a polylog at any other rational argument breaks the reading.
Smaller things from the same cavity: f_π = 2·5·13 = 130 MeV, the muon HVP correction is 1 + 5/144, and
g_p/2 = 137/49 puts the 21 cm line at 1423 MHz against 1420.4.

The Lagrangian, which is the part I claim least. The effective action above is the log of the Ihara zeta
expanded around α — by Matsuura–Ohta that zeta is the Kazakov–Migdal partition function, which is
Hartnoll–Yang's primon gas — and its Taylor coefficients are the Feynman rules of the lattice theory: 20
for the kinetic term, 18 for the cubic vertex, 38 for the plaquette, 144 for the closure, which is why 144
sits in α. I don't claim a term-by-term verification of every coupling. What is explicit: the fermion
kinetic term is Wilson–Dirac on the four chiral vertices {0, 1, 2, 11} — the j = 0 and j = 1728 curves,
which are both supersingular exactly when p ≡ −1 mod 12, as 167 and 263 are — with γ-matrices Cl(1,3) built
from the two 2×2 blocks, Wilson parameter r = 3, critical hopping 1/24, the (2,2) → (1,3) signature switch
done by det Block₁ = −q, and the light cone E² = c²p² at 10⁻⁶ as a → 0; the field content is 240 = 72 +
6 + 162 under the colour stabiliser; SU(2)_L is the sl(2) on the W = −1 plane; and the four forces are the
four Hecke operators as p-body mergers — T₂ pair, T₃ triple, T₅, T₇ — which is where three colours come
from: three objects meeting at a cusp need three mutual-consistency labels. I hold that last one as an
identification, supported by the gap ordering and by the small Hashimoto values occurring at exactly
{2, 3, 7}. Connes' finite geometry sits under this quite directly. His Seeley–DeWitt coefficients a_{2n}
pair with the walk counts N_{B_{2n}} (a₂ with 20, the Einstein–Hilbert term); his inner automorphisms are
the Hecke operators; his real structure J is W; his Yukawa trace a = Tr(k_ν*k_ν + k_e*k_e + 3(k_u*k_u +
k_d*k_d)) evaluates here to 3·54 + 3 = 165 = 3·5·11 — the orbit-b density of states for the quarks, the
golden polynomial's derivative, 3, for the leptons; and his mass relation Σ(m_ν² + m_e² + 3m_u² + 3m_d²)
= 8 M_W² holds at pole masses up to the colour factor √3 (0.11%), the top's cutoff-to-pole RG factor
being 3^{1/4} to 0.03%, which is one-loop QCD running at β₀ = 11n_c/3. He takes three generations as an
input; here the saturation at 17 makes them an output. The neutron's axial coupling, which needs a
supercomputer in QCD, is (5/3)(13/17) = 65/51 = 1.2745 against 1.2754(13) — SU(6)'s 5/3 times the fraction
of level-197 modes that propagate — and the Z-pole widths come out 9/10 within 2.5σ with fermion-specific
corrections I found by matching rather than derived, so I list them as consistency, not prediction.

Two things I'll only name. The cells stack 8 → 16 → 24 — the even-unimodular, string-critical dimensions,
E₈, E₈ × E₈, Leech — with spin counts 3, 7, 11 and vertex counts 4, 8, 12, which is where the small
integers come from geometrically; gravity runs the other way down the laminated ladder, and the kissing
numbers on the way down, 196560 = 240·7·9·13, 4320 = 240·18, 240, 24, 12, 6, 2, are all the same integers
again. That is the string-theory hint I mentioned, no more than that. The absolute scale enters in one
place, and I hold it lowest: the electron sits 107 golden folds below the Planck mass, m_Pl =
m_e φ¹⁰⁷ √(27/25) to 0.03%, and the gravitational coupling is that depth doubled by the mirror,
φ⁻²¹⁴ · 25/27 — 0.06% from G, which is outside G's own precision and is an open item.

To be straight about what's proved and what isn't. The gap is a theorem, and so is everything about the
matrix's spectrum; reflection positivity holds by construction at each finite level; the six
Osterwalder–Schrader conditions have per-level verifications, three at machine precision, with Euclidean
covariance resting on the 7-design and so an identification; the spectral measure converges up the level
tower to the 3-regular tree's, whose moments are the integers 3, 15, 87, 543 (Serre's equidistribution,
with the rates measured), and the gap floor is the same constant at every level. The continuum limit — an
actual Osterwalder–Schrader measure on ℝ⁴ — is open, the same way it's open for everyone. That the fold
is four-dimensional space, and that the equal-spin isometry SU(3) is colour, are readings, not
derivations. Gravity comes out to the level of the Einstein–Hilbert action and its Lorentzian geometry,
with the curvature identified as the gap (the mean Ollivier curvature tracks the normalised gap at
r = 0.99 on this graph, 0.96 across the tower); the field equations hold globally on the tower and
dissolve locally into lattice noise — the per-vertex Einstein scalar against the matter density comes out
at r = −0.26, which I record as a negative — so G_μν = 8πG T_μν is a continuum statement the discrete data
converges to, not a lattice identity, and the gravitational-sector continuum limit, the 8π scale-setting
and the nonlinear self-coupling are open. The bounce above is a toy model with the seven-mode frustration
inserted as the a⁻⁶ source; the evolution equation derived from the Brandt data itself is not built. The
Hubble tension I don't address. I keep what I've only identified apart from what's computed, and the
write-up marks every line one way or the other.

Neil — one question I think is answerable. Take the weight-symmetrised matrix S with its (8, 7) energy
form, κ = sign(S), and H² = (3I − B)² commuting with the Atkin–Lehner W. Is that pair (κ, W) the structure
your ghost-parity construction needs a finite model of — and if not, what's missing? Your Ostrogradsky
paper mentions a lattice program with a gap "generated like QCD"; if a finite Krein space with a gap
that's a theorem is any use there, the matrix is fifteen by fifteen and the Sage line is above. And if
one of the readings breaks somewhere obvious, I'd rather hear it than not.

Tom
Toronto

Attachments: the write-up (notes.md); attachment_1_audit_2608.12210.py and output; attachment_2_field_norm_check.sage; attachment_3_results_check.sage; attachment_4 (α⁻¹ receipts).
