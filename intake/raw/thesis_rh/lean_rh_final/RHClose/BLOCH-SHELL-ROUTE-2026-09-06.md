# Two shell states, the [111] direction, and entropy

The user proposed the qubit parametrization
`psi = cos(theta/2)|0> + exp(i phi) sin(theta/2)|1>` in connection with two
shells and the sphere-packing magic angle. This note records exact elementary
consequences and the operator tests needed for a physical identification.
The new consequences here are paper calculations, with a floating-point check
in `verification/September06Bloch111Check.json`; they are not new Lean theorems.

## Reusable sources

- `thesis_final/lean/Framework/Substrate/SpinAxisTimeGeometry.lean:117` proves
  the exact dot-product identity for `cos^2([001],[111])=1/3`. At line 132,
  the face-diagonal identity is instead `cos^2([110],[111])=2/3`.
- `RHClose/AngleFamilies.lean` has algebraic geometric/Satake parameter
  comparisons. Its trace-slot interpretations need separate validation:
  the trace of a coefficient-field orbit is not automatically an individual
  Hecke eigenvalue or a rank-two Frobenius trace.
- `ClassicalRH/WickMagicGap.lean` distinguishes the geometric magic angle
  (`tan^2=2`) from the inter-shell Wick parameter (`tan=goldenRatio`).
- `SpherePacking/Dim8/MagicFunction/g/CohnElkies/Defs.lean:39` proves
  `g x = gRadial (norm(x)^2)`. The magic function itself is radial; a
  distinguished [111] direction must come from a projection or an operator
  with additional geometry. The radial-function construction is also in
  [Viazovska's original paper](https://annals.math.princeton.edu/2017/185-3/p07).
- The standard qubit-to-Bloch convention is documented by
  [IBM Quantum](https://quantum.cloud.ibm.com/learning/en/courses/general-formulation-of-quantum-information/density-matrices/bloch-sphere).

The degree-two Hom shells being verified in `HomShellFinite167` are 225
different lattice solution sets, indexed by ideal pairs. Their norm being two
does not itself make a two-state quantum system. A two-shell decomposition
of projected E8 is a separate candidate that requires its own map.

## Recovered shell operator and exact computation

`thesis_final/04_substrate/sage/42_e8_even_norms_sign_change.sage:200` provides
an explicit matrix `R` over `Q(sqrt(5))`. A new independent serial audit in
`verification/September06E8TwoShellAudit.py/.json` regenerates all 240 E8
roots, classifies every projected norm exactly (without float bins), and
checks the adjacency with original-root inner product `+1`:

```
raw projected norms: 4 and 4*goldenRatio^2; 120 roots in each class;
R R^T = (5+sqrt(5))*I4;
every root: 32 neighbours in its own shell, 24 in the other;
intra-shell edges: 1920 in each; cross-shell edges: 2880;
effective adjacency: [[32,24],[24,32]].
```

Root independently checked the JSON using doubled integer coordinates and
the adjacency criterion `dot=4`, confirming the 240 unique valid roots and
all block counts. Receipt: `September06E8TwoShellRootCheck.json`.
These are exact external arithmetic checks; the shell partition and quotient
still require a Lean proof. The original script and receipts were preserved.
An older `33_shell_structure_per_node.sage` divides a cross-shell edge count
by two after counting from only one shell; its 1440 figure must not replace
the corrected 2880 count.

The two-state restriction has eigenpairs `(56,(1,1))` and `(8,(1,-1))`.
Thus the adjacency already supplies inter-shell coupling, and its
nondegenerate eigenstates have equal populations. It supplies no diagonal
shell bias selecting the magic polar angle.

There is a separate construction from splitting one norm-two 8D vector into
parallel/perpendicular 4D blocks. Orthogonally normalizing `R` gives squared
block norms `1 +/- 1/sqrt(5)` and block probabilities
`(1 +/- 1/sqrt(5))/2`. These are not the [111] probabilities below. The label
state after tracing out the internal four-dimensional coordinate can also be
mixed; its off-diagonal coherence depends on the internal overlap. Neither
this block split nor the 120/120 shell-indicator basis should silently replace
the other.

The older `Framework/Cascade/ElserSloaneShells.lean` instead defines the five
counts `[24,24,144,24,24]` and proves arithmetic about that list. It does not
formalize the geometric projection claimed in its header. The two-shell
construction here uses script 42's explicit matrix and actual root data.

## Exact [111] spinor and its populations

Choose the computational quantization axis to be z and the x/y phase reference
as usual. A Bloch vector along `(1,1,1)/sqrt(3)` has

```
theta = arccos(1/sqrt(3)),    phi = pi/4,
psi111 = sqrt((1+1/sqrt(3))/2)|0>
       + exp(i*pi/4)*sqrt((1-1/sqrt(3))/2)|1>.
```

The Bloch polar angle is approximately 54.7356 degrees; the spinor half-angle
is approximately 27.3678 degrees. The shell-basis measurement probabilities,
if these are the chosen orthonormal shell states, are

```
p0 = (1+1/sqrt(3))/2,    p1 = (1-1/sqrt(3))/2,
p0/p1 = 2+sqrt(3).
```

These follow from the half-angle identities; in particular the probabilities
are not `1/3` and `2/3`. The angle between [111] and [110] is approximately
35.2644 degrees, complementary to the magic angle. The tetrahedral angle is
twice the magic angle and has cosine `-1/3`.

The state `|psi><psi|` is pure and has zero von Neumann entropy. Dephasing in
the fixed shell basis produces diagonal probabilities `(p0,p1)` and entropy
`-p0 log p0-p1 log p1`, approximately 0.5157067365 nats. Thus entropy dynamics
requires a specified mixed-state, measurement, coarse-graining or environment
operation; rotating a pure state alone does not produce that entropy.

## Chemical-potential comparison

For two nondegenerate Gibbs levels with energies `E0,E1` and charges `N0,N1`,

```
p0/p1 = exp(beta*((E1-E0)-mu*(N1-N0))).
```

Matching the displayed populations would require
`beta*((E1-E0)-mu*(N1-N0)) = log(2+sqrt(3))`.
For coarse shell populations with degeneracies `g0,g1`, the left ratio gains
the factor `g0/g1`, so the bias equation also contains `-log(g0/g1)` on its
right-hand side. This is a conditional comparison, not a derivation that the
actual shell state is thermal. The arithmetic imaginary potentials in
`CHEMICAL-POTENTIAL-ROUTE-2026-09-06.md` are another distinct object.

## The actual operator test

Given disjoint finite shells `S0,S1`, their normalized indicator vectors in
`C^(S0 union S1)` are orthogonal. Their span is a candidate qubit space.
For a Hermitian matrix `H`, this span is invariant precisely when `H` sends
each indicator into their span. Constant block row sums (an equitable
partition) are a concrete way to certify that condition. Merely having two
radii does not supply it.

In this fixed orthonormal basis, write the restricted Hamiltonian as

```
H_eff = [[a, c], [conj(c), d]],
b_z = (a-d)/2,    b_x = Re(c),    b_y = -Im(c).
```

Its nondegenerate eigenstates have Bloch axis parallel or antiparallel to
`b`. The magic polar angle requires

```
b_z^2 / (b_z^2+abs(c)^2) = 1/3,
equivalently    2*abs(c)^2 = (a-d)^2,
```

with `b` nonzero. The sign selects the hemisphere. To obtain the particular
[111] azimuth also requires a fixed phase reference. Rephasing a single shell
state changes the phase of `c`, so an isolated off-diagonal phase alone is
not a basis-independent observable.

A useful baseline test: equal-size shells and a symmetric regular adjacency,
if their partition is equitable, give `H_eff=[[a,c],[c,a]]`. Its nondegenerate
eigenvectors have equal shell populations, on the Bloch equator. A radial
shell energy, unequal diagonal term, or a different specified operator would
therefore have to supply the detuning for the magic angle. Test what the
existing construction actually supplies before adding such a term.

## A direct angular-packing/measurement connection

The four Bloch directions `(1,1,1)`, `(1,-1,-1)`, `(-1,1,-1)`, `(-1,-1,1)`,
each divided by `sqrt(3)`, form a tetrahedron. Distinct dot products are
`-1/3`. With qubit projectors `P_i=(I+n_i dot sigma)/2`, elementary Pauli
algebra gives `Tr(P_i P_j)=1/3` for distinct indices and `sum_i P_i=2I`.
Consequently `P_i/2` are a four-outcome symmetric informationally complete
measurement, satisfying the definition in
[Renes et al.](https://arxiv.org/abs/quant-ph/0310075). This is a concrete
connection between the [111] geometry, angular packing and quantum
measurement probabilities. It does not require claiming that the radial
Viazovska function selects a direction. Its relationship to the actual shell
observables and their entropy evolution would still need construction.

None of these finite-dimensional identities supplies the uniform all-window
Weil energy inequality or the finite-to-xi transfer required for RH.
