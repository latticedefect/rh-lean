# Deterministic shared paths, vertex selection, and the exact CHSH boundary

**Author of the framework:** Tom Blackburn  
**Exact audit:** `11_qm_brandt_arithmetic/sage/184_deterministic_shared_path_chsh.sage`  
**Machine output:** `11_qm_brandt_arithmetic/sage/_out/184_deterministic_shared_path_chsh.json`  
**Date:** 2026-09-08

## 1. The question actually tested

The proposal is:

1. quantum computation is weighted hopping on a finite lattice;
2. entanglement is a shared path rather than two independent local paths;
3. measurement is selection of a terminal vertex;
4. the microscopic history is deterministic;
5. the history is fixed globally, with both temporal boundaries participating.

Bell's theorem prevents these statements from all being implemented by a
setting-independent **local** hidden path. Therefore the useful question is not merely
whether a deterministic sampler can reproduce a quantum probability table. Any finite
probability table has such a sampler. The useful question is exactly which Bell
assumption the shared-path construction must relinquish while retaining the observed
no-signalling identities.

Receipt 184 answers that question on the smallest nontrivial example. It constructs the
standard two-qubit CHSH experiment exactly over the number field

$$K=\mathbb{Q}(\sqrt2),$$

derives all sixteen joint probabilities from projectors, verifies no-signalling and
repeatability, realizes those probabilities with a deterministic shared coordinate, and
exhaustively checks every local deterministic alternative.

The result is:

> A deterministic shared-path representation exists, and it produces
> $S_{\rm CHSH}=2\sqrt2$ with exact no-signalling marginals. Its terminal map must depend
> on the complete pair of measurement settings. It is therefore a global/contextual
> model, not a Bell-local hidden-variable model.

This is the precise finite mathematical slot for a two-boundary or retrocausal reading.
It is not yet a derivation of that reading from the Brandt lattice.

## 2. No variables are imported from the desired answer

The construction begins with only the following explicitly defined objects.

The one-qubit basis is $\{|0\rangle,|1\rangle\}$. The two-qubit basis, in fixed order, is

$$|00\rangle,\quad |01\rangle,\quad |10\rangle,\quad |11\rangle.$$

The single-qubit matrices are

$$
I=\begin{pmatrix}1&0\\0&1\end{pmatrix},\qquad
X=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
Z=\begin{pmatrix}1&0\\0&-1\end{pmatrix},
$$

and

$$
H=\frac1{\sqrt2}\begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$

The preparation operator is

$$U=CNOT\,(H\otimes I),$$

where, in the stated basis,

$$
CNOT=
\begin{pmatrix}
1&0&0&0\\
0&1&0&0\\
0&0&0&1\\
0&0&1&0
\end{pmatrix}.
$$

Both layers are verified exactly to be unitary. Acting on the single input vertex gives

$$
U|00\rangle
=\frac{|00\rangle+|11\rangle}{\sqrt2}
=|\Phi^+\rangle.
$$

No Bell state is inserted after the calculation: it is the output of the two specified
layers.

## 3. In what exact sense the circuit is a lattice path sum

Regard the four basis states as vertices in each time layer. A nonzero matrix entry is a
weighted edge between successive layers. For an initial vertex $i$, intermediate vertex
$m$, and final vertex $f$, the amplitude of the two-edge history is

$$CNOT_{fm}(H\otimes I)_{mi}.$$

The complete amplitude at the final vertex is the sum over intermediate vertices,

$$U_{fi}=\sum_m CNOT_{fm}(H\otimes I)_{mi}.$$

Receipt 184 checks this identity separately at all four terminal vertices for $i=00$.
There are two surviving histories:

$$
00\longrightarrow 00\longrightarrow 00,
\qquad
00\longrightarrow 10\longrightarrow 11,
$$

each with amplitude $1/\sqrt2$. Thus the entangled state is literally a coherent sum of
two histories with shared preparation. The reduced density matrix of either endpoint is

$$\rho_A=\rho_B=\frac12I,$$

and has determinant $1/4$, so the output is not a product state. This is an exact finite
realization of “entanglement is a shared path” at the circuit level.

What has **not** yet been shown is that these four basis vertices and these two layers are
a canonically selected tensor sector of the actual fifteen-state $B_2(167)$ module.

## 4. Measurement settings and exact correlations

Alice's two observables are defined to be

$$A_0=Z,\qquad A_1=X,$$

and Bob's are

$$B_0=\frac{Z+X}{\sqrt2},\qquad
B_1=\frac{Z-X}{\sqrt2}.$$

Every observable squares to the identity, so its only possible outcomes are
$a,b\in\{-1,+1\}$. The correlator is not assumed; it is evaluated from the prepared
state:

$$E_{xy}=\langle\Phi^+|A_x\otimes B_y|\Phi^+\rangle.$$

Exact matrix multiplication gives

$$
E_{00}=E_{01}=E_{10}=\frac1{\sqrt2},
\qquad
E_{11}=-\frac1{\sqrt2}.
$$

Therefore

$$
\begin{aligned}
S_{\rm CHSH}
&=E_{00}+E_{01}+E_{10}-E_{11}\\
&=\frac4{\sqrt2}\\
&=2\sqrt2.
\end{aligned}
$$

This constructs an actual bipartite CHSH experiment. It repairs the logical gap in the
earlier phrase “Bell is Deligne”: equality of the numerical upper bounds
$2\sqrt2$ does not itself construct the state, tensor factors, observables, or joint
probabilities. Receipt 184 constructs all four for the minimal two-qubit model. The
remaining Brandt-specific step is to derive them from $B_2(167)$ rather than place this
standard finite experiment beside it.

## 5. Born weights are derived from the stated projectors

For each local outcome define

$$
P^A_{a|x}=\frac{I+aA_x}{2},
\qquad
P^B_{b|y}=\frac{I+bB_y}{2}.
$$

The joint terminal projector is

$$M_{ab|xy}=P^A_{a|x}\otimes P^B_{b|y}.$$

The receipt verifies, for every setting and outcome,

$$
(P^A_{a|x})^2=P^A_{a|x},\qquad
(P^B_{b|y})^2=P^B_{b|y},\qquad
M_{ab|xy}^2=M_{ab|xy}.
$$

For each fixed $(x,y)$, the four joint projectors are mutually orthogonal and complete:

$$
M_{ab|xy}M_{a'b'|xy}=0
\quad\text{when }(a,b)\ne(a',b'),
$$

$$
\sum_{a,b}M_{ab|xy}=I_4.
$$

The joint probability is then calculated as

$$
p(a,b|x,y)
=\langle\Phi^+|M_{ab|xy}|\Phi^+\rangle
=\frac{1+abE_{xy}}4.
$$

Thus each of the sixteen probabilities is one of

$$
p_+=\frac{1+1/\sqrt2}{4}
=\frac{2+\sqrt2}{8},
\qquad
p_-=\frac{1-1/\sqrt2}{4}
=\frac{2-\sqrt2}{8}.
$$

Both are positive. For a positive correlator, equal outcomes have weight $p_+$ and
unequal outcomes have weight $p_-$. For $E_{11}<0$, those assignments reverse. The
receipt verifies all sixteen projector evaluations independently, then verifies that the
probabilities reconstruct each of the four correlators.

## 6. Vertex selection is a repeatable projection

Before normalization, the state selected at terminal vertex $(a,b)$ is

$$|\widetilde\psi_{ab|xy}\rangle=M_{ab|xy}|\Phi^+\rangle.$$

Idempotence gives

$$
M_{ab|xy}|\widetilde\psi_{ab|xy}\rangle
=|\widetilde\psi_{ab|xy}\rangle.
$$

So repeating the same measurement returns the same selected vertex with certainty after
normalization. Its squared norm is exactly

$$
\langle\widetilde\psi_{ab|xy}|\widetilde\psi_{ab|xy}\rangle
=p(a,b|x,y).
$$

This gives “measurement is vertex selection” a precise finite meaning. Projection is a
consistent conditional state update. This calculation does not yet provide a microscopic
dynamical cause of projection, nor does it identify the terminal projector with the
Atkin--Lehner involution $W$ on the fifteen-state module. That identification remains a
separate bridge.

## 7. Exact no-signalling

Summing over Bob's result gives

$$
\sum_b p(a,b|x,y)=\frac12
$$

for both values of $y$, every $x$, and both outcomes $a$. Likewise,

$$
\sum_a p(a,b|x,y)=\frac12
$$

for both values of $x$, every $y$, and both outcomes $b$.

These are exact identities in $\mathbb Q(\sqrt2)$, not numerical approximations. The
global correlations therefore cannot be used by either observer to transmit a controllable
signal.

## 8. The deterministic shared-path representation

Let the shared microscopic path coordinate be

$$\xi\in[0,1),$$

distributed uniformly and independently of the later choice of settings. For each complete
boundary choice $(x,y)$, order the four terminal vertices as

$$(-1,-1),\quad(-1,+1),\quad(+1,-1),\quad(+1,+1).$$

Partition $[0,1)$ into four consecutive half-open intervals whose lengths are

$$p(a,b|x,y).$$

Define $F(\xi,x,y)$ to be the unique terminal vertex whose interval contains $\xi$.
Once $(\xi,x,y)$ are specified, the outcome pair is fixed. There is no further random
event. The uniform measure of each inverse image is exactly

$$
\mu\{\xi:F(\xi,x,y)=(a,b)\}=p(a,b|x,y).
$$

Receipt 184 constructs every interval endpoint in $\mathbb Q(\sqrt2)$, proves that each
partition begins at zero, is contiguous, and ends at one, and checks that an interior point
of every interval selects exactly its stated terminal vertex.

This is a deterministic completion of the finite probability table. Its essential feature
is not the auxiliary coordinate $\xi$; inverse-transform sampling is elementary. Its
essential feature is the dependence

$$F=F(\xi,x,y),$$

not a Bell-local factorization

$$a=A(\xi,x),\qquad b=B(\xi,y).$$

The complete measurement boundary participates in selecting which terminal path the shared
coordinate reaches. In spacetime language, this can be read as one global history constrained
by preparation and measurement boundaries rather than as two independent signals sent at the
measurement event. Operational no-signalling survives because all local marginals remain
$1/2$.

## 9. Why a local deterministic version is impossible

A local deterministic hidden path would assign four pre-existing signs

$$a_0,a_1,b_0,b_1\in\{-1,+1\}.$$

For one such assignment its CHSH value is

$$
S_\lambda
=a_0b_0+a_0b_1+a_1b_0-a_1b_1
=a_0(b_0+b_1)+a_1(b_0-b_1).
$$

Since $b_0,b_1$ are signs, precisely one of $b_0+b_1$ and $b_0-b_1$ vanishes, while the
other is $+2$ or $-2$. Hence

$$|S_\lambda|=2$$

for every deterministic local table. Receipt 184 also enumerates all
$2^4=16$ tables and verifies this exhaustively.

Any stochastic local hidden-variable model is a convex combination of these sixteen
vertices. Therefore

$$|S_{\rm local}|\le2.$$

But the constructed table has

$$|S_{\rm quantum}|=2\sqrt2>2.$$

Consequently, the successful deterministic shared-path rule cannot be local in Bell's
sense. This is not an optional interpretation; it is a theorem forced by the exact table.

## 10. What the calculation establishes

### Exact theorem/computation level

- A two-layer weighted finite path sum prepares $|\Phi^+\rangle$ from one input vertex.
- The output is entangled: both reduced states are $I/2$.
- The four explicitly defined observables yield
  $E_{00}=E_{01}=E_{10}=1/\sqrt2$ and $E_{11}=-1/\sqrt2$.
- The CHSH value is exactly $2\sqrt2$.
- All sixteen Born weights follow from the joint projectors.
- The joint projectors are idempotent, mutually orthogonal, and complete.
- Projected terminal states are repeatable.
- Both local marginals are exactly $1/2$, so operational no-signalling holds.
- A uniform shared coordinate with a boundary-conditioned terminal partition gives a
  deterministic global representation.
- All sixteen local deterministic strategies have $|S|=2$; convex local mixtures cannot
  reproduce the table.
- The Sage receipt ends with **198/198 assertions passed**.

### Identification level

- “Quantum computation is lattice hopping” is represented by sparse weighted propagation
  between finite basis layers.
- “Entanglement is a shared path” is represented by the two coherent histories terminating
  at $00$ and $11$ and by the nonfactorizable joint state.
- “Measurement is vertex collapse” is represented by an orthogonal terminal projector and
  its repeatability.
- “Time runs both ways while the bulk fixes the forward history” has a precise candidate
  form: a single global terminal map conditioned on both preparation and measurement
  boundaries.

### Still open

- Companion receipts 186--188 now extract the two-state golden sector from the actual
  $B_2(167)$ matrix, embeds its tensor square in the 225-state product module, derives
  the anticommuting measurement axes, and identifies the Bell-state projector as the
  unique kernel of a positive two-channel Ward-square Hamiltonian, equivalently the
  arithmetic pair-Casimir projector; the magic-angle $S_3$ frame generates both mismatch
  channels exactly. What remains is to derive that tensor composition, equal microscopic
  color/spin coupling and normalized operator map as the physical two-cell law.
- Companion receipt 185 now derives the Born square conditionally in two ways: from the
  weight-one/weight-two half-density--Jacobian mechanism, and from Gleason uniqueness on
  the complex four-dimensional projector lattice. Receipt 184 itself uses the projector
  rule. What remains is to derive receipt 185's projector-measure and half-density
  hypotheses from the Brandt substrate.
- Derive the global contextual map $F(\xi,x,y)$ from a local action with explicit
  two-time boundary conditions. Merely writing the inverse-transform partition does not
  supply a physical law.
- Show how the Atkin--Lehner involution implements the particular terminal projectors used
  here.
- Recover Lorentz-covariant spacetime separation and demonstrate that the global rule does
  not permit controllable causal loops beyond the verified operational no-signalling.

## 11. The scientific conclusion

The strong statement “the universe is deterministic because quantum outcomes are lattice
hops” is not proved by this receipt. Bell's theorem forbids its local version, and the
receipt demonstrates that obstruction rather than hiding it.

The statement that survives is both narrower and more interesting:

$$
\boxed{
\begin{gathered}
\text{a finite deterministic global history can reproduce}\
\text{the exact Bell table while all observed marginals remain no-signalling,}\
\text{but the history-to-outcome map must be contextual in the full boundary.}
\end{gathered}}
$$

That is logically compatible with Tom Blackburn's complex-time/bulk-boundary proposal.
Receipts 186--188 subsequently supply the actual Brandt/FCC golden-sector operator algebra,
state projector, CHSH axes, positive square and its magic-angle tight-frame source. The next genuinely
discriminating calculation is therefore
the derivation of the physical tensor interaction and global terminal map from the proposed
two-time action, rather than another sampler. Until that dynamical bridge is built, the
combined result is an exact finite construction and a precise target, not a completed
deterministic theory of nature.
