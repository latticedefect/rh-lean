# From binary incidence to E8, prime arithmetic, and the separate Kerr metric problem

2026-09-12. Derivations supporting and testing Tom Blackburn's proposed construction.

**Answer to the metric question:** the ordinary Elser–Sloane lattice projection has not here been shown to send an eight-dimensional Myers–Perry metric to the four-dimensional Kerr metric studied in the Queen's papers. The exact lattice, code, arithmetic and projection results below establish substantial connections, but they do not silently supply that metric map.

## 1. What “from first principles” means here

We construct the finite and lattice objects from binary arithmetic, real/quaternion arithmetic, and integer counting. We use explicitly identified classical theorems for theta-series modularity, supersingular curves and Brandt modules. In the gravitational branch, Einstein dynamics and a rotating metric ansatz are stated hypotheses. This is not a claim to derive gravity from binary incidence.

The relevant canonical sources are Chapter 4 §§4.1.3, 4.1.5, 4.1.8–4.1.9, 4.5.2b and 4.5.4; Chapter 5 §§5.1 and 5.4; and the existing projection/tensor receipts. The main chapters are unchanged.

The corpus search covered SpherePacking, Mathlib, ClassicalRH, RiemannHypothesis and PrimeNumberTheoremAnd under the mathematical names Hamming, ConstructionA, LinearMap, theta, Eisenstein and rank. The lattice frame is SpherePacking/Dim8/E8/Basic.lean; binary-code language is in SpherePacking/Dim24/Uniqueness/BS81/CodingTheory/Defs.lean; ClassicalRH/Confluence/CrystalFanoFlow.lean supplies an existing finite Fano-labelled flow. None of these is cited as a Lean certification of this new note.

## 2. The Fano plane comes from three binary coordinates

Let $V=\mathbb F_2^3$. There are eight vectors, seven nonzero. Define a point to be a nonzero vector and a line to be

$$
\{a,b,a+b\},\qquad a,b\ne0,\quad a\ne b.
$$

Each pair determines one line. There are $\binom72=21$ pairs and three pairs per line, giving seven lines.

Fix a point $p$. The operation $x\mapsto x+p$ pairs the other six points, because it is fixed-point-free there and its square is the identity. Thus

$$
7=1+2+2+2.
$$

This is finite incidence. It is not yet a spatial horizon or a motion.

## 3. Octonions put multiplication on eight real components

Starting from the quaternions $\mathbb H$, define $\mathbb O=\mathbb H\oplus\mathbb H$ with

$$
(a,b)(c,d)=(ac-\bar d\,b,\;da+b\bar c),
\qquad
\overline{(a,b)}=(\bar a,-b).
$$

Its norm is $N(a,b)=|a|^2+|b|^2$. Expanding the displayed quaternion products proves

$$
N(xy)=N(x)N(y).
$$

The receipt verifies this as a polynomial identity in all sixteen real input coordinates. It also constructs the multiplication table: the seven imaginary basis elements square to $-1$, and the product of two distinct ones has the binary index $i\mathbin{\mathrm{xor}}j$, with a sign. Consequently the triples of indices are exactly the Fano lines. A compatible arrow/sign convention supplies the multiplication information that bare incidence omits.

For example, in the receipt's basis,

$$
(e_1e_2)e_4=e_7,\qquad e_1(e_2e_4)=-e_7.
$$

This is genuine nonassociativity. It is not a failure of associativity of rotation matrices. Each Fano line together with the real unit gives a quaternion subalgebra.

Fixing a unit imaginary octonion leaves an $\mathrm{SU}(3)$ stabilizer and a complex three-dimensional complement. This is the established algebraic source of three complex channels. Identifying them with QCD colour is a physical matching statement. [Baez's construction](https://math.ucr.edu/home/baez/octonions/node4.html), [stabilizer discussion](https://math.ucr.edu/home/baez/week195.html).

## 4. The Fano data construct the E8 lattice

### The binary code

Index eight coordinates by all $x\in V$. Take the evaluation vectors of affine functions

$$
C=\{(a+b\cdot x)_{x\in V}:a\in\mathbb F_2,\ b\in\mathbb F_2^3\}.
$$

There are sixteen codewords. The zero and constant-one functions have weights zero and eight. Every nonconstant affine function takes the value one exactly four times. Therefore

$$
\boxed{W_C(t)=1+14t^4+t^8.}
$$

The seven linear hyperplanes through zero are Fano lines with zero adjoined. Their complements give the other seven weight-four supports. Thus the fourteen tetrads are constructed directly from Fano incidence.

The generator rows $1,x_1,x_2,x_3$ have even pairwise intersections and are independent, so the code is self-dual. Puncturing at zero gives the Hamming $[7,4,3]$ code: its $3\times7$ parity-check matrix has the seven nonzero binary vectors as columns. This specifies the parity-check matrix precisely; it is not the full $7\times7$ point-line incidence matrix.

### Construction A and its metric

Define

$$
L_C=\frac1{\sqrt2}\{z\in\mathbb Z^8:z\bmod2\in C\}.
$$

Since $C$ is a linear code, this is an additive lattice. For any allowed $z$,

$$
\sum z_i^2\equiv\operatorname{wt}(z\bmod2)\equiv0\pmod4.
$$

Hence $|z/\sqrt2|^2$ is an even integer. Polarization then shows all inner products are integers. The integer preimage has index $2^8/16=16$ in $\mathbb Z^8$, and scaling eight coordinates by $1/\sqrt2$ divides covolume by $16$. Thus $L_C$ is even, integral and unimodular.

Its shortest vectors have squared norm two, so $\sum z_i^2=4$. There are only two possibilities:

1. One coordinate equals $\pm2$: $2\cdot8=16$ vectors.
2. Four coordinates equal $\pm1$, on one of fourteen tetrads: $14\cdot2^4=224$ vectors.

Therefore

$$
\boxed{|\Phi(E_8)|=16+224=240.}
$$

### Explicit identification with the standard E8 coordinates

Let

$$
L_0=\{x\in\mathbb Z^8:\sum x_i\in2\mathbb Z\}
\ \cup\
\{x\in(\mathbb Z+\tfrac12)^8:\sum x_i\in2\mathbb Z\}.
$$

Arrange the code's coordinates in pairs differing in their last binary bit. Let $H$ be block-diagonal with four blocks $\begin{pmatrix}1&1\\1&-1\end{pmatrix}$, and put $O=H/\sqrt2$. Then $OO^{\mathsf T}=I_8$.

For integer $x\in L_0$, the entries of each pair in $z=Hx$ have the same parity. For half-integral $x$, they have opposite parity. In both cases the parities of the first entries in the four pairs have even sum, exactly the affine-function condition on $\mathbb F_2^2$. Thus $z\bmod2\in C$.

Conversely, an affine codeword has either equal parities in every pair or opposite parities in every pair. For $x=Hz/2$, this gives all integer or all half-integer coordinates. The sum of the first entries of $z$ in the four pairs is even, so $\sum x_i$ is even. Therefore

$$
\boxed{O(L_0)=L_C.}
$$

This proves an isometry of the full lattices, not only equality of root counts. In the standard coordinates the roots are $112$ vectors of type $(\pm1,\pm1,0,\ldots,0)$ and $128$ half-integral sign vectors. The receipt checks that the explicit isometry matches all 240 vectors.

Here $E_8$ means the lattice/root system in eight-dimensional Euclidean space. The associated Lie algebra has dimension $8+240=248$. Neither dimension is, by itself, a spacetime identification. [Standard lattice description](https://math.ucr.edu/home/baez/octonions/integers/integers_3.html).

**A multiplicative qualification.** The norm-one rescaling of the direct Fano-tetrad construction gives the Kirmse integers in the corresponding octonion frame; these are not automatically closed under octonion multiplication. A suitable reflection swapping the real coefficient with a chosen imaginary coefficient gives a Cayley integral order. Thus the lattice, its scale, and its multiplicative frame must be specified separately. The present receipt proves the lattice isometry and octonion norm identity, not multiplication closure of an integral order. [Baez's explicit distinction](https://math.ucr.edu/home/baez/octonions/integers/integers_6.html).

## 5. Ordinary primes enter E8 through shell counting

With $q=e^{2\pi i\tau}$, define

$$
\Theta_{E_8}(\tau)=\sum_{v\in E_8}q^{|v|^2/2}.
$$

Poisson summation and even unimodularity make this a weight-four modular form for $\mathrm{SL}_2(\mathbb Z)$. That space is one-dimensional; the constant term is one. Therefore

$$
\boxed{\Theta_{E_8}=E_4
=1+240\sum_{n\ge1}\sigma_3(n)q^n,\qquad
\sigma_3(n)=\sum_{d\mid n}d^3.}
$$

This uses classical modular-form theorems, not a deduction from finite sampling. [Elkies, theta functions of self-dual lattices](https://abel.math.harvard.edu/~elkies/M272.19/sep23.pdf).

For an ordinary prime $\ell$, only $1$ and $\ell$ divide it, so

$$
\boxed{\#\{v\in E_8:|v|^2=2\ell\}=240(1+\ell^3).}
$$

For example the counts at $\ell=2,3,5$ are $2160,6720,30240$. Independently, the receipt computes the coefficients through $n=12$ from the code's parity-generating functions; all match.

The shell-count Dirichlet series has the exact Euler product

$$
\sum_{n\ge1}\frac{\sigma_3(n)}{n^s}
=\zeta(s)\zeta(s-3)
=\prod_{\ell\ {\rm prime}}
\frac1{(1-\ell^{-s})(1-\ell^{3-s})},
\qquad \Re s>4.
$$

Proof: expand $\sigma_3$ and write $n=dk$; absolute convergence permits separating the two sums. This is a genuine E8-to-primes connection. It counts lattice vectors and does not identify primes with black-hole orbital radii.

## 6. Kerr begins with a different first principle: Einstein dynamics

For the vacuum Einstein–Hilbert action, variation with respect to the metric gives $R_{\mu\nu}=0$ when the cosmological term vanishes. That dynamical law is not implied by the Fano incidence axioms.

The earlier [tensor proof](QUEENS_KERR_CELL_DERIVATION_2026-09-12.md) considers a four-dimensional stationary rotating ansatz with $\Sigma=r^2+a^2\cos^2\theta$ and one undetermined radial profile $h(r)$. Its exact Ricci component is

$$
R_{cc}=\frac{rh'-h}{\Sigma(1-c^2)},\qquad c=\cos\theta.
$$

Thus vacuum requires $(h/r)'=0$, so $h=2mr$. Conversely all Ricci components vanish for that profile. This derives Kerr within the specified angular ansatz. Extremality adds the double-root condition on $\Delta=r^2-2mr+a^2$, giving $a=m$.

For the even-dimensional, equal-spin Myers–Perry family, $d=2n+2$ and

$$
\Delta_d=(r^2+a^2)^n-\mu r.
$$

Eliminating $\mu$ between $\Delta_d(r_0)=0$ and $\Delta'_d(r_0)=0$ gives $(d-3)r_0^2=a^2$. In eight spacetime dimensions there are three rotation planes and $r_0=a/\sqrt5$. The six-dimensional horizon has topology $S^6$. [Myers–Perry metric](https://arxiv.org/html/1111.1903v1).

### Orbits are derived from the metric's geodesic equations

For equatorial null geodesics in 4D Kerr, with energy normalized to one and impact parameter $b=L/E$, the separated radial potential is

$$
\mathcal R(r)=[r^2+a^2-ab]^2-\Delta(b-a)^2.
$$

A circular null orbit requires $\mathcal R=\partial_r\mathcal R=0$. At extremality and units $m=a=1$, the retrograde solution is $r=4,b=-7$, checked by exact substitution in both equations.

For the retrograde timelike marginally stable orbit, eliminating the circular-orbit energy and angular momentum gives $x^2-6x-8\sqrt{x}-3=0$, where $x=r/m$. Writing $y=\sqrt x>0$ factors this as $(y-3)(y+1)^3=0$, so $r=9m$. The derivation and domains are recorded in the existing Kerr proof note and its BPT references.

These are physical geodesic orbits. They are not the same objects as a root-system symmetry orbit, a Galois orbit of eigenvalues, or a primitive graph cycle.

## 7. The prime level and the Brandt operator

Let $p$ be a prime, and consider supersingular elliptic curves over $\overline{\mathbb F_p}$. For a different prime $\ell$, the torsion group $E[\ell]$ is a two-dimensional vector space over $\mathbb F_\ell$. Its cyclic subgroups of order $\ell$ are the one-dimensional subspaces, of which there are

$$
\frac{\ell^2-1}{\ell-1}=\ell+1.
$$

Quotienting by each subgroup gives an $\ell$-isogeny. Counting targets with kernel multiplicity defines the Brandt adjacency $B_\ell(p)$, up to indexing conventions. Hence

$$
B_\ell(p)\mathbf1=(\ell+1)\mathbf1.
$$

The Deuring correspondence relates this to ideal-class arithmetic in the rational quaternion algebra ramified at $p$ and infinity. It is a theorem of arithmetic geometry, not an identification with a Kerr horizon. [Sage's Brandt construction](https://doc.sagemath.org/html/en/reference/modfrm/sage/modular/quatalg/brandt.html).

For $p=167$ and $\ell=2$, the supersingular count is $\lfloor167/12\rfloor+2=15$. Rebuilding BrandtModule(167).hecke_matrix(2) gives a nonnegative $15\times15$ matrix with row sums three and

$$
\boxed{\det(TI-B_2(167))=(T-3)(T^2+T-1)Q_{12}(T),}
$$

where $Q_{12}$ is irreducible over $\mathbb Q$. The two golden eigenvalues are $\varphi^{-1}$ and $-\varphi$. This is an exact appearance of the same quadratic field used in the golden projection; it does not alone prove an intertwiner between the operators.

The imaginary-quadratic class number is a different count: $h(-167)=11$. The receipt enumerates all reduced positive binary quadratic forms of discriminant $-167$, using $1\le a\le\sqrt{167/3}$, $|b|\le a\le c$ and $b^2-4ac=-167$. There are eleven. This does not confuse that count with the fifteen supersingular classes.

### A precise conditional derivation of 167

For prime $p>3$,

$$
g(X_0(p))=\frac{p+1}{12}-\frac{e_2}4-\frac{e_3}3.
$$

If both special curves are supersingular, $p\equiv11\pmod{12}$, so $e_2=e_3=0$. If the framework also requires genus $14$, then

$$
\boxed{14=\frac{p+1}{12}\quad\Longrightarrow\quad p=167.}
$$

This is global conditional uniqueness, not merely a finite census. The other checks at 167 are additional compatibility checks. The physical question is why these genus and residue requirements must hold; equating genus with $\dim G_2$ is an imposed structural matching condition here. Neither Fano incidence nor the vacuum Kerr equation alone selects 167.

## 8. Primitive graph cycles explain another prime-like product

For the directed multigraph with adjacency $B$, count distinct edges with their multiplicities and let $N_n$ be the number of primitive directed cycles of length $n$, modulo cyclic starting point. A repeated traversal is not primitive.

The trace counts rooted closed walks:

$$
\operatorname{tr}(B^m)=\sum_{n\mid m}nN_n.
$$

Möbius inversion gives

$$
\boxed{N_n=\frac1n\sum_{d\mid n}\mu(d)\operatorname{tr}(B^{n/d}).}
$$

For the actual $B_2(167)$, the first traces are $4,50,34,278$. Thus the first primitive-cycle counts are $4,23,10,57$.

Using the formal identity $-\log\det(I-uB)=\sum_{m\ge1}\operatorname{tr}(B^m)u^m/m$ and substituting the divisor formula proves

$$
\boxed{\det(I-uB)^{-1}=\prod_{\gamma\ {\rm primitive}}
(1-u^{\operatorname{length}\gamma})^{-1}.}
$$

This holds as a formal power-series identity, and analytically near zero; for this nonnegative three-regular matrix, $|u|<1/3$ suffices. It is the directed-cycle product. An undirected no-backtracking Ihara product uses a different transition operator.

Ordinary primes factor integers; primitive cycles factor closed periodic words under repetition. The product analogy is exact at this level, but it does not give a bijection between primes, graph cycles, and Kerr geodesics. Also, the weight-four Eisenstein series in §5 and the weight-two cuspidal Brandt forms are different modular objects.

## 9. Does Elser–Sloane turn the 8D black hole into the Queen's 4D Kerr metric?

**That conclusion has not been derived by these calculations.** The [golden projection proof](GOLDEN_TRANSVERSE_FANO_PROOF_2026-09-12.md) establishes maps of Euclidean lattice coordinates and nested subspaces. The Queen's papers analyze curvature invariants and induced surfaces of an already specified four-dimensional Kerr metric:

- [Abdelqader–Lake](https://arxiv.org/abs/1412.8757).
- [Pelavas–Neary–Lake](https://arxiv.org/abs/gr-qc/0012052).

A point projection is insufficient to define a metric on its image. Many source points have the same image, and their metric data need not agree. One must specify the time direction, the map on the actual Lorentzian manifold, and the rule for eliminating or retaining the perpendicular fields.

For example, if a real coordinate projection is locally $y=Rx$, one possible quotient test would examine

$$
\widehat g^{ab}(x)=R^a{}_A\,g_8^{AB}(x)\,R^b{}_B.
$$

For this prescription to define an inverse metric on the quotient, it must depend only on $y$, be nondegenerate, and have Lorentzian signature. Those properties are requirements to check, not automatic consequences of rank $R=4$. A chosen section or an averaging prescription is a different construction and must be specified as such.

If a candidate $g_4$ is obtained, compute its Ricci tensor and full metric/invariant data and establish local equivalence to Kerr with consistent mass and spin parameters. A matching radius or one Weyl scalar is not enough.

There are already partial constructions in the thesis:

- Receipt 196 proves projected Euclidean moments and their algebraic complex-time continuation. It distinguishes this from the physical acceptance-window operator.
- Chapter 4 §4.5.4 describes a Lorentzian lattice extension based on $\mathbb{II}_{9,1}$, a different, ten-dimensional starting space. That construction is not itself a projection theorem for an 8D Myers–Perry metric.
- The earlier tensor test shows that fixing extra angles of the 8D metric gives a non-vacuum four-dimensional slice. That result concerns that slice; it is not a test of Elser–Sloane.
- The existing scalar/Maxwell action can admit the Kerr family under the constant-field vacuum conditions in the tensor note. It does not, by that fact alone, identify the projected parent metric.

Thus the established mathematical connections are:

$$
\mathrm{Fano}\longrightarrow\mathrm{Hamming}\longrightarrow E_8
\longrightarrow\Theta_{E_8}\longrightarrow\text{prime shell arithmetic},
$$

$$
\text{prime level and isogeny degree}\longrightarrow
\text{Brandt operator}\longrightarrow\text{spectra and primitive cycles},
$$

and, under the stated gravitational assumptions,

$$
\text{Einstein dynamics and rotating ansatz}\longrightarrow
\text{Kerr/Myers–Perry metrics}\longrightarrow\text{geodesic orbits}.
$$

An actual Lorentzian field/metric map must connect these branches to establish the proposed single physical object. The shared counts and symmetries motivate that map; the explicit constructions above let us test it without presupposing its result.

## 10. Exact receipts

The [new Sage calculation](sage/first_principles_fano_e8_primes_2026_09_12.sage) passes **38 exact checks**. The [JSON output](sage/_out/first_principles_fano_e8_primes_2026_09_12.json) contains the code distribution, lattice Gram matrix, shell counts, freshly computed Brandt matrix and polynomial, reduced quadratic forms, traces, cycle counts, and source hash.

The all-input octonion norm identity, finite code/root identities, and polynomial computations are exact. The all-shell theta formula uses the stated modularity theorem; finite coefficient checks are its independent controls. The universal cycle product has the analytic/formal proof in §8. No new Lean certification or microscopic Kerr-from-E8 theorem is asserted.

Run from the repository root:

    DOT_SAGE=/tmp/queens-kerr-sage sage thesis_final/04_substrate/sage/first_principles_fano_e8_primes_2026_09_12.sage
