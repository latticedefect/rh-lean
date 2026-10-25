# Born probabilities from closed paths and half-densities

**Framework author:** Tom Blackburn  
**Exact receipt:** `11_qm_brandt_arithmetic/sage/185_born_square_uniqueness_and_half_density.sage`  
**Machine output:** `11_qm_brandt_arithmetic/sage/_out/185_born_square_uniqueness_and_half_density.json`  
**Companion Bell receipt:** `11_qm_brandt_arithmetic/sage/184_deterministic_shared_path_chsh.sage`  
**Date:** 2026-09-08

## 1. Result

The Born square can be obtained by two independent arguments, provided their assumptions
are stated rather than hidden.

The first is a path/geometry argument. Reversing a complex path conjugates its amplitude,
so closing a forward path with its reverse gives

$$w(\mathcal A)=\overline{\mathcal A}\mathcal A=|\mathcal A|^2.$$

If amplitudes are weight-one half-densities, this square is not an optional probability
convention: it is the weight-two coordinate Jacobian. On the golden Möbius branch already
present in the thesis, the amplitude is $u_n=\varphi^{-n}$ and the induced density is
$u_n^2=\varphi^{-2n}$ exactly.

The second is a probability-uniqueness argument. On the complex four-dimensional Bell
space, any nonnegative, normalized, noncontextual measure that is additive on orthogonal
projectors has, by Gleason's theorem, the form

$$\mu(P)=\operatorname{tr}(\rho P).$$

Certainty of the prepared pure state fixes $\rho=|\psi\rangle\langle\psi|$, giving

$$
\mu(P)=\langle\psi|P|\psi\rangle
=\|P\psi\|^2.
$$

For a one-dimensional terminal projector $P=|m\rangle\langle m|$, this becomes

$$
\mu(P)=|\langle m|\psi\rangle|^2.
$$

That is the Born rule.

Receipt 185 verifies every finite algebraic step used here, reproduces all sixteen CHSH
probabilities as closed projected-path weights, and ends with **382/382 exact assertions
passed**.

The result is a conditional derivation, not yet an unconditional derivation from
$B_2(167)$. The remaining conditions are precise: the substrate must supply the physical
complex Hilbert/projector event structure, noncontextual additivity of the observable
probability measure, and the half-density transformation law for its path amplitudes.

## 2. Definitions fixed before the derivation

Let $\mathcal H$ be a finite-dimensional complex Hilbert space. A path from an initial
vertex $i$ to a terminal vertex $f$ passes through a sequence of intermediate vertices.
If an edge $e$ has complex weight $h_e$, the amplitude of one history is the ordered
product

$$\mathcal A(\gamma)=\prod_{e\in\gamma}h_e.$$

The amplitude for the terminal event is the coherent sum

$$\mathcal A(f\leftarrow i)=\sum_{\gamma:i\to f}\mathcal A(\gamma).$$

These are amplitudes, not probabilities. Alternatives are summed before any probability
functional is applied.

The reverse evolution is the adjoint. Therefore the reverse amplitude is

$$\mathcal A(i\leftarrow f)=\overline{\mathcal A(f\leftarrow i)}.$$

For a unitary transport $U$, the amplitude is $U_{fi}$ and its reverse is
$(U^\dagger)_{if}=\overline{U_{fi}}$.

The event algebra is the orthogonal-projector lattice of $\mathcal H$. A projector $P$
represents a yes/no terminal event, and mutually orthogonal projectors represent exclusive
events.

None of these definitions declares $|\mathcal A|^2$ to be a probability. The following
sections determine when that conclusion is forced.

## 3. Route I: closing the path

Compose a forward amplitude with its reversed amplitude:

$$
w_f
=(U^\dagger)_{if}U_{fi}
=\overline{U_{fi}}U_{fi}
=|U_{fi}|^2.
$$

This object has the required elementary properties:

### 3.1 Positivity

$$w_f=|U_{fi}|^2\ge0.$$

### 3.2 Phase blindness

For any phase $e^{i\theta}$,

$$
w(e^{i\theta}\mathcal A)
=e^{-i\theta}\overline{\mathcal A},e^{i\theta}\mathcal A
=w(\mathcal A).
$$

Receipt 185 verifies this exactly for the complete eighth-root phase orbit in
$\mathbb Q(\zeta_8)$.

### 3.3 Sequential composition

If two path segments have amplitudes $\mathcal A_1$ and $\mathcal A_2$, their composite
has amplitude $\mathcal A_2\mathcal A_1$, and

$$
w(\mathcal A_2\mathcal A_1)
=w(\mathcal A_2)w(\mathcal A_1).
$$

The receipt verifies this for all $8\times8=64$ pairs of eighth-root phases on two equal
binary legs.

### 3.4 Normalization

For a unitary $U$,

$$
\sum_f w_f
=\sum_f\overline{U_{fi}}U_{fi}
=(U^\dagger U)_{ii}
=1.
$$

Receipt 185 checks the forward/reverse identity, positivity, and normalization at every
terminal vertex from each of the four inputs of the Bell circuit.

The round trip therefore produces a nonnegative normalized terminal measure. What remains
is to show that another nonlinear function of $|\mathcal A|$ cannot be substituted while
preserving the probability structure.

## 4. The elementary exponent-uniqueness lemma

Suppose a radial probability weight has the form

$$w(z)=f(|z|),$$

and impose four assumptions:

1. $f(r)>0$ for $r>0$ and $f(1)=1$;
2. sequential composition is multiplicative, $f(rs)=f(r)f(s)$;
3. $f$ is continuous;
4. two equal $q=2$ branches of amplitude $1/\sqrt2$ have total probability one.

The continuous multiplicative functions on the positive reals are powers. To see this,
put

$$g(t)=-\log f(e^{-t}).$$

Then $g(t+s)=g(t)+g(s)$. Continuity removes the pathological Cauchy solutions, so
$g(t)=\alpha t$ and

$$f(r)=r^\alpha$$

for a real exponent $\alpha$.

The normalized equal split requires

$$
2f(1/\sqrt2)=1,
$$

so

$$
2(1/\sqrt2)^\alpha=1.
$$

Since $0<1/\sqrt2<1$, the exponential is injective, and

$$\boxed{\alpha=2}.$$

Thus the binary normalization does not merely accommodate the square. Within the stated
continuous multiplicative class, it selects it uniquely.

Continuity is a genuine assumption. Dropping it permits pathological multiplicative
functions. Also, this lemma assumes that probability depends only on the amplitude's
magnitude. The next route replaces those scalar assumptions with conditions on the full
projector event structure.

## 5. Route II: Gleason uniqueness on the Bell space

Let $\mu$ assign probabilities to the projectors on $\mathcal H=\mathbb C^4$. Require:

1. **nonnegativity:** $\mu(P)\ge0$;
2. **normalization:** $\mu(I)=1$;
3. **orthogonal additivity:** if $P_iP_j=0$ for $i\ne j$, then
   $\mu(\sum_iP_i)=\sum_i\mu(P_i)$;
4. **noncontextuality of the observable measure:** the value $\mu(P)$ depends on the
   projector $P$, not on which complete orthogonal family contains it.

Gleason's theorem applies to real or complex Hilbert spaces of dimension at least three.
It says that such a measure is represented by a positive trace-one operator $\rho$:

$$\mu(P)=\operatorname{tr}(\rho P).$$

The theorem supplies uniqueness at the level of the entire projector lattice, not merely
at one equal split [@gleason1957].

Although receipt 185 performs its exact arithmetic in the cyclotomic subfield
$\mathbb Q(\zeta_8)$, the Hilbert space in this application is $\mathbb C^4$; the exact
field is only where the chosen matrix entries happen to lie. This distinction matters
because the original theorem is not being asserted for an incomplete rational number
field.

Now impose pure-preparation certainty. If $P_\psi=|\psi\rangle\langle\psi|$ and

$$\mu(P_\psi)=1,$$

then positivity and $\operatorname{tr}\rho=1$ force all of $\rho$'s support into the
one-dimensional range of $P_\psi$. Hence

$$\rho=P_\psi.$$

For any event projector $P$,

$$
\begin{aligned}
\mu(P)
&=\operatorname{tr}(P_\psi P)\\
&=\langle\psi|P|\psi\rangle\\
&=\langle P\psi|P\psi\rangle\\
&=\|P\psi\|^2.
\end{aligned}
$$

The last line is a closed projected path: propagate into the event subspace, then return
by the adjoint.

For a rank-one terminal event $P_m=|m\rangle\langle m|$,

$$
P_m|\psi\rangle=|m\rangle\langle m|\psi\rangle,
$$

so

$$
\boxed{\mu(P_m)=|\langle m|\psi\rangle|^2.}
$$

The Born rule is therefore forced by the Hilbert/projector probability assumptions.
Gleason's theorem does not derive those assumptions from a lattice; it states their unique
probability representation.

## 6. Hidden-path contextuality does not contradict projector noncontextuality

Receipt 184 proved that a deterministic representation of the CHSH table cannot factor
into Bell-local response functions. Its microscopic terminal map is global:

$$F(\xi,x,y).$$

That is contextual/nonlocal at the hidden-response level. The Gleason condition used here
is different: it says the **observable ensemble probability** assigned to one projector
does not change merely because the same projector is included in a different orthogonal
decomposition.

A hidden response can therefore depend on the full boundary while its averaged projector
measure remains $\operatorname{tr}(\rho P)$. There is no logical contradiction between
the two levels. What remains to be derived is a substrate dynamics whose global response
has precisely this noncontextual ensemble average.

## 7. The half-density route in the golden sector

The thesis already contains an exact geometric square. Let

$$
M=\begin{pmatrix}0&1\\1&1\end{pmatrix}
$$

act by the Möbius transformation

$$z\longmapsto\frac{az+b}{cz+d}.$$

At the golden fixed point $z_0=1/\varphi$, the automorphy factor of $M^n$ is

$$
j(M^n,z_0)=cz_0+d=\varphi^n.
$$

Define the weight-one path amplitude

$$u_n=j(M^n,z_0)^{-1}=\varphi^{-n}.$$

A one-dimensional coordinate density transforms by the absolute Jacobian. Since
$|\det M^n|=1$,

$$
\left|\frac{d(M^nz)}{dz}\right|_{z=z_0}
=\frac1{|cz_0+d|^2}
=\varphi^{-2n}
=|u_n|^2.
$$

The amplitude is a half-density: it carries one power of the inverse automorphy factor;
the measure carries two. Receipt 185 verifies these identities exactly for
$n=1,\ldots,30$, together with sequential composition

$$u_{n+1}=u_n\varphi^{-1}.$$

This supplies a geometric reason for the exponent two. It does not yet prove that every
physical amplitude of $B_2(167)$ is this particular half-density.

## 8. The exact (2,3,5) identity

The orientation-preserving golden generator is

$$
M^2=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
$$

Its determinant, trace, and discriminant are

$$
\det M^2=1,
\qquad
\operatorname{tr}M^2=3,
\qquad
(\operatorname{tr}M^2)^2-4\det M^2=3^2-4=5.
$$

The measure is the **second** power of the weight-one amplitude; the hyperbolic generator
has trace **three**; its quadratic fixed-point field has discriminant **five**:

$$
\boxed{
2=\text{density exponent},\qquad
3=\text{hyperbolic trace},\qquad
5=\text{quadratic discriminant}.}
$$

This is an exact arithmetic occurrence of Tom Blackburn's $2,3,5$ spine inside one object.
It is not an independent proof that these three integers generate physical reality. Its
value is that the integers are invariants calculated from one registered matrix, rather
than labels assigned to unrelated structures after the fact.

## 9. Recomputing the Bell probabilities without inserting their final values

Receipt 185 prepares

$$
|\Phi^+\rangle=\frac{|00\rangle+|11\rangle}{\sqrt2}
$$

by the two path layers of receipt 184. For every measurement event it constructs

$$
P_{ab|xy}
=\frac{I+aA_x}{2}\otimes\frac{I+bB_y}{2}
$$

and assigns the Gleason/closed-path measure

$$
p(a,b|x,y)
=\operatorname{tr}(P_{\Phi^+}P_{ab|xy})
=\|P_{ab|xy}|\Phi^+\rangle\|^2.
$$

The values are then calculated. Put

$$
p_+=\frac{2+\sqrt2}{8},
\qquad
p_-=\frac{2-\sqrt2}{8}.
$$

For $(x,y)=(0,0),(0,1),(1,0)$ the table is

| (a) | (b) | closed-path weight |
|---:|---:|---:|
| (-1) | (-1) | (p_+) |
| (-1) | (+1) | (p_-) |
| (+1) | (-1) | (p_-) |
| (+1) | (+1) | (p_+) |

For $(x,y)=(1,1)$, $p_+$ and $p_-$ are exchanged. The receipt derives these from the
projected paths, checks every projector has rank one, and verifies exact normalization and
no-signalling. The resulting correlators are

$$
E_{00}=E_{01}=E_{10}=\frac1{\sqrt2},
\qquad
E_{11}=-\frac1{\sqrt2},
$$

so

$$S_{\rm CHSH}=2\sqrt2.$$

Compared with receipt 184, the probabilities are no longer merely taken as projector Born
weights and passed to a deterministic sampler. Receipt 185 places the projector formula at
the end of the round-trip, half-density, and Gleason uniqueness chain.

## 10. What (B_2(167)) supplies now

The actual Brandt operator contributes three exact facts:

$$\dim B_2(167)=15,$$

$$B_2(167)\mathbf1=3\mathbf1,$$

and, for the diagonal monodromy-weight matrix $D$,

$$B_2(167)D=D B_2(167)^T.$$

Consequently

$$P=\frac13B_2(167)$$

has nonnegative rational entries and every row sums to one. The first equation supplies the
Ward normalization of the flip channels. The weighted-adjoint relation supplies the metric
in which path reversal is defined.

These are necessary parts of the proposed Born mechanism. They do not by themselves turn
the Markov entries $P_{ij}$ into quantum probabilities, and they do not establish the
four-dimensional complex projector lattice used by Gleason. Conflating the Markov matrix
with the quantum measure would skip the main bridge.

## 11. Proof ledger

### Exact computation/theorem

- Adjoint reversal conjugates every audited path amplitude.
- Closing a path produces $\overline{\mathcal A}\mathcal A\ge0$.
- Unitary transport makes all terminal closed-path weights sum to one.
- The closed weight is invariant under the eight exact phases in
  $\mathbb Q(\zeta_8)$.
- Closed weights compose multiplicatively on sequential legs.
- Under continuous radial multiplicativity, the normalized binary split uniquely fixes
  exponent two.
- Gleason's theorem gives $\mu(P)=\operatorname{tr}(\rho P)$ on $\mathbb C^4$ under the
  stated projector-measure hypotheses.
- Pure-preparation certainty fixes $\rho=|\psi\rangle\langle\psi|$.
- All sixteen Bell probabilities equal closed projected-path norms.
- The golden weight-one amplitude squares to the weight-two Jacobian for thirty exact
  depths.
- $M^2$ has determinant $1$, trace $3$, and discriminant $5$.
- $B_2(167)$ has exact Ward normalization and weighted-adjoint relation.
- Receipt 185 passes **382/382 assertions**.

### Assumptions still requiring derivation from the substrate

- Receipt 186 now constructs the complexified local $M_2$ event algebra from the
  two-dimensional golden sector of the actual $B_2(167)$ matrix and embeds its tensor
  square exactly in the 225-state product module. It does not derive that this
  complexification and tensor product are the physical state-composition law.
- The observable probability assignment is additive and noncontextual on that projector
  lattice.
- Physical lattice amplitudes transform as half-densities.
- Receipt 186 selects the four-dimensional Bell sector and its CHSH axes algebraically;
  receipt 187 selects the metric coevaluation state as the unique ground ray of every
  positive two-channel golden Ward square; receipt 188 derives the isotropic two-channel
  sum from the magic-angle $S_3$ tight frame. What remains is their physical realization
  for separated cells, including the equal microscopic coupling and operator map.
- The global deterministic terminal map of receipt 184 dynamically averages to the unique
  projector measure, rather than being constructed from it afterward.

## 12. Verdict

The Born rule is no longer an unexplained square inside the finite model. The square has a
three-part justification:

$$
\boxed{
\begin{array}{c}
\text{adjoint reversal closes a path as }\overline{\mathcal A}\mathcal A,\\[2mm]
\text{half-density geometry turns that square into a coordinate measure,}\\[2mm]
\text{Gleason uniqueness excludes another additive noncontextual projector rule.}
\end{array}}
$$

That is a rigorous conditional derivation. Calling it unconditional would still smuggle in
the physical composition, noncontextual projector-measure and half-density hypotheses.
Receipt 186 constructs the local projector algebra, narrowing the next decisive theorem:
derive its physical tensor composition and noncontextual additive frequency measure from the
Brandt/FCC path algebra, or derive a failure showing that the proposed substrate cannot
supply them.
