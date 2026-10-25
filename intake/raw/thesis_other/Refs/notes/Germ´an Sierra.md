The Riemann zeros as spectrum and the Riemann hypothesis
Germ´an Sierra
Instituto de F´ısica Te´orica UAM/CSIC,
Universidad Aut´onoma de Madrid, Cantoblanco, Madrid, Spain.
We present a spectral realization of the Riemann zeros based on the propagation of a massless
Dirac fermion in a region of Rindler spacetime and under the action of delta function potentials
localized on the square free integers. The corresponding Hamiltonian admits a self-adjoint extension
that is tuned to the phase of the zeta function, on the critical line, in order to obtain the Riemann
zeros as bound states. The model suggests a proof of the Riemann hypothesis in the limit where the
potentials vanish. Finally, we propose an interferometer that may yield an experimental observation
of the Riemann zeros.
Contents
I. Introduction 2
II. The semiclassical XP Berry, Keating and Connes model 2
III. The quantum XP model 4
IV. The Landau model and XP 5
V. The XP model revisited 7
VI. The space-time geometry of the modified XP models 10
VII. Diracization of H = X(P + `
2
p/P) 12
VIII. ξ-functions: P´olya’s is massive and Riemann’s is massless 14
IX. The massive Dirac Model in Rindler coordinates 16
X. The massless Dirac equation with delta function potentials 18
XI. Heuristic approach to the spectrum 21
XII. The Riemann zeros as spectrum and The Riemann hypothesis 23
1. Normalizable eigenstates 23
2. The Magnus expansion 24
3. Perron formula 25
XIII. The Riemann interferometer 28
XIV. Dirac models for a class of modified ζ and L functions 29
XV. Conclusions 30
Acknowledgements 31
References 31
arXiv:1601.01797v4 [math-ph] 16 Apr 2019
2
I. INTRODUCTION
One of the most promising approaches to prove the Riemann Hypothesis [1]-[7] is based on the conjecture, due to
P´olya and Hilbert, that the Riemann zeros are the eigenvalues of a quantum mechanical Hamiltonian [8]. This bold
idea is supported by several results and analogies involving Number Theory, Random Matrix Theory and Quantum
Chaos [9]-[17]. However the construction of a Hamiltonian whose spectrum contains the Riemann zeros, has eluded the
researchers for several decades. In this paper we shall review the progress made along this direction starting from the
famous xp model proposed in 1999 by Berry, Keating and Connes [18]-[20], that inspired many works [21]-[45], some
of them will be discuss below. See [46] for a general review on physical approaches to the RH. Another approaches to
the RH and related material can be found in [47]-[63].
To relate xp with the Riemann zeros, Berry, Keating and Connes used two different regularizations. The Berry
and Keating regularization led to a discrete spectrum related to the smooth Riemann zeros [18, 19], while Connes’s
regularization led to an absorption spectrum where the zeros are missing spectral lines [20]. A physical realization of
the Connes model was obtained in 2008 in terms of the dynamics of an electron moving in two dimensions under the
action of a uniform perpendicular magnetic field and a electrostatic potential [29]. However this model has not been
able to reproduce the exact location of the Riemann zeros. On the other hand, the Berry-Keating xp model, was
revisited in 2011 in terms of the classical Hamiltonians H = x(p+1/p), and H = (x+1/x)(p+1/p) whose quantizations
contain the smooth approximation of the Riemann zeros [32, 36]. Later on, these models were generalized in terms of
the family of Hamiltonians H = U(x)p + V (x)/p, that were shown to describe the dynamics of a massive particle in
a relativistic spacetime whose metric can be constructed using the functions U and V [35]. This result suggested a
reformulation of H = U(x)p + V (x)/p in terms of the massive Dirac equation in the aforementioned spacetimes [38].
Using this reformulation, the Hamiltonian H = x(p + 1/p) was shown to be equivalent to the massive Dirac equation
in Rindler spacetime, that is the natural arena to study accelerated observers and the Unruh effect [42]. This result
provides an appealing spacetime interpretation of the xp model and in particular of the smooth Riemann zeros.
To obtain the exact zeros, one has to make further modifications of the Dirac model. First of all, the fermion has to
become massless. This change is suggested by a field theory interpretation of the P´olya’s ξ function and its comparison
with the Riemann’s ξ function. On the other hand, inspired by the Berry’s conjecture on the relation between prime
numbers and periodic orbits [12, 14] we incorporated the prime numbers into the Dirac action by means of Dirac
delta functions [42]. These delta functions represent moving mirrors that reflect or transmit massless fermions. The
spectrum of the complete model can be analyzed using transfer matrix techniques that can be solved exactly in the
limit where the reflection amplitudes of the mirrors go to zero, that is when the mirrors become transparent. In
this limit we find that the zeros on the critical line are eigenvalues of the Hamiltonian by choosing appropriately the
parameter that characterizes the self-adjoint extension of the Hamiltonian. One obtains in this manner a spectral
realization of the Riemann zeros that differs from the P´olya and Hilbert conjecture in the sense that one needs to
fine tune a parameter to see each individual zero. In our approach we are not able to find a single Hamiltonian
encompassing all the zeros at once. Finally, we propose an experimental realization of the Riemann zeros using an
interferometer consisting in an array of semitransparent mirrors, or beam splitters, placed at positions related to the
logarithms of the prime numbers.
The paper is organized in a historical and pedagogical way presenting at the end of each section a summary of
achievements ( ), shortcomings/obstacles (✕) and questions/suggestions (?).
II. THE SEMICLASSICAL XP BERRY, KEATING AND CONNES MODEL
In this section we review the main results concerning the classical and semiclassical xp model [18–20]. A classical
trajectory of the Hamiltonian H = xp, with energy E, is given by
x(t) = x0 e
t
, p(t) = p0 e
−t
, E = x0p0 , (2.1)
that traces the parabola E = xp in phase space plotted in Fig.1. E has the dimension of an action, so one should
multiply xp by a frequency to get an energy, but for the time being we keep the notation H = xp. Under a time
reversal transformation, x → x, p → −p one finds xp → −xp, so that this symmetry is broken. This is why reversing
the time variable t in (2.1) does not yield a trajectory generated by xp. As t → ∞, the trajectory becomes unbounded,
that is |x| → ∞, so one expects the semiclassical and quantum spectrum of the xp model to form a continuum. In
order to get a discrete spectrum Berry and Keating introduced the constraints |x| ≥ `x and |p| ≥ `p, so that the
particle starts at t = 0 at (x, p) = (`x, E/`x) and ends at (x, p) = (E/`p, `p) after a time lapse T = log(E/`x`p) (we
assume for simplicity that x, p > 0). The trajectories are now bounded, but not periodic. A semiclassical estimate of
3
the number of energy levels, nBK(E), between 0 and E > 0 is given by the formula
nBK(E) = ABK
2π~
=
E
2π~

log E
`x`p
− 1

+
7
8
, (2.2)
where ABK is the phase space area below the parabola E = xp and the lines x = `x and p = `p, measured in units of
the Planck’s constant 2π~ (see Fig. 1). The term 7/8 arises from the Maslow phase [18]. In the course of the paper,
we shall encounter this equation several times with the constant term depending on the particular model.
{x
{p
E = xp
x
p
L
L
E = xp
x
p
FIG. 1: Left: The region in shadow describes the allowed phase space with area ABK bounded by the classical trajectory (2.1)
with E > 0 and the constraints x ≥ `x, p ≥ `p. Right: Same as before with the constraints 0 < x, p < Λ.
Berry and Keating compared this result with the average number of Riemann zeros, whose imaginary part is less
than t with t  1,
hn(t)i ' t
2π

log t
2π
− 1

+
7
8
+ O(1/t), (2.3)
finding an agreement with the identifications
t =
E
~
, `x `p = 2π~. (2.4)
Thus, the semiclassical energies E, expressed in units of ~, are identified with the Riemann zeros, while `x`p is
identified with the Planck’s constant. This result is remarkable given the simplicity of the assumptions. But one must
observe that the derivation of eq.(2.2) is heuristic, so one goal is to find a consistent quantum version of it.
Connes proposed another regularization of the xp model based on the restrictions |x| ≤ Λ and |p| ≤ Λ, where Λ is
a common cutoff, which is taken to infinity at the end of the calculation [20]. The semiclassical number of states is
computed as before yielding (see Fig. 1, we set ~ = 1)
nC(E) = AC
2π
=
E
2π
log Λ
2
2π
−
E
2π

log E
2π
− 1

. (2.5)
The first term on the RHS of this formula diverges in the limit Λ → ∞, which corresponds to a continuum of states.
The second term is minus the average number of Riemann zeros, which according to Connes, become missing spectral
lines in the continuum [17, 20]. This is called the absorption spectral interpretation of the Riemann zeros, as opposed
to the standard emission spectral interpretation where the zeros form a discrete spectrum. Connes, relates the minus
sign in eq.(2.5) to a minus sign discrepancy between the fluctuation term of the number of zeros and the associated
formula in the theory of Quantum Chaos. We shall show below that the negative term in Eq.(2.5) must be seen as a
finite size correction of discrete energy levels and not as an indication of missing spectral lines.
Let us give for completeness the formula for the exact number of zeros up to t [2, 3]
nR(t) = hn(t)i + nfl(t), (2.6)
hn(t)i =
θ(t)
π
+ 1, nfl(t) = 1
π
Im log ζ

1
2
+ it
,
4
where hn(t)i is the Riemann-von Mangoldt formula that gives the average behavior in terms of the function θ(t)
θ(t) = Im log Γ 
1
4
+
it
2

−
t
2
log π
t→∞ −→
t
2
log t
2π
−
t
2
−
π
8
+ O(1/t) , (2.7)
that can also be written as
e
2iθ(t) = π
−it Γ

1
4 +
it
2

Γ

1
4 −
it
2
 . (2.8)
θ(t) is the phase of the Riemann zeta function on the critical line, that can be expressed as
ζ

1
2
+ it
= e
−iθ(t) Z(t), (2.9)
where Z(t) is the Riemann-Siegel zeta function, or Hardy function, that on the critical line satisfies
Z(t) = Z(−t) = Z
∗
(t), t ∈ IR. (2.10)
Summary:
The semiclassical spectrum of the xp Hamiltonian reproduces the average Riemann zeros.
✕ There are two schemes leading to opposite physical realizations: emission vs absorption.
? Quantum version of the semiclassical xp models.
III. THE QUANTUM XP MODEL
To quantize the xp Hamiltonian, Berry and Keating used the normal ordered operator [18]
Hˆ =
1
2
(x pˆ+ ˆp x) = −i~

x
d
dx +
1
2

, x ∈ IR, (3.1)
where x belongs to the real line and ˆp = −i~d/dx is the momentum operator. We shall show below, that despite
of being a natural quantization of the classical xp Hamiltonian, it does not reproduce the semiclassical spectrum
obtained in the previous section. It is however of great interest to study it in detail since it is the basis of the rest of
the work.
It is convenient to restrict x to the positive half-line, then (3.1) is equivalent to the expression
Hˆ =
√
x pˆ
√
x, x ≥ 0 . (3.2)
Hˆ is an essentially self-adjoint operator acting on the Hilbert space L
2
(0, ∞) of square integrable functions in the
half line IR+ = (0, ∞) [23, 24, 30]. The eigenfunctions, with eigenvalue E, are given by
ψE(x) = 1
√
2π~
x
− 1
2 + iE
~ , x > 0, E ∈ IR, (3.3)
and the spectrum is the real line IR. The normalization of (3.3) is given by the Dirac’s delta function
hψE|ψE0 i =
Z ∞
0
dx ψ∗
E(x) ψE0 (x) = δ(E − E
0
). (3.4)
The eigenfunctions (3.3) form an orthonormal basis of L
2
(0, ∞), that is related to the Mellin transform in the same
manner that the eigenfunctions of the momentum operator ˆp, on the real line, are related to the Fourier transform
[24]. If one takes x in the whole real line, then the spectrum of the Hamiltonian (3.1) is doubly degenerate. This
degeneracy can be understood from the invariance of xp under the parity transformation x → −x, p → −p, which
allows one to split the eigenfunctions with energy E into even and odd sectors
ψ
(e)
E
(x) = 1
√
2π~
|x|
− 1
2 + iE
~ , ψ(o)
E
(x) = sign x
√
2π~
|x|
− 1
2 + iE
~ , x ∈ IR, E ∈ IR. (3.5)
5
Berry and Keating computed the Fourier transform of the even wave function ψ
(e)
E
(x) [18]
ψˆ
(e)
E
(p) = 1
√
2π~
Z ∞
−∞
dx ψ(e)
E
(x) e
−ipx/~
(3.6)
=
1
√
2π~
|p|
− 1
2 − iE
~ (2~)
iE/~
Γ

1
4 +
iE
2~

Γ

1
4 −
iE
2~
 ,
which means that the position and momentum eigenfunctions are each other’s time reversed, giving a physical interpretation of the phase θ(t), see Eq.(2.8). Choosing odd eigenfunctions leads to an equation similar to Eq.(3.6) in terms
of the gamma functions Γ( 3
4 ±
iE
2
) that appear in the functional relation of the odd Dirichlet characters. Equation
(3.6) is a consequence of the exchange x ↔ p symmetry of the xp Hamiltonian, which seems to be an important
ingredient of the xp model.
Comments:
• Removing Connes’s cutoff, i.e. Λ → ∞, gives the quantum Hamiltonians (3.1) or (3.2), whose spectrum is a
continuum. This shows that the negative term in Eq.(2.5) does not correspond to missing spectral lines. In the
next section we give a physical interpretation of this term in another context.
• xp is invariant under the scale transformation (dilations) x → Kx, p → K−1p, with K > 0. An example
of this transformation is the classical trajectory (2.1), whose infinitesimal generator is xp. Under dilations,
`x → K`x, `p → K−1
`p, so the condition `x`p = 2π~ is preserved. Berry and Keating suggested to use integer
dilations K = n, corresponding to evolution times log n, to write [18]
ψE(x) →
X∞
n=1
ψE(nx) = 1
√
2π~
x
− 1
2 + iE
~
X∞
n=1
1
n
1
2 − iE
~
=
1
√
2π~
x
− 1
2 + iE
~ ζ(1/2 − iE/~). (3.7)
If there exists a physical reason for this quantity to vanish one would obtain the Riemann zeros En. Equation
(3.7) could be interpreted as the breaking of the continuous scale invariance to discrete scale invariance.
Summary:
✕ The normal order quantization of xp does not exhibit any trace of the Riemann zeros.
The phase of the zeta function appears in the Fourier transform of the xp eigenfunctions.
IV. THE LANDAU MODEL AND XP
Let us consider a charged particle moving in a plane under the action of a perpendicular magnetic field and an
electrostatic potential V (x, y) ∝ xy [29]. The Langrangian describing the dynamics is given, in the Landau gauge, by
L =
µ
2
( ˙x
2 + ˙y
2
) −
eB
c
yx˙ − eλxy , (4.1)
where µ is the mass, e the electric charge, B the magnetic field, c the speed of light and λ a coupling constant that
parameterizes the electrostatic potential. There are two normal modes with real, ωc, and imaginary, ωh, angular
frequencies, describing a cyclotronic and a hyperbolic motion respectively. In the limit where ωc >> |ωh|, only the
Lowest Landau Level (LLL) is relevant and the effective Lagrangian becomes
Leff = px˙ − |ωh|xp, p =
~y
`
2
, ` =

~c
eB 1/2
, (4.2)
where ` is the magnetic length, which is proportional to the radius of the cyclotronic orbits in the LLL. The coordinates
x and y, which commute in the 2D model, after the proyection to the LLL become canonical conjugate variables, and
the effective Hamiltonian is proportional to the xp Hamiltonian with the proportionality constant given by the angular
6
frequency |ωh| (this is the missing frequency factor mentioned in section II). The quantum Hamiltonian associated to
the Lagrangian (4.1) is
Hˆ =
1
2µ
"
pˆx +

pˆy +
~
`
2
x
2
#
+ eλxy , (4.3)
where ˆpx = −i~∂x and ˆpy = −i~∂y. After a unitary transformation (4.3) becomes the sum of two commuting
Hamiltonians corresponding to the cyclotronic and hyperbolic motions alluded to above
H = Hc + Hh, (4.4)
Hc =
ωc
2
(ˆp
2 + q
2
), Hh =
|ωh|
2
(P Qˆ + QPˆ).
In the limit ωc  |ωh| one has
ωc '
eB
µc
, |ωh| ∼ λc
B
. (4.5)
The unitary transformation that brings Eq. (4.3) into Eq.(4.4) corresponds to the classical canonical transformation
q = x + py, p = px, Q = −py, P = y + px . (4.6)
When ωc  |ωh|, the low energy states of H are the product of the lowest eigenstate of Hc, namely ψ = e
−q
2/2`
2
,
times the eigenstates of Hh that can be chosen as even or odd under the parity transformation Q → −Q
Φ
+
E
(Q) = 1
|Q|
1
2 −iE
, Φ
−
E
(Q) = sign(Q)
|Q|
1
2 −iE
. (4.7)
The corresponding wave functions are given by (we choose |ωh| = 1)
ψ
±
E
(x, y) = C
Z
dQ e−iQy/`2
e
−(x−Q)
2/2`
2
Φ
±
E
(Q), (4.8)
where C is a normalization constant, which yields
ψ
+
E
(x, y) = C
+
E
e
− x
2
2`2 M

1
4
+
iE
2
,
1
2
,
(x − iy)
2
2`
2

, (4.9)
ψ
−
E
(x, y) = C
−
E
(x − iy)e
− x
2
2`2 M

3
4
+
iE
2
,
3
2
,
(x − iy)
2
2`
2

,
where M(a, b, z) is a confluent hypergeometric function [64]. Fig.2 shows that the maximum of the absolute value of
ψ
+
E
is attained on the classical trajectory E = xy (in units of ~ = ` = 1). This 2D representation of the classical
trajectories is possible because in the LLL x and y become canonical conjugate variables and consequently the 2D
plane coincides with the phase space (x, p).
To count the number of states with an energy below E one places the particle into a box: |x| < L, |y| < L and
impose the boundary conditions
ψ
+
E
(x, L) = e
ixL/`2
ψ
+
E
(L, x), (4.10)
which identifies the outgoing particle at x = L with the incoming particle at y = L up to a phase. The asymptotic
behavior L  ` of (4.9) is
ψ
+
E
(L, x) ' e
−ixL/`2−x
2/2`
2 Γ

1
2

Γ

1
4 +
iE
2


L
2
2`
2
− 1
4 + iE
2
, (4.11)
ψ
+
E
(x, L) ' e
−x
2/2`
2 Γ

1
2

Γ

1
4 −
iE
2


L
2
2`
2
− 1
4 − iE
2
,
7
that plugged into the BC (4.10) yields
Γ

1
4 +
iE
2

Γ

1
4 −
iE
2


L
2
2`
2
−iE
= 1 , (4.12)
or using Eq.(2.8)
e
2iθ(E)

L
2
2π`2
−iE
= 1 . (4.13)
Hence the number of states n(E) with energy less that E is given by
n(E) '
E
2π
log 
L
2
2π`2

+ 1 − hn(E)i, (4.14)
whose asymptotic behavior coincides with Connes’s formula (2.5) for a cutoff Λ = L/`. In fact, the term hn(E)i is
the exact Riemann-von Mangoldt formula (2.6).
-10
-5
0
5
10
x
y
0.0
0.5
1.0
-10 -5 0 5 10
-10
-5
0
5
10
FIG. 2: Plot of |ψ
+
E (x, y)| for E = 10 in the region −10 < x, y < 10. Left: 3D representation, Right: density plot.
Summary:
The Landau model with a xy potential provides a physical realization of Connes’s xp model.
The finite size effects in the spectrum are given by the Riemann-von Mangoldt formula.
✕ There are no missing spectral lines in the physical realizations of xp `a la Connes.
V. THE XP MODEL REVISITED
An intuitive argument of why the quantum Hamiltonian (xpˆ+ ˆpx)/2 has a continuum spectrum is that the classical
trajectories of xp are unbounded. Therefore, to have a discrete spectrum one should modify xp in order to bound the
trajectories. This is achieved by the classical Hamiltonian [32]
HI = x

p +
`
2
p
p
!
, x ≥ `x. (5.1)
For |p| >> `p, a classical trajectory with energy E satisfies E ' xp, but for |p| ∼ `p, the coordinate |x| slows down,
reaches a maximum and goes back to the value `x, where it bounces off starting again at high momentum. In this
manner one gets a periodic orbit (see fig. 3)
8
I{x
, {pM
x
p
I{x
, {pM
x
p
FIG. 3: Classical trajectories of the Hamiltonians (5.1) (left) and (5.4) (right) in phase space with E > 0. The dashed lines
denote the hyperbola E = xp. (`x, `p) is a fixed point solution of the classical equations generated by (5.1) and (5.4).
x(t) = `x
|p0|
e
2t
q
(p
2
0 + `
2
p
)e−2t − `
2
p
, 0 ≤ t ≤ TE ,
p(t) = ±
q
(p
2
0 + `
2
p
)e−2t − `
2
p
, (5.2)
where TE is the period given by (we take E > 0)
TE = cosh−1 E
2`x`p
→ log E
`x`p
(E  `x`p). (5.3)
The asymptotic value of TE is the time lapse it takes a particle to go from x = `x to x = E/`p in the xp model.
The exchange symmetry x ↔ p of xp is broken by the Hamiltonian (5.1). To restore it, Berry and Keating proposed
the x − p symmetric Hamiltonian [36]
HII =

x +
`
2
x
x

p +
`
2
p
p
!
, x ≥ 0. (5.4)
Here the classical trajectories turn clockwise around the point (`x, `p), and for x  `x and p  `p, approach the
parabola E = xp (see Fig. 3). The semiclassical analysis of (5.1) and (5.4) reproduce the asymptotic behavior of
Eq.(2.2) to leading orders E log E and E, but differ in the remaining terms.
The two models discussed above have the general form
H = U(x)p + `
2
p
V (x)
p
, x ∈ D, (5.5)
where U(x) and V (x) are positive functions defined in an interval D of the real line. HI corresponds to U(x) =
V (x) = x, D = (`x, ∞), and HII corresponds to U(x) = V (x) = x + `
2
x/x, D = (0, ∞). The classical Hamiltonian
(5.5) can be quantized in terms of the operator
Hˆ =
√
U pˆ
√
U + `
2
p
√
V pˆ
−1
√
V , (5.6)
where ˆp
−1
is pseudo-differential operator

pˆ
−1ψ

(x) = −
i
~
Z ∞
x
dy ψ(y), (5.7)
9
x
ÈΨEÈ
FIG. 4: Absolute values of the wave function ψE(x), given in eq.(5.12) (continuous line), and x
− 1
2 (dashed line).
which satisfies that ˆp pˆ
−1 = ˆp
−1pˆ = 1 acting on functions which vanish in the limit x → ∞. The action of Hˆ is
(Hψˆ )(x) = −i~
p
U(x)
d
dx
np
U(x)ψ(x))o
−
i`2
p
~
Z ∞
x
dy p
V (x)V (y) ψ(y). (5.8)
The normal order prescription that leads from (5.5) to (5.8) will be derived in section VII in the case where U(x) =
V (x) = x, but holds in general [38]. We want the Hamiltonian (5.6) to be self-adjoint, that is [66, 67]
hψ1|Hˆ |ψ2i = hHψˆ
1|ψ2i. (5.9)
When the interval is D = (`x, ∞), Eq.(5.9) holds for wave functions that vanishes sufficiently fast at infinity and
satisfy the non local boundary condition
~ e
iϑ p
U(`x) ψ(`x) = `p
Z ∞
`x
dx p
V (x) ψ(x), (5.10)
where ϑ ∈ [0, 2π) parameterizes the self-adjoint extensions of Hˆ . The quantum Hamiltonian associated to (5.1) is
Hˆ
I =
√
x pˆ
√
x + `
2
p
√
x pˆ
−1 √
x, x ≥ `x , (5.11)
and its eigenfunctions are proportional to (see fig. 4)
ψE(x) = x
iE
2~ K1
2 − iE
2~

`px
~

∝
(
x
− 1
2 + iE
~ x  E
2`p
,
x
− 1
2 + iE
2~ e
−`px/~ x  E
2`p
,
(5.12)
where Kν(z) is the modified K-Bessel function [64]. For small values of x, the wave functions (5.12) behave as those
of the xp Hamiltonian, given in Eq.(3.3), while for large values of x they decay exponentially giving a normalizable
state. The boundary condition (5.10) reads in this case
~ e
iϑ p
`x ψ(`x) = `p
Z ∞
`x
dx √
x ψ(x), (5.13)
and substituting (5.12) yields the equation for the eigenenergies En,
e
iϑK1
2 − iE
2~

`x`p
~

− K1
2 + iE
2~

`x`p
~

= 0. (5.14)
For ϑ = 0 or π, the eigenenergies form time reversed pairs {En, −En}, and for ϑ = 0, there is a zero energy state
E = 0. Considering that the Riemann zeros form pairs sn = 1/2 ± itn, with tn real under the RH, and that s = 1/2
is not a zero of ζ(s), we are led to the choice ϑ = π. On the other hand, using the asymptotic behavior
Ka+ it
2
(z) −→ r
π
t

t
z
a
e
−πt/4
e
iπ
2
(a− 1
2
)

t
zeit/2
, a > 0, t  1, (5.15)
10
one derives in the limit |E|  ~,
K1
2 + iE
2~

`x`p
~

+ K1
2 − iE
2~

`x`p
~

= 0 −→ cos 
E
2~
log E
`x`pe

= 0 , (5.16)
hence the number of eigenenergies in the interval (0, E) is given asymptotically by
n(E) '
E
2π~

log E
`x`p
− 1

−
1
2
+ O(E
−1
). (5.17)
This equation agrees with the leading terms of the semiclassical spectrum (2.2) and the average Riemann zeros
(2.3) under the identifications (2.4). Concerning the classical Hamiltonian (5.4), Berry and Keating obtained, by a
semiclassical analysis, the asymptotic behavior of the counting function n(E)
n(t) '
t
2π

log t
2π
− 1

−
8π
t
log t
2π
+ . . . , t  1, (5.18)
where t = E/~ and `x`p = 2π~. Again, the first two leading terms agree with iemann’s formula (2.3), while the next
leading corrections are different from (5.17). In both cases, the constant 7/8 in Riemann’s formula (2.3) is missing.
Summary:
The Berry-Keating xp model can be implemented quantum mechanically.
✕ The classical xp Hamiltonian has to be modified with ad-hoc terms to have bounded trajectories.
✕ In the quantum theory the latter terms become non local operators.
✕ The modified xp quantum Hamiltonian related to the average Riemann zeros is not unique.
✕ There is no trace of the exact Riemann zeros in the spectrum of the modified xp models.
VI. THE SPACE-TIME GEOMETRY OF THE MODIFIED XP MODELS
In this section we show that the modified xp Hamiltonian (5.5) is a disguised general theory of relativity [35]. Let
us first consider the Langrangian of the xp model,
L = px˙ − H = px˙ − xp . (6.1)
In classical mechanics, where H = p
2/2m + V (x), the Lagrangian can be expressed solely in terms of the position x
and velocity ˙x = dx/dt. This is achieved by writing the momentum in terms of the velocity by means of the Hamilton
equation ˙x = ∂H/∂p = p/m. However, in the xp model the momentum p is not a function of the velocity because
x˙ = ∂H/∂p = x. Hence the Lagrangian (6.1) cannot be expressed uniquely in terms of x and ˙x. The situation changes
radically for the Hamiltonian (5.5) whose Lagrangian is given by
L = p x˙ − H = p x˙ − U(x)p − `
2
p
V (x)
p
. (6.2)
Here the equation of motion
x˙ =
∂H
∂p = U(x) − `
2
p
V (x)
p
2
, (6.3)
allows one to write p in terms of x and ˙x,
p = η`p
s
V (x)
U(x) − x˙
, η = sign p , (6.4)
where η = ±1 is the sign of the momentum that is a conserved quantity. The positivity of U(x) and V (x), imply that
the velocity ˙x must never exceed the value of U(x). Substituting (6.4) back into (6.2), yields the action
Sη = −`pη
Z p
−ds2 , (6.5)
11
{x
U
x
1
x
0
{x
x
1
x
0
FIG. 5: Left: Domain U of Minkowski spacetime given in Eq.(6.10). Right: The classical trajectory given in Eq.(5.2), and
plotted in Fig.3-left, becomes a straighline that bounces off regularly at the boundary (dotted line).
which, for either sign of η, is the action of a relativistic particle moving in a 1+1 dimensional spacetime metric
ds2 = 4V (x)(−U(x)dt2 + dtdx). (6.6)
The parameter `p plays the role of mc where m is the mass of the particle and c is the speed of light. This result
implies that the classical trajectories of the Hamiltonian (5.5) are the geodesics of the metric (6.6). The unfamiliar
form of (5.5) is due to a special choice of spacetime coordinates where the component gxx of the metric vanishes. A
diffeomorphism of x permits to set V (x) = U(x). The scalar curvature of the metric (6.6), in this gauge, is
R(x) = −2
∂
2
xV (x)
V (x)
, (6.7)
and vanishes for the models V (x) = x and V (x) = constant. For the Hamiltonian (5.4) one obtains R(x) =
−4`
2
x/(x(x
2 + `
2
x
)) which vanishes asymptotically.
The flatness of the metric associated to the Hamiltonian (5.1) implies the existence of coordinates x
0
, x1 where
(6.6) takes the Minkowski form
ds2 = ηµνdxµ
dxν
, diag ηµν = (−1, 1). (6.8)
The change of variables is given by
t =
1
2
log(x
0 + x
1
), x =
p
−(x
0)
2 + (x
1)
2 . (6.9)
Let U denote the space-time domain of the model. In both coordinates it reads
U = {(t, x) | t ∈ (−∞, ∞), x ≥ `x} =
n
(x
0
, x1
) | x
0 ∈ (−∞, ∞), x1 ≥
p
(x
0)
2 + `
2
x
o
. (6.10)
The boundary of U, denoted by ∂U, is the hyperbola x
1 =
p
(x
0)
2 + `
2
x
, that passes through the point (x
0
, x1
) = (0, `x),
(see fig 5). A convenient parametrization of the coordinates x
µ is given by the Rindler variables ρ and φ [68]
x
0 = ρ sinh φ, x1 = ρ cosh φ, (6.11)
or in light-cone coordinates
x
± = x
0 ± x
1 = ±ρe±φ
, (6.12)
12
where the Minkowski metric becomes
ds2 = −dx+ dx− = dρ2 − ρ
2
dφ2
. (6.13)
These coordinates describe the right wedge of Rindler spacetime in 1+1 dimensions
R+ =

(x
0
, x1
) | x
0 ∈ (−∞, ∞), x1 ≥ |x
0
|
	
= {(ρ, φ) | φ ∈ (−∞, ∞), ρ > 0} . (6.14)
Notice that U ⊂ R+. The boundary ∂U corresponds to the hyperbola ρ = `x that is the worldline of a particle moving
with uniform acceleration equal to 1/`x (in units c = 1). The Rindler variables are the ones used to study the Unruh
effect [65].
Let us now consider the classical Hamiltonian (5.4). The underlying metric is given by Eq.(6.6) with U(x) = V (x) =
x + `
2
x/x. The change of variables
t =
1
2
log(x
0 + x
1
), x =
p
−(x
0)
2 + (x
1)
2 − `
2
x
, (6.15)
brings the metric to the form
ds2 =
−(x
0
)
2 + (x
1
)
2
−(x
0)
2 + (x
1)
2 − `
2
x
ηµνdxµ
dxν =
ρ
2
ρ
2 − `
2
x
(dρ2 − ρ
2
dφ2
), ρ ≥ `x , (6.16)
which in the limit ρ → ∞ converges to the flat metric (6.13).
Summary:
The classical modified xp models are general relativistic theories in 1+1 dimensions.
H = x(p + `
2
p/p) is related to a domain U of Rindler space-time.
lp is the mass of the particle.
1/`x is the acceleration of a particle whose worldline is the boundary of U.
? Relativistic quantum field theory of the modified xp models.
VII. DIRACIZATION OF H = X(P + `
2
p/P)
In this section we show that the Dirac theory provides the relativistic quantum version of the modified xp models
[42]. We shall focus on the classical Hamiltonian H = x(p + `
2
p/p) because the flatness of the associated space-time
makes the computations easier, but the result is general: the quantum Hamiltonian (5.8) can be derived from the
Dirac equation in a curved space-time with metric (6.6) [38].
The Dirac action of a fermion with mass m in the spacetime domain (6.10) is given by (in units ~ = c = 1)
S =
i
2
Z
U
dx0
dx1 ψ¯(∂/ + im)ψ , (7.1)
where ψ is a two component spinor, ψ¯ = ψ
†γ
0
, ∂/ = γ
µ∂µ (∂µ = ∂/∂xµ), and γ
µ are the 2d Dirac matrices written in
terms of the Pauli matrices σ
x,y as
γ
0 = σ
x
, γ1 = −iσy
, ψ =

ψ−
ψ+

. (7.2)
The variational principle applied to (7.1) provides the Dirac equation
(∂/ + im)ψ = 0 , (7.3)
and the boundary condition
x˙
−ψ
†
−δψ− − x˙
+ψ
†
+δψ+ = 0, (7.4)
where ˙x
± = dx±/dφ = `xe
±φ
is the vector tangent to the boundary ∂U in the light-cone coordinates x
± = x
0 ± x
1
.
The Dirac equation reads in components
(∂0 − ∂1)ψ+ + imψ− = 0, (∂0 + ∂1)ψ− + imψ+ = 0 . (7.5)
13
If m = 0 then ψ± depends only x
±, and so the fields propagate to the left, ψ+(x
+), or to the right, ψ−(x
−), at the
speed of light. The derivatives in Eq.(7.5) can be written in terms the variables t and x using Eq.(6.9),
∂0 − ∂1 = −
2e
2t
x
∂x, ∂0 + ∂1 = e
−2t
(∂t + x∂x). (7.6)
Let us denote by ψ˜∓(t, x) the fermion fields in the coordinates t, x and by ψ∓(x
0
, x1
) the fields in the coordinates
x
0
, x1
. The relation between these fields is given by the transformation law
ψ− =

∂x
∂x−
1
2
ψ˜− = (2x)
− 1
2 e
tψ˜−, ψ+ =

∂x
∂x+
1
2
ψ˜− = (x/2) 1
2 e
−tψ˜+ . (7.7)
Plugging Eqs.(7.6) and (7.7) into (7.5) gives
i∂t ψ˜− = −i
√
x∂x
√
xψ˜−

+ mxψ˜+, ∂x(
√
xψ˜+) = im√
xψ˜− . (7.8)
The second equation is readly integrated
ψ˜+(x, t) = −
im
√
x
Z ∞
x
dy √
yψ˜−(y, t), (7.9)
and replacing it into the first equation in (7.8) gives
i∂t ψ˜−(x, t) = −i
√
x∂x
√
xψ˜−

− im2√
x
Z ∞
x
dy √
y ψ˜−(y, t). (7.10)
This is the Schroedinger equation with Hamiltonian (5.11) and the relation m = `p found in the previous section.
The non locality of the Hamiltonian (5.11) is a consequence of the special coordinates t, x where the component ψ˜+
becomes non dynamical and depends non locally on the component ψ˜− that is identified with the wave function of the
modified xp model. Similarly, the boundary condition (5.13) can be derived from the Eq.(7.4) as follows. In Rindler
coordinates the latter equation reads
e
−φψ
†
−(`x, φ) δψ−(`x, φ) = e
φψ
†
+(`x, φ) δψ+(`x, φ), ∀φ , (7.11)
that is solved by
−ieiϑ e
−φ/2 ψ−(`x, φ) = e
φ/2 ψ+(`x, φ), ∀φ , (7.12)
where ϑ ∈ [0, 2π). Using Eq.(7.7) this equation becomes
−ieiϑ ψ˜−(`x, t) = ψ˜+(`x, t), ∀t, (7.13)
that together with Eq.(7.9) yields Eq.(5.13). This completes the derivation of the quantum Hamiltonian and boundary
condition associated to H = x(p + `
2
p/p). The eigenfunctions and eigenvalue equation of this model were found in
Section V. However, we shall rederive them in alternative way that will provide new insights in the next section.
Let us start by constructing the plane wave solutions of the Dirac equation (7.5),

ψ−
ψ+

∝

e
iπ/4
e
β/2
e
−iπ/4
e
−β/2

e
i(−p
0x
0+p
1x
1
)
, (7.14)
where (p
0
, p1
) is the energy-momentum vector parameterized in terms of the rapidity variable β
(p
0
)
2 − (p
1
)
2 = m2
, (7.15)
p
0 = im sinh β, p1 = im cosh β, β ∈ (−∞, ∞).
In Rindler coordinates these plane wave solutions decay exponentially with the distance as corresponds to a localized
wave function
e
i(−p
0x
0+p
1x
1
) = e
−mρ cosh(β−φ) → 0, as ρ → ∞. (7.16)
14
The general solution of the Dirac equation is given by the linear superposition of plane waves (7.14). The superposition
that reproduces the eigenfunctions of the modified xp model is
ψ∓(ρ, φ) = e
±iπ/4
Z ∞
−∞
dβ e−iEβ/2
e
±β/2
e
−mρ cosh(β−φ)
(7.17)
= 2e
±iπ/4
e
(± 1
2 − iE
2
)φ K1
2 ∓ iE
2
(mρ),
that replaced in Eq.(7.12) gives
e
iϑ K1
2 − iE
2
(m`x) − K1
2 + iE
2
(m`x) = 0 , (7.18)
which coincides with the eigenvalue equation (5.14) with m = `p. Setting m`x = 2π and ϑ = π, brings Eq.(7.18) to
the form
ξH(t) ≡ K1
2 + it
2
(2π) + K1
2 − it
2
(2π) = 0. (7.19)
Summary:
The spectrum of a relativistic massive fermion in the domain U agrees with the average Riemann zeros.
? Does this result provide a hint on a physical realization of the Riemann zeros.
VIII. ξ-FUNCTIONS: POLYA’S IS MASSIVE AND RIEMANN’S IS MASSLESS ´
The function ξH(t) appearing in Eq.(7.19) reminds the fake ξ function defined by P´olya in 1926 [69, 70]
ξ
∗
(t) = 4π
2

K9
4 + it
2
(2π) + K9
4 − it
2
(2π)

. (8.1)
This function shares several properties with the Riemann ξ function
ξ(t) = 1
4
s(s − 1)Γ s
2

π
−s/2
ζ(s), s =
1
2
+ it , (8.2)
namely, ξ
∗
(t) is an entire and even function of t, its zeros lie on the real axis and behave asymptotically like the
average Riemann zeros, as shown by the expansion obtained using Eq.(5.15)
ξ
∗
(t)
t→∞ −→ 2
3/4π
−7/4
t
7/4
e
−πt/4
cos 
t
2
log 
t
2πe
+
7π
8

. (8.3)
The zeros of ξ(t), ξH(t) and ξ
∗
(t) are plotted in fig.6. The slight displacement between the two top curves is due to
the constant 7π/8 appearing in the argument of the cosine function in Eq.(8.3) as compared to that in Eq.(5.16).
1000 1001 1002 1003 1004 1005 t
FIG. 6: From bottom to top: plot of − log |ξ(t)| (Riemann zeros), − log |ξH(t)| (eigenvalues of the Hamiltonian (5.11) with
`x`p = 2π) and − log |ξ
∗
(t)| (P´olya zeros). The cusp represents the zeros of the corresponding functions.
15
The similarity between ξH(t) and ξ
∗
(t), and the relation between ξ
∗
(t) and ξ(t) provides a hint on the field theory
underlying the Riemann zeros. To show this, we shall review how P´olya arrived at ξ
∗
(t). The starting point is the
expression of ξ(t) as a Fourier transform [3]
ξ(t) = 4 Z ∞
1
dxd[x
3
2 ψ
0
(x)]
dx x
− 1
4 cos 
tlog x
2

, (8.4)
ψ(x) = X∞
n=1
e
−n
2πx, ψ0
(x) = dψ(x)
dx .
In the variable x = e
β
these equations become,
ξ(t) = Z ∞
0
dβ Φ(β) cos tβ
2
, (8.5)
Φ(β) = 2πe5β/4 X∞
n=1

2πeβn
2 − 3

n
2
e
−πn2
e
β
.
The function Φ(β) behaves asymptotically as
Φ(β) → 4π
2
e
9β/4
e
−πeβ
, β → ∞, (8.6)
which P´olya replaced by the following expression (see Fig. 7).
Φ
∗
(β) = 4π
2

e
9β/4 + e
−9β/4

e
−π(e
β+e
−β
)
. (8.7)
The function ξ
∗
(t) is defined as the Fourier transform of Φ∗
(β),
-3 -2 -1 1 2 3 Β
0.2
0.4
0.6
0.8
F, F
*
FIG. 7: Plot of Φ(β) (red on line), and Φ∗
(β) (blue on line). Outside the region |β| < 1 the difference is very small.
ξ
∗
(t) = Z ∞
0
dβ Φ
∗
(β) cos tβ
2
, (8.8)
which gives finally the Eq.(8.1). The function (7.19) can also be written as the Fourier transform
ξH(t) = Z ∞
0
dβ ΦH(β) cos tβ
2
, (8.9)
with
ΦH(β) = (e
β/2 + e
−β/2
)e
−2π cosh β
(8.10)
Observe that the term e
−2π cosh β appears in ΦH(β) and Φ∗
(β). The origin of this term in the Dirac theory is the
plane wave factor (7.16) of a fermion with mass m located at the boundary ρ = `x with m`x = 2π. This observation
16
suggests that the P´olya ξ function arises in the relativistic theory of a massive particle with scaling dimension 9/4,
rather than 1/2, that corresponds to a fermion (this would explain the different order of the corresponding Bessel
functions). The approximation Φ(β) ' Φ
∗
(β), that is e
−πeβ
' e
−2π cosh β
, can then be understood as the replacement
of a massless particle by a massive one. Indeed, the energy-momentum of a massless right moving particle is given
by p
0 = p
1 = Λe
β
, where Λ is an energy scale. The corresponding plane wave factor is e
−πeβ
, with Λ = π. For large
rapidities, β  1, a massive particle behaves as a massless one, i.e. e
−2π cosh β ' e
−πeβ
. However, for small rapidities
this is not the case. These arguments suggest that the field theory underlying the Riemann ξ function, if it exists,
must associated to a massless particle.
Summary:
The zeros of the Polya ξ
∗
function behave as the spectrum of a relativistic massive particle in the domain U.
? Polya’s construction of ξ
∗
suggests that the Riemann’s ξ function is related to a massless particle.
IX. THE MASSIVE DIRAC MODEL IN RINDLER COORDINATES
Let us formulate the Dirac theory in Rindler coordinates. Under a Lorentz transformation with boost parameter
λ, the light cone coordinates x
± and the Dirac spinors ψ± transform as
x
± → e
∓λ x
±, ψ± → e
±λ/2 ψ±, (9.1)
and the Rindler coordinates (6.11) as
φ → φ − λ, ρ → ρ. (9.2)
Hence the new spinor fields χ± defined as
χ± = e
±φ/2 ψ±, (9.3)
remain invariant under (9.2). The Rindler wedge R+, and its domain U, are also invariant under Lorentz transformations. The Dirac action (7.1) written in terms of the spinors χ± reads
S =
i
2
Z ∞
−∞
dφ Z ∞
`x
d ρ 
χ
†
−(∂φ + ρ∂ρ +
1
2
)χ− + χ
†
+(∂φ − ρ∂ρ −
1
2
)χ+ + imρ 
χ
†
−χ+ + χ
†
+χ−


, (9.4)
while the Dirac equation (7.3) and the boundary condition (7.12) become
(∂φ ± ρ∂ρ ±
1
2
)χ∓ + imρχ± = 0, (9.5)
and
−ieiϑ χ− = χ+ at ρ = `x . (9.6)
The infinitesimal generator of translations of the Rindler time φ, acting on the spinor wave functions, is the Rindler
Hamiltonian HR, that can be read off from (9.5)
i∂φχ = HR χ, χ =

χ−
χ+

, (9.7)
HR =

−i(ρ ∂ρ +
1
2
) mρ
mρ i(ρ ∂ρ +
1
2
)

=
√
ρ pˆρ
√
ρ σz + mρ σx
, (9.8)
where ˆpρ = −i∂/∂ρ, is the momentum operator conjugate to the radial coordinate ρ. Notice that the operator
Hρpρ = −i(ρ ∂ρ +
1
2
) = 1
2
(ρ pˆρ + ˆpρρ) = √
ρ pˆρ
√
ρ, (9.9)
17
coincides with Eq.(3.1) with the identification x = ρ (in units ~ = 1). The eigenfunctions of (9.9) are
Hρpρ ψE = E ψE, ψE =
1
√
2π
ρ
−1/2+iE, (9.10)
with real eigenvalue E for ρ > 0 (recall Eq.(3.3)). Thus HR consists of two copies of xp, with different signs
corresponding to opposite fermion chiralities that are coupled by the mass term mρσx
.
The scalar product of two wave functions, in the domain U, can be defined as
hχ1|χ2i =
Z ∞
`x
dρ
χ
∗
1,−χ2,− + χ
∗
1,+χ2,+

. (9.11)
The Hamiltonian HR is hermitean with this scalar product acting on wave functions that satisfy Eq.(9.6) and vanish
sufficiently fast at infinity, i.e. limρ→∞ ρ
1/2χ±(ρ, φ) = 0. The eigenvalues and eigenvectors of the Hamiltonian (9.8),
are given by the solutions of the Schroedinger equation
HR χ = ER χ, χ±(ρ, φ) = e
−iERφ ∓iπ/4K1
2 ±iER
(mρ), , ρ ≥ `x, (9.12)
which coincide with Eq.(7.17) with the identification
ER =
E
2
. (9.13)
The factor of 1/2 comes from the relation e
2t = x
0 + x
1 = ρeφ
(see Eq.(6.9)), that implies e
−iERφ ∝ e
−iEt. The
Rindler eigenenergies are obtained replacing E by 2ER in Eq.(7.18).
Comments:
• The Dirac Hamiltonian associated to the metric (6.16) is
H =

h mρΛ
mρΛ −h

, h = −i

ρ∂ρ +
1
2
+
1
2
ρ∂ρ(log Λ)
, Λ = ρ
p
ρ
2 − `
2
x
. (9.14)
In the limit ρ  `x this Hamiltonian converges towards (9.8).
• Gupta, Harikumar and de Queiroz proposed the Hamiltonian (xp/ + px/ )/2 as a Dirac variant of the xp Hamiltonian [37]. The Hamiltonian is defined on a semi-infinite cylinder and becomes effectively one dimensional by
considering the winding modes on the compact dimension. The eigenfunctions are given by Whittaker functions and the spectrum satisfies an equation similar to Eq.(4.12) in the Landau theory. In the limit where a
regularization parameter goes to zero one obtains a continuum spectrum with a correction term related to the
Riemann-von Mangoldt formula.
• Bender, Brody and M¨uller proposed recently a generalization of the xp operator [43]
H =
1
1 − e−ipˆ
(xpˆ+ ˆpx)(1 − e
−ipˆ
), (9.15)
with the property that its eigenvalues En give the Riemann zeros as zn =
1
2
(1 − iEn). This interesting result
follows from the fact the eigenfunctions of (9.15) are given in terms of the Hurwitz zeta function as ψz(x) =
ζ(z, x + 1) and imposing the boundary condition
ψzn
(0) = 0 → ζ(zn, 1) = ζ(zn) = 0 . (9.16)
Unfortunately the operator (9.15) is not self-adjoint, so that the reality of its eigenvalues is not guaranteed.
However, the authors of [43] found that iH has a P T symmetry which, if it is maximally broken, would imply
the reality of the eigenvalues. This property though remains to be proved. Further details can be found in
references [44, 45].
Summary:
The massless Dirac Hamiltonian in Rindler spacetime is the direct sum of xp and −xp.
The mass term couples the left and right modes of the fermions.
18
1 2 3 4
x
1
x
0
x
1
x
0
FIG. 8: Left: worldlines of the mirrors with accelerations an = 1/`n = 1/n (n = 1, 2, . . .). Right: A massless fermion (dotted
line) at the point (x
0
, x1
) = (0, 1) moves to the right until it hits a moving mirror where it can be reflected or transmitted.
X. THE MASSLESS DIRAC EQUATION WITH DELTA FUNCTION POTENTIALS
From analogies between the Polya ξ
∗
function, the Riemann ξ function and the ξH function of the massive Dirac
model, we conjectured in section VIII the existence of a massless field theory underlying ξ. At first look this idea does
not look correct because the Hamiltonian obtained by setting m = 0 in Eq.(9.8), is equivalent to two copies of the
quantum xp model which has a continuum spectrum. In fact, the mass term in that Hamiltonian is the mechanism
responsible for obtaining a discrete spectrum.
To resolve this puzzle we shall replace the bulk mass term in the Dirac action (9.4) by a sum of ultra-local interactions
placed at fixed values `n of the radial coordinate ρ [42]. These interactions can arise from moving mirrors, or beam
splitters, that move with a uniform acceleration 1/`n (see Fig. 8). The fermion moves freely, until it hits one of the
mirrors and it is reflected or transmitted. The moving mirrors are realized mathematically by delta functions added
to the massless Dirac action that couple the left and right components of the fermion on both sides of the mirror.
These delta functions provide the matching conditions for the wave functions and can be parameterized by a complex
number %n with n = 2, . . . , ∞. The scattering of the fermion at each mirror preserves unitarity that is equivalent to
the self-adjointness of the Hamiltonian.
The model is formulated in the spacetime U defined in Eq.(6.10). We divide U into an infinite number of domains
separated by hyperbolas with constant values of ρ = `n, as follows. First we define the intervals (see Fig.9)
In = {ρ | `n < ρ < `n+1}, n = 1, 2, . . . , ∞, (10.1)
where using the scale invariance of the model we set `1 = 1 (`1 plays the role of `x in previous sections).
FIG. 9: Intervals In defined in Eq.(10.1)
The partition of U is given by
U → U˜ = ∪
∞
n=1 Un, Un = In × IR, (10.2)
where the factor IR denotes the range of the Rindler time φ. See Fig. 8 for an example with `n = n. The wave
function of the model is the two component Dirac spinor (see Eq.(9.7))
χ(ρ) = 
χ−(ρ)
χ+(ρ)

, ρ ∈ I = ∪
∞
n=1In, (10.3)
19
and the scalar product is given by (recall Eq.(9.11))
hχ|χi =
X∞
n=1
Z `n+1
`n
dρ χ†
(ρ) · χ(ρ). (10.4)
The complex Hilbert space is H = L
2
(I,C) ⊕ L
2
(I,C) and the Hamiltonian is obtained setting m = 0 in Eq.(9.8)
H =

−i(ρ ∂ρ +
1
2
) 0
0 i(ρ ∂ρ +
1
2
)

, ρ /∈ I . (10.5)
H is a self-adjoint operator acting on the subspace Hϑ ⊂ H of wave functions that satisfy the boundary conditions
[42] (see [71] for the relation between self-adjointness of operators and boundary conditions)
χ ∈ Hϑ : χ(`
−
n
) = L(%n) χ(`
+
n
), (n ≥ 2), −ieiϑ χ−(`
+
1
) = χ+(`
+
1
), (10.6)
where
χ(`
±
n
) = lim
ε→0+
χ(`n ± ε), (10.7)
and
ϑ ∈ [0, 2π), L(%) = 1
1 − |%|
2

1 + |%|
2 2i%
−2i%∗ 1 + |%|
2

, % ∈ C, |%| 6= 1. (10.8)
This means that H satisfies
hχ1|Hχ2i = hHχ1|χ2i, χ1,2 ∈ Hϑ. (10.9)
This condition guarantees that the norm (10.4) of the state is conserved by the time evolution generated by the
Hamiltonian. The subspace Hϑ also depends on `n and %n but we shall not write this dependence explicitly. Similarly,
we shall also denote the Hamiltonian as Hϑ. The matching conditions (10.6) describe a scattering process where two
incoming waves χ
in
n
collide at the n
th-mirror and become two outgoing waves χ
out
n given by (see Fig. 10)
χ
in
n =

χ−(`
−
n
)
χ+(`
+
n
)

, χout
n =

χ−(`
+
n
)
χ+(`
−
n
)

, n > 1 . (10.10)
At the mirror n = 1, the components χ±(`
−
1
) of these vectors are null, i.e. there is no propagation at the left of the
boundary. The scattering process is described by the matrix Sn
χ
out
n = Sn χ
in
n
, Sn =
1
1 + |%n|
2

1 − |%n|
2 −2i%n
−2i%∗
n 1 − |%n|
2

, n > 1 , (10.11)
that is unitary,
Sn S
†
n = 1 . (10.12)
Notice that the boundary condition at ρ = `1, is also described by Eq.(10.11) with a parameter %1
%1 = −e
−iϑ
, (10.13)
that is a pure phase for the Hamiltonian Hϑ to be self-adjoint. The matrix L(%) satisfies
L(1/%∗
) = −L(%). (10.14)
Hence, replacing %n by 1/%∗
n gives a unitary equivalent model because the sign change at ρ = `n, given in Eq.(10.14),
can be compensated by changing the sign of the wave function in the remaining intervals. Hence, without losing
generality, we shall impose the condition |%n| < 1, ∀n > 1.
The eigenfunctions of the Hamiltonian (10.5) are the customary functions (see Eq.(3.3))
H χ = E χ −→ χ∓ ∝ ρ
−1/2±iE . (10.15)
20
FIG. 10: Left: scattering process taking place at the mirror located at ρ = `n for n > 1 (Eq.(10.11)). Right: reflexion at the
perfect mirror located at ρ = `1 (Eq.(10.6)).
From now one, we shall assume that E is a real number which is guaranteed by the self-adjointness of the Hamiltonian
H. In the n
th interval we take
χ∓,n(ρ) = e
±iπ/4 A∓,n
ρ
1/2∓iE , `n < ρ < `n+1, (10.16)
where A∓,n are constants that, in general, will depend on E. The phases e
±iπ/4 have been introduced by analogy
with those appearing in Eq.(9.12). The boundary values of χ at ρ = `
±
n
(n ≥ 1) are (see Eq.(10.7))
χ∓(`
+
n
) = χ∓,n(`n) = e
± iπ
4
A∓,n
`
1/2∓iE
n
, χ∓(`
−
n
) = χ∓,n−1(`n) = e
± iπ
4
A∓,n−1
`
1/2∓iE
n
. (10.17)
Let us define the vectors
|Ani =

A−,n
A+,n 
, n ≥ 1. (10.18)
The boundary conditions (10.6) together with Eqs.(10.17) imply
|An−1i = Tn |Ani (n ≥ 2), |A1i = |A1(ϑ)i =

1
e
iϑ 
, (10.19)
where the transfer matrix Tn is given by
Tn =
1
1 − |%n|
2

1 + |%n|
2 2%n `
−2iE
n
2%
∗
n
`
2iE
n 1 + |%n|
2

(n ≥ 2). (10.20)
The norm of the eigenstate can be computed using equations (10.4) and (10.16)
||χ||2 =
X∞
n=1
log `n+1
`n
hAn|Ani, hAn|Ani = |A−,n|
2 + |A+,n|
2
. (10.21)
The log term comes from the integral of the norm of the wave function in the n
th interval, R `n+1
`n
dρ/ρ (we used that
E is real). If %n = 0 then Tn = 1 which implies that |An−1i = |Ani. If this happens for all n, then |Ani = |A1i,
in which case the norm of these states diverges, but they can be normalized using Dirac delta functions, so they
correspond to scattering states. In the general case, iterating Eq.(10.19) yields |Ani in terms of |A1(ϑ)i
|Ani = T
−1
n T
−1
n−1
· · · T
−1
2
|A1(ϑ)i, n ≥ 2 . (10.22)
For special values of `n and %n one can find the exact expression of these amplitudes. An example is `n = e
n/2
, %n = cte
[42]. In order to make contact with the Riemann zeros, we shall consider a limit where the reflection coefficients vanish
asymptotically.
Summary:
The massless Dirac Hamiltonian with delta function potential is solvable by transfer matrix methods.
The model is completely characterized by the set of parameters {`n, %n}∞
n=2 and ϑ.
21
FIG. 11: Localization of the mirrors corresponding to the choice (11.4), together with the values of µ(n).
XI. HEURISTIC APPROACH TO THE SPECTRUM
Let us replace %n by ε%n, and consider the limit ε → 0 of the transfer matrix (10.20)
Tn ' 1 + ε τn + O(ε
2
), τn =

0 2%n `
−2iE
n
2%
∗
n
`
2iE
n 0

(n ≥ 2). (11.1)
Plugging this equation into Eq.(10.22) yields
|Ani '
1 − ε
Xn
m=2
τm
!
|A1(ϑ)i + O(ε
2
), n ≥ 2, (11.2)
and in components
A−,n ' 1 − 2ε eiϑ Xn
m=2
%m `
−2iE
m + O(ε
2
), A+,n ' e
iϑ − 2ε
Xn
m=2
%
∗
m `
2iE
m + O(ε
2
). (11.3)
For a normalizable state, the amplitudes A±,n have to vanish as n → ∞. In the next section we shall study in detail
the normalizability of the state. We shall make the following choice of lengths and reflection coefficients [42]
`n = n
1/2
, %n =
µ(n)
n1/2
, n > 1, (11.4)
where µ(n) is the Mo¨ebius function that is equal to (−1)r
, with r the number of distinct primes factors of a square
free integer n, and µ(n) = 0, if n is divisible by the square of a prime number [4]. See figs. 11 and 12 for a graphical
representation of Eqs.(11.4) and (11.3). The Moebius function has been used in the past to provide physical models
of prime numbers, most notably in the ideal gas of primons with fermionic statistics [72]-[73] and a potential whose
semiclassical spectrum are the primes [46, 74].
Another motivation of the choice (11.4) is the following [42]. Consider a fermion that leaves the boundary at ρ = `1,
moves rightwards until it hits the mirror at ρ = `n where it gets reflected and returns to the boundary. The time
lapse for the entire trajectory is given by
τn = 2 log(`n/`1) (11.5)
where we used the Rindler metric Eq.(6.13). If the mirror is associated to the prime p, that is `p =
√p, the time will
be given by τp = log p. This result reminds the Berry conjecture that postulates the existence of a classical chaotic
Hamiltonian whose primitive periodic orbits are labelled by the primes p, with periods log p, and whose quantization
will give the Riemann zeros as energy levels [12]. A classical Hamiltonian with this property has not been found,
but the array of mirrors presented above, displays some of its properties. In particular, the trajectory between the
boundary and the mirror at `p, with p a prime number, behaves as a primitive orbit with a period log p. Moreover,
the trajectories and periods of these orbits are independent of the energy of the fermion because it moves at the speed
of light.
Let us work out the consequences (11.4). The condition for a normalizable eigenstate, that is limn→∞ A±,n = 0, is
1 ' 2ε eiϑ X∞
n=1
µ(n)
n
1
2 +iE
=
2ε eiϑ
ζ(
1
2 + iE(ε)), (11.6)
where we have included the term n = 1 in the series because it does not modify its value when ε → 0. We have
employed the formula P∞
n=1 µ(n)/ns = 1/ζ(s) for a value of s where the series may not converge. In the next section
22
FIG. 12: Depiction of the amplitudes A±,∞ as the superposition of a principal wave with the waves resulting from the scattering
with all the mirrors along its trajectory (see Eq.(11.3)). The terms of higher order in ε correspond to more than one scattering.
we shall compute the value of the finite sum that determines the norm of the state. En(ε) denotes a solution such
that limε→0 En(ε) = En, where 1
2 + iEn is a zero of the zeta function. All known zeros of ζ(s) on the critical line are
simple, but we shall also consider the case where 1
2 + iEn might be a zero of order r ≥ 1, that is ζ
(r)
(s) 6= 0. The
Taylor expansion of ζ(
1
2 + iE(ε)) around 1
2 + iEn, in eq.(11.6) yields
1 '
2ε r! e
iϑ
i
r(En(ε) − En)
rζ
(r)(
1
2 + iEn)
. (11.7)
Hence En(ε) − En is of order ε
1/r, as ε → 0 and
ζ
(r)
(
1
2 + iEn)
ζ
(r)(
1
2 − iEn)
= (−1)r
e
2iϑ
. (11.8)
On the other hand, from Eq.(2.9) one finds
i
r
ζ
(r)
(
1
2
+ iEn) = e
−iθ(En)Z
(r)
(En), (11.9)
that plugged into (11.8) yields
e
2i(ϑ+θ(En)) = 1, ∀r (11.10)
We can collect these results in the equation
If ζ(
1
2
± iEn) = 0 and e
2i(ϑ+θ(En)) = 1 ⇐⇒ Hϑ χEn = En χEn
. (11.11)
Observe that ϑ is fixed mod π. In the next section we shall fix this ambiguity. This equation is heuristic. It has
been derived by i) solving the eigenvalue equation in the limit ε → 0, ii) imposing the vanishing of the eigenfunction
at infinity and iii) using the Dirichlet series of 1/ζ(s) in a region where it may not converge. In the next section we
shall derive Eq.(11.11) without making the previous assumptions (see Eq.(12.33)). Let us notice that this spectral
realization of the zeros requires the fine tuning of the parameter of ϑ in terms of the phase of the zeta function, θ(En)
(see fig. 13). This realization is different from the P´olya-Hilbert conjecture of a single Hamiltonian encompassing all
the Riemann zeros at once. This Hamiltonian would exist if θ(En) = θ0, ∀n, but this is certainly not the case.
Summary:
23
FIG. 13: Schematic representation of the array of mirrors that give rise to a spectral realization of the Riemann zeros. The
red and blue lines represent the left and right wave functions χ±,n(ρ). The wave functions are discontinuous at the moving
mirrors located at the positions `n =
√
n with n a square free integer. The knob on the left represents the scattering phase at
the perfect mirror that is set to minus the phase of the zeta function at the zero En, namely ϑ = −θ(En) mod π.
A Riemann zero, on the critical line, becomes an eigenvalue of the Hamiltonian Hϑ by tuning the phase ϑ
according to the phase of the zeta function.
✕ The previous result is obtained in the limit ε → 0 and is heuristic.
XII. THE RIEMANN ZEROS AS SPECTRUM AND THE RIEMANN HYPOTHESIS
In this section we provide rigorous arguments that support the heuristic results obtained previously. Let us first
review the main properties of the model discussed so far. The Hamiltonian, Eq.(10.5), describes the dynamics of a
massless Dirac fermion in the region of Rindler spacetime bounded by the hyperbola ρ = `1. The reflection of the
wave function at this boundary is characterized by a parameter ϑ, which is real for a self-adjoint Hamiltonian. At the
positions `n>1 the wave function is discontinuous due to the presence of delta function potentials characterized by the
reflections amplitudes %n, that provide the matching conditions of the wave function at those sites. An eigenfunction
χ, with eigenvalue E, has a simple expression, Eq.(10.16), in terms of the amplitudes An,±, that are related by the
transfer matrix Tn (10.20). The norm of χ is given by the sum of the squared length of the vectors An, weighted
with a factor that depends on the positions `n, Eq.(10.21). We introduce an scale factor ε in the parameters %n, that
allows us to study the limit ε → 0, where the mirrors become semi transparent. In this way we found an ansatz for
the parameters `n and %n that heuristically led to an individual spectral realization of the zeros by fine tuning the
parameter ϑ.
1. Normalizable eigenstates
Under the choice `n = n
1/2
, Eq.(10.21) becomes
||χ||2 =
1
2
X∞
n=1
log 
1 +
1
n

hAn|Ani. (12.1)
This series can be replaced by
||χ||2
c ≡
X∞
n=1
1
n
hAn|Ani, (12.2)
which is convergent if and only if (12.1) is convergent. The vectors An are obtained by acting on A1(ϑ) with the
transfer matrices Tn (see Eq.(10.22)). These matrices have unit determinant and can be written as the exponential
of traceless hermitean matrices, that is,
Tn = e
τn , τn =

0 rn`
−2iE
n
r
∗
n
`
2iE
n 0

, ∀E ∈ IR, (12.3)
24
where taking |%n| < 1,
rn =
%n
|%n|
log 1 + |%n|
1 − |%n|
, %n =
rn
|rn|
tanh |rn|
2
. (12.4)
To derive Eq.(12.3) we used the relation
exp 
0 a
b 0

=

cosh(√
ab) √a
ab sinh(√
ab)
√
b
ab sinh(√
ab) cosh(√
ab)
!
, ∀a, b ∈ C − {0} . (12.5)
If |%n| << 1 one gets rn ' 2%n, hence in that limit both parameters give the same result. Using Eq.(12.3), the
recursion relation (10.22) reads
|Aki = e
−τk e
−τk−1
. . . e−τ2
|A1i, k ≥ 2. (12.6)
2. The Magnus expansion
It is rather difficult to find an analytic expression of the product of matrices of Eq.(12.6). However, we can estimate
it replacing rn by εrn, and taking the limit ε → 0. Under this replacement Eq.(12.6) becomes
|Aki = e
−ετk e
−ετk−1
. . . e−ετ2
|A1i (k ≥ 2). (12.7)
The product of exponentials of matrices can be expressed as the exponential of a matrix given by the Magnus expansion
[76]
e
−ετk e
−ετk−1
. . . e−ετ2 = exp
−ε
Xn
n=2
τn −
ε
2
2
X
k
n1>n2=2
[τn1
, τn2
] + O(ε
3
)
!
(k ≥ 2). (12.8)
In the limit ε → 0 we truncate this expression to the term of order ε,
e
−ετk e
−ετk−1
. . . e−ετ2 ' exp
0 −ε
Pk
n=2 rn `
−2iE
n
−ε
Pk
n=2 r
∗
n
`
2iE
n 0
!
' exp 
0 −εMz(k)
−εM∗
z
(k) 0 
, (12.9)
which using (11.4))
rn =
µ(n)
n1/2
(12.10)
gives
Mz(k) = 1 + X
k
n=2
rn `
−2iE
n =
X
k
n=1
µ(n)
nz
, z =
1
2
+ iE . (12.11)
We have added the constant 1 to Mz(k), that does not affect the results in the limit ε → 0 . Using Eqs.(12.5), (12.7)
and (12.9) we obtain
|Ani ' exp 
0 −εMz(n)
−εM∗
z
(n) 0   1
e
iϑ 
(12.12)
=

cosh(|εMz(n)|) −
εMz(n)
|εMz(n)|
sinh(|εMz(n)|)
−
εM∗
z
(n)
|εMz(n)|
sinh(|εMz(n)| cosh(|εMz(n)|)
! 
1
e
iϑ 
=

cosh(|εMz(n)|) −e
−iΦz(n)
sinh(|εMz(n)|)
−e
iΦz(n)
sinh(|εMz(n)| cosh(|εMz(n)|)
  1
e
iϑ 
'


e
i
2
(ϑ−Φz(n))
e
−|εMz(n)|
cos( 1
2
(ϑ − Φz(n)) − ie|εMz(n)|
sin( 1
2
(ϑ − Φz(n))
e
i
2
(ϑ+Φz(n))
e
−|εMz(n)|
cos( 1
2
(ϑ − Φz(n)) + ie|εMz(n)|
sin( 1
2
(ϑ − Φz(n))

 (n ≥ 2),
25
where Φz(n) is the phase
e
−iΦz(n) =
Mz(n)
|Mz(n)|
. (12.13)
From (12.12) follows an estimate of the norm (12.2)
||χ||2
c ' Nz(ε) ≡
X∞
n=1
1
n
h
e
−2|εMz(n)|
(1 + cos(ϑ − Φz(n)) + e
2|εMz(n)|
(1 − cos(ϑ − Φz(n))i
, (12.14)
whose convergence depends on the asymptotic behaviour of Mz(n) and Φz(n). Nz(ε) has the lower bound
Nz(ε) ≥
X∞
n=1
2
n
e
−2|εMz(n)|
, (12.15)
that follows from the inequality
a(1 + b) + 1
a
(1 − b) ≥ 2a, a ∈ (0, 1], b ∈ [−1, 1] . (12.16)
If |Mz(n)| is a bounded the norm is infinite,
if |Mz(n)| < C, ∀n =⇒ Nz(ε) ≥
X∞
n=1
2
n
e
−2|ε|C = ∞. (12.17)
This case corresponds in general to eigenstates belonging to the continuum. Eigenstates with finite norm require
|Mz(n)| to be unbounded. Notice that Nz(ε) is the sum of two series with non negative terms. The convergence of
the first summand in (12.14) is guaranteed if
X∞
n=1
1
n
e
−2|εMz(n)| < ∞, (12.18)
which occurs if |Mz(n)| diverges sufficiently fast with n. The convergence of the second summand in (12.14) requires
Φz(n) to have a limit when n → ∞, and to choose the parameter ϑ such that
limn→∞
Φz(n) = ϑ . (12.19)
Moreover 1 − cos(ϑ − Φz(n)) must approach 0 sufficiently fast in order to compensate the factor 1
n
e
2ε|Mz(n)|
. We now
pass to analyze the latter conditions in detail.
3. Perron formula
Let us define the function
M0
z
(x) ≡
X
1≤n≤x
0 µ(n)
nz
, z =
1
2
+ iE, E ∈ IR, (12.20)
where P0
1≤n≤x means that the last term in the sum is multiplied by 1/2 when x is an integer. Fig. 14 shows M0
z
(n)
as a function of E for several values of n. Observe that |M0
z
(n)| increases with n when E is a zero. We shall derive
below this behavior. To compute M0
z
(x) we use Perron’s formula [80]
M0
z
(x) = lim
T→∞ Z c+iT
c−iT
ds
2πi
1
ζ(s + z)
x
s
s
, c >
1
2
, (12.21)
where we have used that Re z = 1/2. The integral (12.21) can be done by residue calculus [42]
lim
T→∞ Z c+iT
c−iT
ds
2πi
F(s) = X
Re sj<c
Ressj F(s), F(s) = 1
ζ(s + z)
x
s
s
, (12.22)
26
12 14 16 18 20 22 E
1
2
3
4
5
6
7
ÈM'zHnLÈ
FIG. 14: Plot of |M0
z(n)| defined in Eq.(12.20), for E ∈ (10, 23) and n = 50, 100, 150 (blue, orange, red curves) and 1/|ζ(1/2+iE)|
(black dotted line). Observe the increase with n at E = 14.13 . . . and E = 21.02 . . . which are the first two zeros of ζ.
where the sum runs over the poles sj of F(s) located to the left of the line of integration Re s = c, that is Re sj < c.
The poles of F(s) come from the zeros of sζ(s + z). The pole at s = 0 can be simple, or multiple, depending on the
values of ζ(z) and its derivatives. The remaining poles of F(s) come from the zeros of ζ(s + z), say sj + z = ρj , and
they lie to the left of the integration line, because the trivial and non trivial zeros of ζ, satisfy Re ρj < 1, that is
Re sj = Re(ρj − z) = Re ρj −
1
2
<
1
2
< c . (12.23)
To compute the residues of Eq.(12.22) we consider the cases: s = 0, sj + z a trivial zero of ζ and sj + z a non trivial
zero of ζ:
• s = 0. Let m ≥ 0 be the lowest integer such that ζ
(m)
(z) = d
mζ(z)/dzm 6= 0. Then F(s) has a pole of order
m + 1 at s = 0 with residue [81]
Ress=0 F(s) =



1/ζ(z) if ζ(z) 6= 0,
log x/ζ0
(z) −
1
2
ζ
00(z)/(ζ
0
(z))2
if ζ(z) = 0, ζ0
(z) 6= 0.
.
.
.
.
.
.
(log x)
m/ζ(m)
(z) + O((log x)
m−1
) if ζ(z) = · · · = ζ
(m−1)(z) = 0, ζ(m)
(z) 6= 0.
(12.24)
• sn = −2n − z (n = 1, 2, . . .), where F(s) has a simple pole due to the trivial zeros −2n of ζ.
Ress=−2n−z F(s) = x
−2n−z
−(2n + z)ζ
0(−2n)
, n = 1, 2, . . . , ∞. (12.25)
• sj = ρj − z 6= 0, then F(s) has a pole due to the non trivial zero ρj of ζ
Ress=sj F(s) =



x
ρj−z
(ρj−z)ζ
0(ρj )
, if ζ(ρj ) = 0, ζ0
(ρj ) 6= 0
m(ln x)m−1x
ρj−z
(ρj−z)ζ
(m)(ρj ) + O((ln x)
m−2
), if ζ(ρj ) = · · · = ζ
(m−1)(ρj ) = 0, ζ(m)
(ρj ) 6= 0, m ≥ 2
(12.26)
To make further progress we shall make the assumption that all the Riemann zeros are simple, a statement which is
not known to hold. The eventual case where there is a zero with double multiplicity will be considered elsewhere. In
the former situation we are led to consider only two cases depending on whether z is, or is not, a simple zero of ζ.
Collecting terms we get
Mz(x) = 1
ζ(z)
+
X
ρj
x
ρj−z
(ρj − z)ζ
0(ρj )
+
X∞
n=1
x
−2n−z
−(2n + z)ζ
0(−2n)
, if ζ(z) 6= 0 , (12.27)
Mz(x) = log x
ζ
0(z)
−
ζ
00(z)
2(ζ
0(z))2
+
X
ρj 6=z
x
ρj−z
(ρj − z)ζ
0(ρj )
+
X∞
n=1
x
−2n−z
−(2n + z)ζ
0(−2n)
, if ζ(z) = 0, ζ0
(z) 6= 0 . (12.28)
27
20 30 40 50 n
1.4
1.6
1.8
2.0
ÈM'zHnLÈ
20 30 40 50 n
4.0
4.5
5.0
5.5
ÈM'zHnLÈ
FIG. 15: Plot of |M0
z(n)| for n = 10, . . . , 50 and E = 20 (left) and E = 14.13.. (right). In red the values obtained doing the
sum in Eq.(12.20). In blue the sum of Eq.(12.27) for E = 20 and Eq.(12.30) for E = 14.13.., including the first 100 Riemann
zeros, and 20 trivial zeros. Observe the accuracy of the approximation. The slow increase in the latter plot is due to the factor
log n in Eq.(12.30).
where the sum P
ρj
runs over the non trivial zeros of ζ. These equations are verified numerically in Fig.15. The
last term in these equations, that comes from the trivial zeros, converges quickly and is finite for all x due to the
exponential increase of ζ
0
(−2n) [77]
ζ
0
(−2n) = (−1)nζ(2n + 1)(2n)!
2
2n+1π
2n
n→∞ −→ (−1)n√
πn  n
eπ
2n
. (12.29)
We do not know an estimation of the term depending on the sum over the non trivial zeros. If the Riemann
hypothesis is true the term x
ρj−z will oscillate as a function of x. We expect that for ζ(z) 6= 0, |Mz(x)| will not yield a
finite norm such that the corresponding eigenstate will not belong to the discrete spectrum. When ζ(z)) = 0, ζ0
(z) 6= 0,
we shall make the approximation
Mz(x) →
log x
ζ
0(z)
x → ∞ (12.30)
There could exists a finite part in this expression, in particular the term ζ
00(z)
2(ζ
0(z))2 , however the term involving the sum
over the Riemann zeros may give additional contributions. Using that ζ(1/2 + iE) = e
−iθ(E)Z(E) we find
Mx(z) →
i eiθ(E)
log x
Z0(E)
as x → ∞, 6= 0, (12.31)
hence Φz(n), given in Eq.(12.13), behaves as
e
−iΦz(n) → i eiθ(E)
signZ
0
(E) as n → ∞, (12.32)
which has a well defined asymptotic limit. We shall then choose ϑ according to eq(12.19) namely
ϑ = limn→∞
Φz(n) = −

θ(E) + π
2
signZ
0
(E)

, (12.33)
that provides a necessary condition for the convergence of the norm. It remains to show that eq.(12.33) is also
sufficient but this requires the knowledge of the next to leading correction to (12.31). Notice that ϑ depends on θ(E)
and the sign of Z
0
(E), a feature that is not left fixed in eq.(11.10). The norm (12.14) then becomes
||χ||2
c '
X∞
n=1
2
n
e
−2ε log n/|Z
0
(E)| = 2ζ

1 +
2ε
|Z0(E)|

< ∞, (12.34)
that is finite for all ε > 0. This result indicates that a zero of the zeta function gives a normalizable state, in agreement
with heuristic derivation proposed in the previous section, but there are some differences. First of all, the eigenvalue
E does not need to be expanded in series of ε. It is taken to be a zero of ζ from the beginning. This choice generates
28
the log x term in Eq.(12.30) and is responsible for the finiteness of the norm after the appropriate choice of the phase
(12.33), that also differs from the heuristic value (11.10). On the other hand, if ϑ does not satisfy Eq.(12.33), then
the norm of the state will diverge badly and so the zero E will be missing in the spectrum. Finally, if E is not a zero,
we expect that the state will belong generically to the continuum. Fig. 16 shows the expected spectrum of the model,
which recalls Connes’s scenario of missing spectral lines, except that in our case, one can pick up a zero at a time by
tuning ϑ.
FIG. 16: Graphical representation of the spectrum of the model. It is expected to consists of an infinite number of bands
separated by forbidden regions of width proportional to ε. The latter regions may contain a zero En if the phase ϑ is chosen
according to Eq.(12.33). Otherwise the zeros will be missing in the spectrum, that are represented by the points En−1 and
En+1.
If the RH is false there will be at least four zeros outside the critical line, say ρc = σc + iEc, ρ¯c = σc − iEc, 1 − ρc
and 1 − ρ¯c, with σc >
1
2
, Ec ∈ IR+. We shall choose the highest value of σc. The asymptotic behavior of Mz(x) will
be given by the zeros located to the right of the critical line,
Mz(x) →
x
ρc−z
(ρc − z)ζ
0(ρc)
+
x
ρ¯c−z
(¯ρc − z)ζ
0(¯ρc)
as x → ∞. (12.35)
To simplify the discussion let us choose E  Ec, which yields the approximation
Mz(x) →
2i xσc−1/2−iE
E|ζ
0(ρc)|
cos(Ec log x − φc) as x → ∞, (12.36)
where e
iφc = ζ
0
(ρc)/|ζ
0
(ρc)|. The phase Φz(n) is given by Eq.(12.13)
Φz(n) → E log n −
π
2
sign (cos(Ec log n − φc)) as n → ∞. (12.37)
Correspondingly, the norm (12.14) diverges so badly, ∝
P
n
1
n
exp(Cnσc−1/2
). . . , for any value of ϑ, that the state
will not be normalizable even using Dirac delta functions. This result occurs for all eigenenergies E. Therefore the
Hamiltonian will not admit a spectral decomposition, but this is impossible because it is a well defined self-adjoint
operator. We conclude that a zero outside the critical line does not exist which provides an argument likely to be
persuasive to physicists for the truth of the Riemann hypothesis.
XIII. THE RIEMANN INTERFEROMETER
The model considered in the previous sections looks at first glance quite difficult to simulate. We shall next show
that this model is equivalent to another one that can be implemented in the Lab. We shall call this system the
Riemann interferometer. The basic idea can be illustrated with the mapping between the quantum xp hamiltonian
and the momentum operator ˆp. Let us make the change of coordinates x = log ρ and relate the wave functions in
both coordinates, φ(x) and ψ(ρ), as follows
φ(x) = 
dρ
dx1/2
ψ(ρ) = e
x/2ψ(e
x
). (13.1)
An eigenstate of the Hamiltonian (ρ pˆρ + ˆpρ ρ)/2, with eigenvalue E, is mapped by Eq.(13.1) into an eigenstate of the
momentum operator ˆpx = −i∂x with the same eigenvalue,
ψ(ρ) = 1
ρ
1/2−iE =⇒ φ(x) = e
iEx
. (13.2)
29
This shows that the energy E can be seen as momentum. For a relativistic massless fermion, this is always the case.
The measure that defines the scalar product of the corresponding Hilbert spaces are one-to-one related
Z ∞
`
dρ ψ∗
1
(ρ)ψ2(ρ) = Z ∞
log `
dx φ∗
1
(x)φ2(x). (13.3)
The operator (ρ pˆρ+ ˆpρ ρ)/2 is self-adjoint in the interval (0, ∞) but not in the interval (1, ∞), just like ˆpx is self-adjoint
in the real line (−∞, ∞) but not in the half line (0, ∞) [23, 67]. The former case corresponds to the value ` = 0 and
the latter one to ` = 1 in Eq.(13.3). Let us now consider the Dirac Hamiltonian in the Rindler variable ρ, given in
Eq.(10.5). It becomes in the x variable
H =

−i∂x 0
0 i∂x

. (13.4)
Unlike ˆpx, this Hamiltonian is self-adjoint in the interval x ∈ (log `1, ∞). We choose for convenience `1 = 1. The
moving mirrors located at ρ = `n are now placed at the positions x = dn, with dn = log `n, so for `n =
√
n, we get
dn =
1
2
log n , (13.5)
where n are square free integers and the reflection coefficients are given by rn = µ(n)/
√
n. Fig. 17 shows the array
of mirrors satisfying Eq.(13.5). One can easily generalize this interferometer to provide a spectral realization of the
zeros of Dirichlet L-functions, by changing the reflection coefficients rn,
Lχ(s) = X∞
n=1
χ(n)
ns
−→ rn =
µ(n) χ(n)
n1/2
, (13.6)
where χ(n) is the Dirichlet character associated to the L-function. It would be interesting to replace the massless
fermions by massless bosons, say photons and study what kind of Riemann interferometer arise.
FIG. 17: Graphical representation of the array of mirrors in Minkowski space that reproduce the Riemann zeros. The phase
at the boundary ϑ has to be chosen according to Eq.(12.33) in order that E is an eigenvalue of the Hamiltonian. Recall Fig.
13. Between the mirrors the wave functions are plane waves.
XIV. DIRAC MODELS FOR A CLASS OF MODIFIED ζ AND L FUNCTIONS
Grosswald and Schnitzer proved in 1978 two very surprising theorems that we shall use below to generalize the
construction done in previous sections. Let us first consider a set on integers qn satisfying the conditions
pn ≤ qn ≤ pn+1, n = 1, . . . , ∞, (14.1)
where pn is the n
th prime number. With these numbers define the infinite product
ζ
∗
(s) = Y∞
n=1
(1 − q
−s
n
)
−1
. (14.2)
30
One then has [82]:
Theorem 1 : This function is holomorphic for σ = Re s > 1 and has the following properties:
i) ζ
∗
(s) 6= 0, for σ > 1,
ii) ζ
∗
(s) has a meromorphic extension to σ > 0,
iii) in σ > 0, ζ∗
(s) has a simple pole at s = 1 with residue r, 1/2 ≤ r ≤ 1,
iii) in σ > 0, ζ∗
(s) has the same zeros as ζ(s) with the same multiplicity.
This theorem means that the relation between prime numbers and Riemann zeros via the zeta function is less rigid
that one may have though. We shall use this freedom to associate a Hamiltonian to every series satisfying (14.1). Let
us first write the inverse of (14.2) as
1
ζ
∗(s)
=
X∞
n=1
µ
∗
(n)
ns
, µ∗
(n) = neven − nodd, (14.3)
where neven(nodd) is the number of times n can be written as the product of an even (odd) number of qi numbers in
the series (14.1). An example of a series satisfying (14.1) is
2, 4, 6, 8, 12, . . . qn = pn + 1, . . . (14.4)
for which we have
1
ζ
∗(s)
= 1 −
1
2
s
−
2
(26 · 3)s
+
2
(23 · 3)s
+
1
(28 · 3)s
−
1
2
2s
−
1
(2 · 3)s
+ . . . . (14.5)
Notice that µ
∗
(26
· 3) = −2 because 26
· 3 = 4 · 6 · 8 = 2 · 8 · 12. Obviously µ
∗
(n) = µ(n) if qn = pn, ∀n. Using
eq.(14.3) we define a massless Dirac model with reflection coefficients (recall eq.(12.10) )
rn =
µ
∗
(n)
n1/2
, n > 1 . (14.6)
Hence, by the arguments given in section XII and theorem 1, we shall find the Riemann zeros in the spectrum of the
Hamiltonian Hϑ by tuning the parameter ϑ in the limit ε → 0.
The second theorem in reference [82] is an extension of theorem 1 to Dirichlet L-functions L(s) = Q
n
(1−χ(n)n
−s
)
−1
,
where χ is a character modulo k. The series (14.1) is replaced by
pn ≤ qn ≤ pn + K, pn = qn mod k (14.7)
where K ≥ k. The modified character is defined as
L
∗
(s) = Y∞
n=1
(1 − χ(qn)q
−s
n
)
−1
, (14.8)
that can be extended to the region σ > 0, with the same zeros (and multiplicities) as L(s). In this case too, we can
construct a Dirac model with reflection coefficients (recall eq.(13.6))
rn =
χ(n)µ
∗
(n)
n1/2
, n > 1 . (14.9)
whose associated Hamiltonian Hϑ contains the zeros of L(s) by varying ϑ. Theorem 2 of [82] was mentioned by
LeClair and Mussardo in [63] as a support to their approach to the Generalized Riemann hypothesis based on random
walks and the Lemke Oliver-Soundararajan conjecture on the distribution of pairs of residues on consecutive primes
[83] (for other statistical properties of the prime numbers see [84]). It will be worth to investigate if there is a relation
between our approach and the one proposed in [62, 63].
XV. CONCLUSIONS
In this paper we have reviewed the spectral approach to the RH that started with the Berry-Keating-Connes xp
model and continued with several works aimed to provide a physical realization of the Riemann zeros. The main
31
steps in this approach are: i) spectral realization of Connes’s xp model using the Landau model of an electron in a
magnetic field and electrostatic potential, ii) construction of modified quantum xp models whose spectra reproduce,
in average, the behavior of the zeros, iii) reformulation of the x(p + 1/p) model as a relativistic theory of a massive
Dirac fermion in a region of Rindler space-time, iv) inclusion of the prime numbers into the massless Dirac equation
by means of delta function potentials acting as moving mirrors that, in the limit where they become semi transparent,
leads to a spectral realization of the zeros, v) a route for proving the Riemann Hypothesis, and vi) proposal of an
interferometer that may provide an experimental observation of the zeros of the Riemann zeta function and other
Dirichlet L-functions.
The P´olya-Hilbert (PH) conjecture was proposed as a physical explanation of the RH based on the spectral properties
of self-adjoint operators: there exists a single quantum Hamiltonian containing all the Riemann zeros in its spectrum
which are therefore real numbers. This statement can be called the global version of the PH conjecture. Instead of
this, we have found a local version according to which a Riemann zero En becomes an eigenvalue of the Hamiltonian
Hϑ provided the parameter ϑ, that characterizes the self-adjoint extension, is fine tuned to the combination θ(En) +
π
2
signZ
0
(En). In this sense the Hamiltonian provides a physical realization of ζ(
1
2 + it), and not only of the RiemannSiegel Z function. We have given arguments for a proof of the RH by contradiction: the existence of a zero off
the critical line implies that the eigenstates of Hϑ are non normalizable in the discrete or continuum sense, which
is impossible since Hϑ is a self-adjoint operator. These results are obtained in the limit where the mirrors become
transparent and assumes the convergence of some mathematical series that need to be analyzed more thoroughly.
Finally, we have proposed an interferometer made of fermions propagating in a array of mirrors that may yield an
experimental observation of the Riemann zeros in the Lab.
Acknowledgements
I am grateful for fruitful discussions and comments to Julio Andrade, Manuel Asorey, Michael Berry, Ignacio Cirac,
Charles Creffield, Jon Keating, Jos´e Ignacio Latorre, Giuseppe Mussardo, Andr´e LeClair, Miguel Angel Mart´ınDelgado, Javier Molina-Vilaplana, Javier Rodr´ıguez-Laguna, Mark Srednicki and Paul Townsend. I thanks Denis
Bernard for pointing out an error in the first version of this manuscript. I acknowledge financial support from
the grants FIS2012-33642, FIS2015-69167-C2-1-P, QUITEMAD+ S2013/ICE-2801, and grants SEV-2012-0249, and
SEV-2016-0597 of the ”Centro de Excelencia Severo Ochoa” Program.
[1] B. Riemann, ”On the number of primes less than a given magnitude”, translated by H. M. Edwards from ”Ueber die
Anzahl der Primzahlen unter einer gegebenen Gr¨osse” (1859) in reference [2].
[2] H.M. Edwards, Riemann’s Zeta Function, Academic Press, New York, 1974.
[3] E.C. Titchmarsh, The Theory of the Riemann Zeta Function, Oxford Univ. Press, Oxford, 1986.
[4] H. Davenport, Multiplicative Number Theory, Grad. Texts in Math., vol. 74, Springer-Verlag, New York, 2000.
[5] E. Bombieri, Problems of the Millennium: The Riemann Hypothesis, Clay Mathematics Institute, (2000).
[6] P. Sarnak, Problems of the Millennium: The Riemann Hypothesis, Clay Mathematics Institute, (2004).
[7] B. Conrey, ”The Riemann Hypothesis”, Notices of AMS, March, 341 (2003).
[8] G. P´olya, unpublished (c. 1914). See A. Odlyzko, Correspondence about the origins of the Hilbert - P´olya conjecture,
http://www.dtc.umn.edu/∼odlyzko/polya/index.html (1981-1982).
[9] H.L. Montgomery, ”The pair correlation of the zeta function”, Proc. Symp. Pure Math. 24,181 (1973).
[10] A.M. Odlyzko, ”Supercomputers and the Riemann zeta function”, Conf. on Supercomputing, International Supercomputing
Institute, St. Petersburg, FL, 348 (1989).
[11] O. Bohigas, M. J. Gianonni and C. Schmit, ”Characterization of chaotic quantum spectra and universality of level fluctuation”. Phys. Rev. Lett. 52, 1 (1984).
[12] M. V. Berry, “Riemann’s zeta function: a model for quantum chaos?”, in Quantum Chaos and Statistical Nuclear Physics,
edited by T. H. Seligman and H. Nishioka, Springer Lecture Notes in Physics Vol. 263 , p. 1, Springer, New York (1986).
[13] Bogomolny, E.B. and Keating, J.P.: Random matrix theory and the Riemann zeros I; three- and four-point correlations.
Nonlinearity 8, 11151131 (1995).
[14] J. P. Keating, ”Periodic orbits, spectral statistics and the Riemann zeros”, in Supersymmetry and Trace Formulae: Chaos
and Disorder, eds. I.V. Lerner, J.P. Keating & D.E Khmelnitskii (Plenum Press), 1-15 (1999).
[15] J.P. Keating and N.C. Snaith, ”Random matrix theory and ζ(1/2 + it)”, Commun. Math. Phys. 214, 57 (2000).
32
[16] P. Leboeuf, A. G. Monastra, O. Bohigas, ”The Riemannium”, Reg. Chaot. Dyn. 6, 205 (2001).
[17] D. Hejhal, ”The Selberg trace formula and the Riemann zeta function”. Duke Math. J. 43, 441 (1976).
[18] M.V. Berry, J.P. Keating, “H = xp and the Riemann zeros”, in Supersymmetry and Trace Formulae: Chaos and Disorder,
ed. J.P. Keating, D.E. Khmelnitskii and I. V. Lerner, Kluwer, 1999.
[19] M. V. Berry, J. P. Keating, “The Riemann zeros and eigenvalue asymptotics”, SIAM Review 41, 236, 1999.
[20] A. Connes, “Trace formula in noncommutative geometry and the zeros of the Riemann zeta function”, Selecta Mathematica
New Series 5 29, (1999); math.NT/9811068.
[21] B. Aneva, ”Symmetry of the Riemann operator”, Phys. Lett. B 450, 388 (1999).
[22] G. Sierra, ”The Riemann zeros and the cyclic renormalization group”, J. Stat. Mech.: Theor. Exp. (2005) P12006;
math.NT/0510572.
[23] G. Sierra, ”H = xp with interaction and the Riemann zeros”, Nucl. Phys. B 776, 327 (2007); math-ph/0702034.
[24] J. Twamley and G. J. Milburn, ”The quantum Mellin transform”, New J. Phys. 8, 328 (2006); quant-ph/0702107.
[25] G. Sierra, ”Quantum reconstruction of the Riemann zeta function”, J. Phys. A: Math. Theor. 40 (2007) 1; mathph/0711.1063.
[26] G. Sierra, ”A quantum mechanical model of the Riemann zeros”, New J. Phys. 10, 033016 (2008); arXiv:0712.0705.
[27] J. C. Lagarias, ”The Schro¨edinger operator with Morse potential on the right half line”, Communications in Number
Theory and Physics 3 (2009), 323; arXiv:0712.3238.
[28] J-F. Burnol, ”On some bound and scattering states associated with the cosine kernel”, arXiv:0801.0530.
[29] G. Sierra and P.K. Townsend, ”The Landau model and the Riemann zeros”, Phys. Rev. Lett. 101, 110201 (2008);
arXiv:0805.4079.
[30] S. Endres and F. Steiner, ”The Berry-Keating operator on L
2
(R>, dx) and on compact quantum graphs with general
self-adjoint realizations”, J. Phys. A: Math. Theor. 43, 095204 (2010); arXiv:0912.3183.
[31] G. Regniers and J. Van der Jeugt, ”The Hamiltonian H = xp and classification of osp(1|2) representations”, Workshop
Lie Theory and Its Applications in Physics VIII (Varna, 2009); arXiv:1001.1285.
[32] G. Sierra and J. Rodr´ıguez-Laguna, ”The H = xp model revisited and the Riemann zeros”. Phys. Rev. Lett. 106, 200201
(2011); arXiv:1102.5356.
[33] M. Srednicki, ”The Berry-Keating Hamiltonian and the Local Riemann Hypothesis”, J. Phys. A: Math. Theor. 44 305202
(2011); arXiv:1104.1850.
[34] M. Srednicki, ”Nonclasssical Degrees of Freedom in the Riemann Hamiltonian”, Phys. Rev. Lett. 107, 100201 (2011);
arXiv:1105.2342.
[35] G. Sierra, ”General covariant xp models and the Riemann zeros”, J. Phys. A: Math. Theor. 45 055209 (2012);
arXiv:1110.3203.
[36] M. V. Berry and J. P. Keating, ”A compact hamiltonian with the same asymptotic mean spectral density as the Riemann
zeros”, J. Phys. A: Math. Theor. 44, 285203 (2011).
[37] K. S. Gupta, E. Harikumar and A. R. de Queiroz, ”A Dirac type xp-Model and the Riemann Zeros”, Eur. Phys. Lett. 102
10006 (2013); arXiv:1205.6755.
[38] J. Molina-Vilaplana and G. Sierra, ”An xp model on AdS2 spacetime”, Nucl. Phys. B 877, 107 (2013); arXiv:1212.2436.
[39] M. C. Nucci, ”Spectral realization of the Riemann zeros by quantizing H = w(x)(p + `
2
p/p): the Lie-Noether symmetry
approach”, Journal of Physics: Conference Series 482, 012032 (2014).
[40] J. C. Andrade, “Hilbert-P´olya conjecture, zeta-functions and bosonic quantum field theories”, Int. J. Mod.Phys. A 28,
1350072 (2013); arXiv:1305.3342.
[41] J. Kuipers, Q. Hummel and K. Richter, ”Quantum graphs whose spectra mimic the zeros of the Riemann zeta function”,
Phys. Rev. Lett 112, 070406 (2014); arXiv:1307.6055.
[42] G. Sierra, ”The Riemann zeros as energy levels of a Dirac fermion in a potential built from the prime numbers in Rindler
spacetime”, J. Phys. A: Math. Theor. 47, 325204 (2014); arXiv:1404.4252.
[43] C. M. Bender, D. C. Brody, M. P. M¨uller, ”Hamiltonian for the zeros of the Riemann zeta function”, Phys. Rev. Lett.
118, 130201 (2017).
[44] J. V. Bellissard, ”Comment on ”Hamiltonian for the zeros of the Riemann zeta function””, arXiv:1704.02644.
[45] C. M. Bender, D. C. Brody, M. P. M¨uller, ”Comment on ’Comment on ”Hamiltonian for the zeros of the Riemann zeta
function”, arXiv:1705.06767.
[46] D. Schumayer, D. A. W. Hutchinson, ”Physics of the Riemann Hypothesis”, Rev. Mod. Phys. 83, 307 (2011);
arXiv:1101.3116.
[47] B. S. Pavlov and L. D- Fadeev, ”Scattering theory and authomorphic functions”, Sov. Math. 3, 522 (1975). Plenum
Publishing Corp. translation, N.Y;
[48] P. D. Lax and R.S. Phillips, Scattering Theory for Automorphic Functions, Princeton University Press (1976).
[49] R.K. Bhaduri, Avinash Khare, and J. Law, ”Phase of the Riemann zeta function and the inverted harmonic oscillator”,
Phys. Rev. E 52, 486 (1995); chao-dyn/9406006.
[50] A. LeClair, ”Interacting Bose and Fermi gases in low dimensions and the Riemann hypothesis”, Int. J. Mod. Phys. A23,
1371 (2008); arXiv:math-ph/0611043.
[51] Y.-H. He, V. Jejjala, and D. Minic, ”Eigenvalue Density, Li’s Positivity, and the Critical Strip”, arXiv:0903.4321.
[52] M.V. Berry, ”Riemann zeros in radiation patterns”, J. Phys. A: Math. Theor. 45, 302001 (2012).
[53] J. I. Latorre and G. Sierra, “Quantum Computation of Prime Number Functions”, Quant. Inf. and Comp., 14, 0577 (2014);
arXiv:1302.6245.
[54] G. Menezes, B. F. Svaiter and N. F. Svaiter, ”Riemann zeta zeros and prime number spectra in quantum field theory”,
33
Int. J. Mod. Phys. A 28, 1350128 (2013); arXiv:1303.7028.
[55] R. V. Ramos and F. V. Mendes, “Riemannian Quantum Circuit”, Phys. Lett. A 378 (2014) 1346 arXiv:1305.3759.
[56] J. G. Due˜nas and N. F. Svaiter, ”Riemann zeta zeros and zero-point energy”, Int. J. Mod. Phys. A 29, (2014);
arXiv:1311.6681.
[57] C. Feiler and W.P. Schleich, ”Entanglement and analytical continuation: an intimate relation told by the Riemann zeta
function”, New J. Phys 15, 063009 (2013).
[58] C.E. Creffield, G. Sierra, ”Finding zeros of the Riemann zeta function by periodic driving of cold atoms”, Phys. Rev. A
91, 063608 (2015); arXiv:1411.0459.
[59] G. Fran¸ca and A. LeClair. ”Transcendental equations satisfied by the individual zeros of Riemann, Dirichlet and modular
L-functions”. Comm. in Number Theory and Physics, 9, No. 1 (2015); arXiv:1502.06003.
[60] A. LeClair, ”Riemann Hypothesis and Random Walks: the Zeta case”, arXiv:1601.00914.
[61] G. Fran¸ca and A. LeClair, ”Some Riemann Hypotheses from Random Walks over Primes”, Comm. in Cont. Maths. (2017)
1750085.
[62] G. Mussardo and A. LeClair, ”Generalized Riemann Hypothesis and Stochastic Time Series”, J. Stat. Mech. 063205 (2018).
[63] A. LeClair and G. Mussardo, ”Generalized Riemann Hypothesis, Time Series and Normal Distributions”, arXiv:1809.06158.
[64] M. Abramowitz and I. A. Stegun, Handbook of mathematical functions, Dover, New York 1974. (1972).
[65] W. G. Unruh, ”Notes on black-hole evaporation”, Phys. Rev. D 14, 870 (1976).
[66] J. von Neumann. Math. Ann., 102, 49 (1929).
[67] A. Galindo and P. Pascual, ”Quantum Mechanics I”, Springer-Verlag, Berlin, 1991.
[68] W. Rindler, ”Kruskal space and the uniformly accelerated frame”, Am. J. Phys. 34, 1174 (1966).
[69] G. P´olya, ”Bemerkung uber die integraldarstellung der Riemannschen zeta-funktion”, Acta Math. 48, 305 (1926).
[70] D. A. Hejhal, ”On a result of G. P´olya concerning the Riemann ζ -function”, J. d’ Analyse Math´ematique 55, 59 (1990).
[71] M. Asorey, A. Ibort, G. Marmo, ”Global Theory of Quantum Boundary Conditions and Topology Change”, Int. J. Mod.
Phys. A20, 1001 (2005);hep-th/0403048.
[72] B. Julia, “Statistical theory of numbers, in Number Theory and Physics”, eds. J. M. Luck, P. Moussa, and M. Waldschmidt,
Springer Proceedings in Physics, Vol. 47, 276, Springer-Verlag, Berlin, 1990
[73] D. Spector, “Supersymmetry and the Moebius Inversion Function”, Commun. Math. Phys. 127 , 239 (1990).
[74] G. Mussardo, “The quantum mechanical potential for the prime numbers”; cond-mat.9712010.
[75] H. Wu and D. W. L. Sprung, “Riemann zeros and a fractal potential”, Phys. Rev. E 48, 2595 (1993).
[76] S. Blanes, F. Casas, J.A. Oteo and J. Ros ”The Magnus expansion and some of its applications”, Phys. Rep. 470, 151
(2008).
[77] P. Borwein, S. Choi, B. Rooney and A. Weirathmueller (Eds.). The Riemann Hypothesis. A Resource for the Afficionado
and Virtuoso Alike, CMS Books in Mathematics, Springer, Canada, 2008.
[78] A. M. Odlyzko, A. M. and H. J. J. te Riele, ”Disproof of the Mertens conjecture”, Journal f¨ur die reine und angewandte
Mathematik 357, 138 (1985).
[79] Nathan Ng, ”The Distribution of the Summatory Function of the M¨obius Function”, Proc. London Math. Soc. 89, 361
(2004).
[80] T. M. Apostol, Introduction to Analytic Number Theory, Springer, New-York, 1976.
[81] The expression for Res=0 F(s) corresponding to the case m = 1 contains the term −
1
2
ζ
00(z)/(ζ
0
(z))2 which was in fact
omitted in the reference [42]. Nevertheless the same results are achieved.
[82] E. Grosswald and F. J. Schnitzer, ”A class of modified ζ and L-functions, Pacific. Jour. Math. 74, 357 (1978).
[83] R.J. Lemke Oliver and K. Soundararajan, ”Unexpected biases in the distribution of consecutive primes”, Proc. Nat. Acad.
Sci. U S A. 2016; 113 (31).
[84] Sandor Kristyan, ”On the statistical distribution of prime numbers: A view from where the distribution of prime numbers
are not erratic”, AIP Conf. Proc. 1863, 560013 (2017), and ”Note on the cardinality difference between primes and twin
primes and its impact on function x/ ln(x) in prime number theorem”, AIP Conf. Proc. 1978, 470064 (2018).
——————————————————————————————–