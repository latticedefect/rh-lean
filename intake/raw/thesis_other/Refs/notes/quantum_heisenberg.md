Quantum Heisenberg model

Article
Talk
Read
Edit
View history

Tools
Appearance hide
Text

Small

Standard

Large
Width

Standard

Wide
Color (beta)

Automatic

Light

Dark
From Wikipedia, the free encyclopedia
(Redirected from Heisenberg model (quantum))
The quantum Heisenberg model, developed by Werner Heisenberg, is a statistical mechanical model used in the study of critical points and phase transitions of magnetic systems, in which the spins of the magnetic systems are treated quantum mechanically. It is related to the prototypical Ising model, where at each site of a lattice, a spin 
σ
i
∈
{
±
1
}
{\displaystyle \sigma _{i}\in \{\pm 1\}} represents a microscopic magnetic dipole to which the magnetic moment is either up or down. Except the coupling between magnetic dipole moments, there is also a multipolar version of Heisenberg model called the multipolar exchange interaction.

Overview
For quantum mechanical reasons (see exchange interaction or Magnetism § Quantum-mechanical origin of magnetism), the dominant coupling between two dipoles may cause nearest-neighbors to have lowest energy when they are aligned. Under this assumption (so that magnetic interactions only occur between adjacent dipoles) and on a 1-dimensional periodic lattice, the Hamiltonian can be written in the form

H
^
=
−
J
∑
j
=
1
N
σ
j
σ
j
+
1
−
h
∑
j
=
1
N
σ
j
{\displaystyle {\hat {H}}=-J\sum _{j=1}^{N}\sigma _{j}\sigma _{j+1}-h\sum _{j=1}^{N}\sigma _{j}},
where 
J
{\displaystyle J} is the coupling constant and dipoles are represented by classical vectors (or "spins") σj, subject to the periodic boundary condition 
σ
N
+
1
=
σ
1
{\displaystyle \sigma _{N+1}=\sigma _{1}}. The Heisenberg model is a more realistic model in that it treats the spins quantum-mechanically, by replacing the spin by a quantum operator acting upon the tensor product 
(
C
2
)
⊗
N
{\displaystyle (\mathbb {C} ^{2})^{\otimes N}}, of dimension 
2
N
{\displaystyle 2^{N}}. To define it, recall the Pauli spin-1/2 matrices

σ
x
=
(
0
1
1
0
)
{\displaystyle \sigma ^{x}={\begin{pmatrix}0&1\\1&0\end{pmatrix}}},
σ
y
=
(
0
−
i
i
0
)
{\displaystyle \sigma ^{y}={\begin{pmatrix}0&-i\\i&0\end{pmatrix}}},
σ
z
=
(
1
0
0
−
1
)
{\displaystyle \sigma ^{z}={\begin{pmatrix}1&0\\0&-1\end{pmatrix}}},
and for 
1
≤
j
≤
N
{\displaystyle 1\leq j\leq N} and 
a
∈
{
x
,
y
,
z
}
{\displaystyle a\in \{x,y,z\}} denote 
σ
j
a
=
I
⊗
j
−
1
⊗
σ
a
⊗
I
⊗
N
−
j
{\displaystyle \sigma _{j}^{a}=I^{\otimes j-1}\otimes \sigma ^{a}\otimes I^{\otimes N-j}}, where 
I
{\displaystyle I} is the 
2
×
2
{\displaystyle 2\times 2} identity matrix. Given a choice of real-valued coupling constants 
J
x
,
J
y
,
{\displaystyle J_{x},J_{y},} and 
J
z
{\displaystyle J_{z}}, the Hamiltonian is given by

H
^
=
−
1
2
∑
j
=
1
N
(
J
x
σ
j
x
σ
j
+
1
x
+
J
y
σ
j
y
σ
j
+
1
y
+
J
z
σ
j
z
σ
j
+
1
z
+
h
σ
j
z
)
{\displaystyle {\hat {H}}=-{\frac {1}{2}}\sum _{j=1}^{N}(J_{x}\sigma _{j}^{x}\sigma _{j+1}^{x}+J_{y}\sigma _{j}^{y}\sigma _{j+1}^{y}+J_{z}\sigma _{j}^{z}\sigma _{j+1}^{z}+h\sigma _{j}^{z})}
where the 
h
{\displaystyle h} on the right-hand side indicates the external magnetic field, with periodic boundary conditions. The objective is to determine the spectrum of the Hamiltonian, from which the partition function can be calculated and the thermodynamics of the system can be studied.

It is common to name the model depending on the values of 
J
x
{\displaystyle J_{x}}, 
J
y
{\displaystyle J_{y}} and 
J
z
{\displaystyle J_{z}}: if 
J
x
≠
J
y
≠
J
z
{\displaystyle J_{x}\neq J_{y}\neq J_{z}}, the model is called the Heisenberg XYZ model; in the case of 
J
=
J
x
=
J
y
≠
J
z
=
Δ
{\displaystyle J=J_{x}=J_{y}\neq J_{z}=\Delta }, it is the Heisenberg XXZ model; if 
J
x
=
J
y
=
J
z
=
J
{\displaystyle J_{x}=J_{y}=J_{z}=J}, it is the Heisenberg XXX model. The spin 1/2 Heisenberg model in one dimension may be solved exactly using the Bethe ansatz.[1] In the algebraic formulation, these are related to particular quantum affine algebras and elliptic quantum groups in the XXZ and XYZ cases respectively.[2] Other approaches do so without Bethe ansatz.[3]

XXX model
The physics of the Heisenberg XXX model strongly depends on the sign of the coupling constant 
J
{\displaystyle J} and the dimension of the space. For positive 
J
{\displaystyle J} the ground state is always ferromagnetic. At negative 
J
{\displaystyle J} the ground state is antiferromagnetic in two and three dimensions.[4] In one dimension the nature of correlations in the antiferromagnetic Heisenberg model depends on the spin of the magnetic dipoles. If the spin is integer then only short-range order is present. A system of half-integer spins exhibits quasi-long range order.

A simplified version of Heisenberg model is the one-dimensional Ising model, where the transverse magnetic field is in the x-direction, and the interaction is only in the z-direction:

H
^
=
−
J
∑
j
=
1
N
σ
j
z
σ
j
+
1
z
−
g
J
∑
j
=
1
N
σ
j
x
{\displaystyle {\hat {H}}=-J\sum _{j=1}^{N}\sigma _{j}^{z}\sigma _{j+1}^{z}-gJ\sum _{j=1}^{N}\sigma _{j}^{x}}.
At small g and large g, the ground state degeneracy is different, which implies that there must be a quantum phase transition in between. It can be solved exactly for the critical point using the duality analysis.[5] The duality transition of the Pauli matrices is 
σ
i
z
=
∏
j
≤
i
S
j
x
{\textstyle \sigma _{i}^{z}=\prod _{j\leq i}S_{j}^{x}} and 
σ
i
x
=
S
i
z
S
i
+
1
z
{\displaystyle \sigma _{i}^{x}=S_{i}^{z}S_{i+1}^{z}}, where 
S
x
{\displaystyle S^{x}} and 
S
z
{\displaystyle S^{z}} are also Pauli matrices which obey the Pauli matrix algebra. Under periodic boundary conditions, the transformed Hamiltonian can be shown is of a very similar form:

H
^
=
−
g
J
∑
j
=
1
N
S
j
z
S
j
+
1
z
−
J
∑
j
=
1
N
S
j
x
{\displaystyle {\hat {H}}=-gJ\sum _{j=1}^{N}S_{j}^{z}S_{j+1}^{z}-J\sum _{j=1}^{N}S_{j}^{x}}
but for the 
g
{\displaystyle g} attached to the spin interaction term. Assuming that there's only one critical point, we can conclude that the phase transition happens at 
g
=
1
{\displaystyle g=1}.

Solution by Bethe ansatz
Main article: Bethe ansatz
The Bethe ansatz is regarded as the pioneering method that founded the field of quantum integrable systems. The mathematical techniques developed by Hans Bethe in this context were later widely applied to solve many other low-dimensional quantum many-body models. For researchers in condensed matter physics, his paper marked a watershed moment—representing the transition from ″approximate theories″ (such as mean-field theory) to ″exact solutions.″

This breakthrough eventually led Nobel laureate Chen-Ning Yang and his brother Chen-Ping Yang to carry out important rigorous work on the one-dimensional Heisenberg model and its extension, the XXZ model. Their results were published in the Physical Review, the journal of the American Physical Society. This series of highly influential papers, published in 1966, is collectively known as the Yang brothers' classic work on quantum spin chains.

First paper: Proof of the validity of the Bethe hypothesis.[6] This work rigorously demonstrated that, for finite-length anisotropic Heisenberg chains (the XXZ model), the wavefunctions obtained from Bethe's ansatz are indeed eigenstates of the Hamiltonian. It provided an essential mathematical completion and formalization of Bethe's original work.
Second paper: Ground-state energy properties.[7] In the thermodynamic limit of an infinite chain, they calculated the ground-state energy and analyzed its analytic properties.
Third paper: Applications and excited states.[8] This study explored physical applications of the model, including magnetization curves and magnetic susceptibility.
XXX1/2 model
Following the approach of Ludwig Faddeev (1996), the spectrum of the Hamiltonian for the XXX model
H
=
1
4
∑
α
,
n
(
σ
n
α
σ
n
+
1
α
−
1
)
{\displaystyle H={\frac {1}{4}}\sum _{\alpha ,n}(\sigma _{n}^{\alpha }\sigma _{n+1}^{\alpha }-1)}can be determined by the Bethe ansatz. In this context, for an appropriately defined family of operators 
B
(
λ
)
{\displaystyle B(\lambda )} dependent on a spectral parameter 
λ
∈
C
{\displaystyle \lambda \in \mathbb {C} } acting on the total Hilbert space 
H
=
⨂
n
=
1
N
h
n
{\displaystyle {\mathcal {H}}=\bigotimes _{n=1}^{N}h_{n}} with each 
h
n
≅
C
2
{\displaystyle h_{n}\cong \mathbb {C} ^{2}}, a Bethe vector is a vector of the form
Φ
(
λ
1
,
⋯
,
λ
m
)
=
B
(
λ
1
)
⋯
B
(
λ
m
)
v
0
{\displaystyle \Phi (\lambda _{1},\cdots ,\lambda _{m})=B(\lambda _{1})\cdots B(\lambda _{m})v_{0}}where 
v
0
=
⨂
n
=
1
N
|
↑
⟩
{\displaystyle v_{0}=\bigotimes _{n=1}^{N}|\uparrow \,\rangle }. If the 
λ
k
{\displaystyle \lambda _{k}} satisfy the Bethe equation
(
λ
k
+
i
/
2
λ
k
−
i
/
2
)
N
=
∏
j
≠
k
λ
k
−
λ
j
+
i
λ
k
−
λ
j
−
i
,
{\displaystyle \left({\frac {\lambda _{k}+i/2}{\lambda _{k}-i/2}}\right)^{N}=\prod _{j\neq k}{\frac {\lambda _{k}-\lambda _{j}+i}{\lambda _{k}-\lambda _{j}-i}},}then the Bethe vector is an eigenvector of 
H
{\displaystyle H} with eigenvalue 
−
∑
k
1
2
1
λ
k
2
+
1
/
4
{\displaystyle -\sum _{k}{\frac {1}{2}}{\frac {1}{\lambda _{k}^{2}+1/4}}}.

The family 
B
(
λ
)
{\displaystyle B(\lambda )} as well as three other families come from a transfer matrix 
T
(
λ
)
{\displaystyle T(\lambda )} (in turn defined using a Lax matrix), which acts on 
H
{\displaystyle {\mathcal {H}}} along with an auxiliary space 
h
a
≅
C
2
{\displaystyle h_{a}\cong \mathbb {C} ^{2}}, and can be written as a 
2
×
2
{\displaystyle 2\times 2} block matrix with entries in 
E
n
d
(
H
)
{\displaystyle \mathrm {End} ({\mathcal {H}})},
T
(
λ
)
=
(
A
(
λ
)
B
(
λ
)
C
(
λ
)
D
(
λ
)
)
,
{\displaystyle T(\lambda )={\begin{pmatrix}A(\lambda )&B(\lambda )\\C(\lambda )&D(\lambda )\end{pmatrix}},}which satisfies fundamental commutation relations (FCRs) similar in form to the Yang–Baxter equation used to derive the Bethe equations. The FCRs also show there is a large commuting subalgebra given by the generating function 
F
(
λ
)
=
t
r
a
(
T
(
λ
)
)
=
A
(
λ
)
+
D
(
λ
)
{\displaystyle F(\lambda )=\mathrm {tr} _{a}(T(\lambda ))=A(\lambda )+D(\lambda )}, as 
[
F
(
λ
)
,
F
(
μ
)
]
=
0
{\displaystyle [F(\lambda ),F(\mu )]=0}, so when 
F
(
λ
)
{\displaystyle F(\lambda )} is written as a polynomial in 
λ
{\displaystyle \lambda }, the coefficients all commute, spanning a commutative subalgebra which 
H
{\displaystyle H} is an element of. The Bethe vectors are in fact simultaneous eigenvectors for the whole subalgebra.

XXXs model
For higher spins, say spin 
s
{\displaystyle s}, replace 
σ
α
{\displaystyle \sigma ^{\alpha }} with 
S
α
{\displaystyle S^{\alpha }} coming from the Lie algebra representation of the Lie algebra 
s
l
(
2
,
C
)
{\displaystyle {\mathfrak {sl}}(2,\mathbb {C} )}, of dimension 
2
s
+
1
{\displaystyle 2s+1}. The XXXs Hamiltonian
H
=
∑
α
,
n
(
S
n
α
S
n
+
1
α
−
(
S
n
α
S
n
+
1
α
)
2
)
{\displaystyle H=\sum _{\alpha ,n}(S_{n}^{\alpha }S_{n+1}^{\alpha }-(S_{n}^{\alpha }S_{n+1}^{\alpha })^{2})}is solvable by Bethe ansatz with Bethe equations
(
λ
k
+
i
s
λ
k
−
i
s
)
N
=
∏
j
≠
k
λ
k
−
λ
j
+
i
λ
k
−
λ
j
−
i
.
{\displaystyle \left({\frac {\lambda _{k}+is}{\lambda _{k}-is}}\right)^{N}=\prod _{j\neq k}{\frac {\lambda _{k}-\lambda _{j}+i}{\lambda _{k}-\lambda _{j}-i}}.}

XXZs model
For spin 
s
{\displaystyle s} and a parameter 
γ
{\displaystyle \gamma } for the deformation from the XXX model, the BAE (Bethe ansatz equation) is
(
sinh
⁡
(
λ
k
+
i
s
γ
)
sinh
⁡
(
λ
k
−
i
s
γ
)
)
N
=
∏
j
≠
k
sinh
⁡
(
λ
k
−
λ
j
+
i
γ
)
sinh
⁡
(
λ
k
−
λ
j
−
i
γ
)
.
{\displaystyle \left({\frac {\sinh(\lambda _{k}+is\gamma )}{\sinh(\lambda _{k}-is\gamma )}}\right)^{N}=\prod _{j\neq k}{\frac {\sinh(\lambda _{k}-\lambda _{j}+i\gamma )}{\sinh(\lambda _{k}-\lambda _{j}-i\gamma )}}.}Notably, for 
s
=
1
2
{\displaystyle s={\frac {1}{2}}} these are precisely the BAEs for the six-vertex model, after identifying 
γ
=
2
η
{\displaystyle \gamma =2\eta }, where 
η
{\displaystyle \eta } is the anisotropy parameter of the six-vertex model.[9][10] This was originally thought to be coincidental until Baxter showed the XXZ Hamiltonian was contained in the algebra generated by the transfer matrix 
T
(
ν
)
{\displaystyle T(\nu )},[11] given exactly by
H
X
X
Z
1
/
2
=
−
i
sin
⁡
2
η
d
d
ν
log
⁡
T
(
ν
)
|
ν
=
−
i
η
−
1
2
cos
⁡
2
η
1
⊗
N
.
{\displaystyle H_{XXZ_{1/2}}=-i\sin 2\eta {\frac {d}{d\nu }}\log T(\nu ){\Big |}_{\nu =-i\eta }-{\frac {1}{2}}\cos 2\eta 1^{\otimes N}.}

Lieb-Schultz-Mattis theorem
The Lieb-Schultz-Mattis (LSM) theorem[12] demonstrates that in a one-dimensional antiferromagnetic Heisenberg model with half-integer spins, under translational symmetry and spin rotational symmetry, there must exist an excited state. This excited state has the same magnetization as the ground state but differs in crystal momentum by 
π
{\displaystyle \pi }, and in the thermodynamic limit it becomes degenerate with the ground-state energy. In other words, the energy spectrum of a one-dimensional Heisenberg model with half-integer spins is gapless. The LSM theorem was later generalized by the Japanese physicist Masaki Oshikawa, extending its applicability from the original one-dimensional half-integer spin chains to systems of higher dimensions[13].

Haldane conjecture
According to the LSM theorem, the ground state of the one-dimensional antiferromagnetic Heisenberg model with half-integer spins (
S
=
1
/
2
,
3
/
2
,
5
/
2
{\displaystyle S=1/2,3/2,5/2},...) has no spin gap. However, the one-dimensional antiferromagnetic Heisenberg model with integer spins (
S
=
1
,
2
,
3
{\displaystyle S=1,2,3},...) does not fall within the framework of the LSM theorem and may therefore exhibit fundamentally different properties. Duncan Haldane proposed that the ground state of the integer-spin antiferromagnetic Heisenberg chain possesses a spin gap, a prediction later known as the Haldane conjecture, with the gap itself referred to as the Haldane gap.

The Haldane conjecture has been extensively verified, both through numerical calculations and experimental measurements of the spin gap in materials with integer-spin chains. This further inspired physicists to investigate the origin of the gap and its relation to topological properties, marking a milestone in the understanding of topological phases and topological phase transitions in matter. For his ″theoretical discoveries of topological phase transitions and topological phases of matter,″ Duncan Haldane shared the 2016 Nobel Prize in Physics with J. Michael Kosterlitz and David Thouless.

Applications
Another important object is entanglement entropy. One way to describe it is to subdivide the unique ground state into a block (several sequential spins) and the environment (the rest of the ground state). The entropy of the block can be considered as entanglement entropy. At zero temperature in the critical region (thermodynamic limit) it scales logarithmically with the size of the block. As the temperature increases the logarithmic dependence changes into a linear function.[14] For large temperatures linear dependence follows from the second law of thermodynamics.
The Heisenberg model provides an important and tractable theoretical example for applying density matrix renormalisation.
The six-vertex model can be solved using the algebraic Bethe ansatz for the Heisenberg spin chain (Baxter 1982).
The half-filled Hubbard model in the limit of strong repulsive interactions can be mapped onto a Heisenberg model with 
J
<
0
{\displaystyle J<0} representing the strength of the superexchange interaction.
Limits of the model as the lattice spacing is sent to zero (and various limits are taken for variables appearing in the theory) describes integrable field theories, both non-relativistic such as the nonlinear Schrödinger equation, and relativistic, such as the 
S
2
{\displaystyle S^{2}} sigma model, the 
S
3
{\displaystyle S^{3}} sigma model (which is also a principal chiral model) and the sine-Gordon model.
Calculating certain correlation functions in the planar or large 
N
{\displaystyle N} limit of N = 4 supersymmetric Yang–Mills theory[15]
Extended symmetry
The integrability is underpinned by the existence of large symmetry algebras for the different models. For the XXX case this is the Yangian 
Y
(
s
l
2
)
{\displaystyle Y({\mathfrak {sl}}_{2})}, while in the XXZ case this is the quantum group 
s
l
^
q
(
2
)
{\displaystyle {\widehat {\mathfrak {sl}}}_{q}(2)}, the q-deformation of the affine Lie algebra of 
s
l
^
2
{\displaystyle {\widehat {\mathfrak {sl}}}_{2}}, as explained in the notes by Faddeev (1996).

These appear through the transfer matrix, and the condition that the Bethe vectors are generated from a state 
Ω
{\displaystyle \Omega } satisfying 
C
(
λ
)
⋅
Ω
=
0
{\displaystyle C(\lambda )\cdot \Omega =0} corresponds to the solutions being part of a highest-weight representation of the extended symmetry algebras.

