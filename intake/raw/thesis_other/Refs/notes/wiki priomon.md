State space
Consider a Hilbert space H with an orthonormal basis of states 
|
p
⟩
{\displaystyle |p\rangle } labelled by the prime numbers p. Second quantization gives a new Hilbert space K, the bosonic Fock space on H, where states describe collections of primes - which we can call primons if we think of them as analogous to particles in quantum field theory. This Fock space has an orthonormal basis given by finite multisets of primes. In other words, to specify one of these basis elements we can list the number 
k
p
=
0
,
1
,
2
,
…
{\displaystyle k_{p}=0,1,2,\dots } of primons for each prime 
p
{\displaystyle p}:

|
k
2
,
k
3
,
k
5
,
k
7
,
k
11
,
…
,
k
p
,
…
⟩
{\displaystyle |k_{2},k_{3},k_{5},k_{7},k_{11},\ldots ,k_{p},\ldots \rangle }
where the total 
∑
p
k
p
{\displaystyle \sum _{p}k_{p}} is finite. Since any positive natural number 
n
{\displaystyle n} has a unique factorization into primes:

n
=
2
k
2
⋅
3
k
3
⋅
5
k
5
⋅
7
k
7
⋅
11
k
11
⋯
p
k
p
⋯
{\displaystyle n=2^{k_{2}}\cdot 3^{k_{3}}\cdot 5^{k_{5}}\cdot 7^{k_{7}}\cdot 11^{k_{11}}\cdots p^{k_{p}}\cdots }
we can also denote the basis elements of the Fock space as simply 
|
n
⟩
{\displaystyle |n\rangle } where 
n
=
1
,
2
,
3
,
…
.
{\displaystyle n=1,2,3,\dots .}

In short, the Fock space for primons has an orthonormal basis given by the positive natural numbers, but we think of each such number 
n
{\displaystyle n} as a collection of primons: its prime factors, counted with multiplicity.

Identifying the Hamiltonian via the Koopman operator
Given the state 
x
n
=
n
{\displaystyle x_{n}=n}, we may use the Koopman operator[6] 
Φ
{\displaystyle \Phi } to lift dynamics from the space of states to the space of observables:

Φ
∘
log
∘
x
n
=
log
∘
F
∘
x
n
=
log
∘
x
n
+
1
{\displaystyle \Phi \circ {\textbf {log}}\circ x_{n}={\textbf {log}}\circ F\circ x_{n}={\textbf {log}}\circ x_{n+1}}
where 
log
{\displaystyle {\textbf {log}}} is an algorithm for integer factorisation, analogous to the discrete logarithm, and 
F
{\displaystyle F} is the successor function. Thus, we have:

log
∘
x
n
=
⨁
k
a
k
⋅
ln
⁡
p
k
{\displaystyle {\textbf {log}}\circ x_{n}=\bigoplus _{k}a_{k}\cdot \ln p_{k}}
A precise motivation for defining the Koopman operator 
Φ
{\displaystyle \Phi } is that it represents a global linearisation of 
F
{\displaystyle F}, which views linear combinations of eigenstates as integer partitions. In fact, the reader may easily check that the successor function is not a linear function:

∀
n
∈
N
,
F
(
n
)
=
n
+
1
⟹
∀
x
,
y
∈
N
∗
,
F
(
x
+
y
)
≠
F
(
x
)
+
F
(
y
)
{\displaystyle \forall n\in \mathbb {N} ,F(n)=n+1\implies \forall x,y\in \mathbb {N} ^{*},F(x+y)\neq F(x)+F(y)}
Hence, 
Φ
{\displaystyle \Phi } is canonical.

Energies
If we take a simple quantum Hamiltonian H to have eigenvalues proportional to log p, that is,

H
|
p
⟩
=
E
p
|
p
⟩
{\displaystyle H|p\rangle =E_{p}|p\rangle }
with

E
p
=
E
log
⁡
p
{\displaystyle E_{p}=E\log p}
for some positive constant 
E
{\displaystyle E}, we are naturally led to

E
n
=
∑
p
k
p
E
p
=
E
⋅
∑
p
k
p
log
⁡
p
=
E
log
⁡
n
{\displaystyle E_{n}=\sum _{p}k_{p}E_{p}=E\cdot \sum _{p}k_{p}\log p=E\log n}
Statistics of the phase-space dimension
Let's suppose we would like to know the average time, suitably-normalised, that the Riemann gas spends in a particular subspace. How might this frequency be related to the dimension of this subspace?

If we characterize distinct linear subspaces as Erdős-Kac data which have the form of sparse binary vectors, using the Erdős-Kac theorem we may actually demonstrate that this frequency depends upon nothing more than the dimension of the subspace. In fact, if 
ω
(
n
)
{\displaystyle \omega (n)} counts the number of unique prime divisors of 
n
∈
N
{\displaystyle n\in \mathbb {N} } then the Erdős-Kac law tells us that for large 
n
{\displaystyle n}:

ω
(
n
)
−
ln
⁡
ln
⁡
n
ln
⁡
ln
⁡
n
∼
N
(
0
,
1
)
{\displaystyle {\frac {\omega (n)-\ln \ln n}{\sqrt {\ln \ln n}}}\sim {\mathcal {N}}(0,1)}
has the standard normal distribution.

What is even more remarkable is that although the Erdős-Kac theorem has the form of a statistical observation, it could not have been discovered using statistical methods.[7] Indeed, for 
X
∼
U
(
[
1
,
N
]
)
{\displaystyle X\sim U([1,N])} the normal order of 
ω
(
X
)
{\displaystyle \omega (X)} only begins to emerge for 
N
≥
10
100
{\displaystyle N\geq 10^{100}}.

Statistical mechanics
The partition function Z of the primon gas is given by the Riemann zeta function:

Z
(
T
)
:=
∑
n
=
1
∞
exp
⁡
(
−
E
n
k
B
T
)
=
∑
n
=
1
∞
exp
⁡
(
−
E
log
⁡
n
k
B
T
)
=
∑
n
=
1
∞
1
n
s
=
ζ
(
s
)
{\displaystyle Z(T):=\sum _{n=1}^{\infty }\exp \left({\frac {-E_{n}}{k_{\text{B}}T}}\right)=\sum _{n=1}^{\infty }\exp \left({\frac {-E\log n}{k_{\text{B}}T}}\right)=\sum _{n=1}^{\infty }{\frac {1}{n^{s}}}=\zeta (s)}
with s = E/kBT where kB is the Boltzmann constant and T is the absolute temperature.

The divergence of the zeta function at s = 1 corresponds to the divergence of the partition function at a Hagedorn temperature of TH = E/kB.

Supersymmetric model
The above second-quantized model takes the particles to be bosons. If the particles are taken to be fermions, then the Pauli exclusion principle prohibits multi-particle states which include squares of primes. By the spin–statistics theorem, field states with an even number of particles are bosons, while those with an odd number of particles are fermions. The fermion operator (−1)F has a very concrete realization in this model as the Möbius function 
μ
(
n
)
{\displaystyle \mu (n)}, in that the Möbius function is positive for bosons, negative for fermions, and zero on exclusion-principle-prohibited states.

More complex models
The connections between number theory and quantum field theory can be somewhat further extended into connections between topological field theory and K-theory, where, corresponding to the example above, the spectrum of a ring takes the role of the spectrum of energy eigenvalues, the prime ideals take the role of the prime numbers, the group representations take the role of integers, group characters taking the place the Dirichlet characters, and so on.
