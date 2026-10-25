Lee–Yang theorem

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
In statistical mechanics, the Lee–Yang theorem states that if partition functions of certain models in statistical field theory with ferromagnetic interactions are considered as functions of an external field, then all zeros are purely imaginary (or on the unit circle after a change of variable). The first version was proved for the Ising model by T. D. Lee and C. N. Yang (1952) (Lee & Yang 1952). Their result was later extended to more general models by several people. Asano in 1970 extended the Lee–Yang theorem to the Heisenberg model and provided a simpler proof using Asano contractions. Simon & Griffiths (1973) extended the Lee–Yang theorem to certain continuous probability distributions by approximating them by a superposition of Ising models. Newman (1974) gave a general theorem stating roughly that the Lee–Yang theorem holds for a ferromagnetic interaction provided it holds for zero interaction. Lieb & Sokal (1981) generalized Newman's result from measures on R to measures on higher-dimensional Euclidean space.

There has been some speculation about a relationship between the Lee–Yang theorem and the Riemann hypothesis about the Riemann zeta function; see (Knauf 1999).

Statement
Preliminaries
Along the formalization in Newman (1974) the Hamiltonian is given by

H
=
−
∑
J
j
k
S
j
S
k
−
∑
z
j
S
j
{\displaystyle H=-\sum J_{jk}S_{j}S_{k}-\sum z_{j}S_{j}}
where Sj's are spin variables, zj external field. The system is said to be ferromagnetic if all the coefficients in the interaction term Jjk are non-negative reals.

The partition function is given by

Z
=
∫
e
−
H
d
μ
1
(
S
1
)
⋯
d
μ
N
(
S
N
)
{\displaystyle Z=\int e^{-H}d\mu _{1}(S_{1})\cdots d\mu _{N}(S_{N})}
where each dμj is an even measure on the reals R decreasing at infinity so fast that all Gaussian functions are integrable, i.e.

∫
e
b
S
2
d
|
μ
j
(
S
)
|
<
∞
,
∀
b
∈
R
.
{\displaystyle \int e^{bS^{2}}d|\mu _{j}(S)|<\infty ,\,\forall b\in \mathbb {R} .}
A rapidly decreasing measure on the reals is said to have the Lee-Yang property if all zeros of its Fourier transform are real as the following.

∫
e
h
S
d
μ
j
(
S
)
≠
0
,
∀
h
∈
H
+
:=
{
z
∈
C
∣
ℜ
(
z
)
>
0
}
{\displaystyle \int e^{hS}d\mu _{j}(S)\neq 0,\,\forall h\in \mathbb {H} _{+}:=\{z\in \mathbb {C} \mid \Re (z)>0\}}
Theorem
The Lee–Yang theorem states that if the Hamiltonian is ferromagnetic and all the measures dμj have the Lee-Yang property, and all the numbers zj have positive real part, then the partition function is non-zero.

Z
(
{
z
j
}
)
≠
0
,
∀
z
j
∈
H
+
{\displaystyle Z(\{z_{j}\})\neq 0,\,\forall z_{j}\in \mathbb {H} _{+}}
In particular if all the numbers zj are equal to some number z, then all zeros of the partition function (considered as a function of z) are imaginary.

In the original Ising model case considered by Lee and Yang, the measures all have support on the 2 point set −1, 1, so the partition function can be considered a function of the variable ρ = eπz. With this change of variable the Lee–Yang theorem says that all zeros ρ lie on the unit circle.

