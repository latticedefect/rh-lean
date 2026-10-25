Physical realization for Riemann zeros from black hole physics
Pulak Ranjan Giri
pulakranjan.giri@saha.ac.in
Theory Division, Saha Institute of Nuclear Physics, 1/AF Bidhannagar, Calcutta 700064, IndiaDepartment of Physics and Astronomy, McMaster University, Hamilton, Ontario, Canada L8S 4M1
Abstract
According to a conjecture attributed to Polya and Hilbert, there is a self-adjoint operator whose eigenvalues are the the nontrivial zeros of the Riemann zeta function. We show that the near-horizon dynamics of a massive scalar field in the Schwarzscild black hole spacetime, under a reasonable boundary condition, gives rise to normal mode frequencies that coincide with the nontrivial Riemann zeros. In achieving this result, we exploit the Bekenstein conjecture of black hole area quantization, and argue that it is responsible for the breaking of the continuous scale symmetry of the near horizon dynamics into a discrete one.

pacs: 03.65.Ge, 02.10.De, 04.70.-s, 04.70.Dy
I. Introduction.— The Riemann zeta function is of great importance in number theory, and is of interest to physicists because of its connection to quantum chaos and random matrix theory bogo; berry; snaith. Starting with the Dirichlet series

ζ
​
(
s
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
,
(1)
which converges for 
ℛ
​
e
​
s
>
1
, Riemann riemann analytically continued it over the whole complex plane by defining an appropriate contour integral that reduced to Eq.(1) for 
ℛ
​
e
​
s
>
1
. Writing 
s
=
(
s
1
+
i
​
s
2
)
, the only pole is on the real axis at 
s
1
=
1
, and the “trivial zeros” are on the real axis at negative even integer values of 
s
1
. According to Riemann hypothesis, the only other zeros of 
ζ
​
(
s
)
, infinite in number, lie in complex conjugate pairs on the line 
s
1
=
1
/
2
 in the complex 
s
-plane. This has been numerically tested over extensive samples by Odlyzko od, but has not been proven mathematically hardy. According to a conjecture attributed to Polya and Hilbert, these zeros on the upper half of the complex plane may be the real eigenvalues of a self-adjoint operator in quantum mechanics. Previous work on this topic are due to, amongst others, Hua Wu and Sprung sprung, Berry and Keating berry, Connes  connes, and Sierra and Townsend sierra.

The purpose of this paper is to suggest such an example from black-hole (BH) physics. Specifically, we consider the Klein-Gordon spectrum of a massive scalar field just outside the horizon of a Schwarzschild BH hooft. It is well known that the near-horizon dynamics of the scalar field is described by a scale-invariant inverse-square potential with a coupling strength that is a function of the eigenvalues of the scalar field gupta. This is quite different from a nonrelativistic self-adjoint operator with a constant coupling. The scale invariance is broken by other terms in the Hamiltonian at larger distances from the horizon. The correspondance of the eigenvalues of the scalar field with the Riemann zeros depends crucially on the assumption of scale invariance with energy-dependent coupling, and therefore refers to only a subset of the deeply bound eigenvalues that come from the near-horizon dynamics. There are two other important ingredients in obtaining the desired result. The inverse square potential is cut off by a brick-wall as introduced by ’t Hooft hooft very near the horizon, but we demand that the final spectrum should not depend explicitly on the brick-wall radius. Lastly, we make the crucial assumption that the area of the BH is quantized in units of the Planck length squared. In order to preserve this quantisation under a scale transformation in D-spatial dimensions 
(
D
≥
1
)
, the continuous scale symmetry breaks into a discrete one. In section II we analyze the massive scalar field equation in Schwarzschild black hole spacetime. In section III the near-horizon approximation is made that gives a scale invariant Hamiltonian. The normal modes which have been found are identified with the nontrivial Riemann zeros of the zeta function. Finally we conclude in section IV with a discussion.

II. Scalar field in Schwarzschild black hole spaceime.— As mentioned in the introduction, we go beyond the non-relativistic self-adjoint operator to obtain our desired result. We begin our discussion with Schwarzschild black hole, which is a 
(
D
+
1
)
-dimensional spacetime obtained from the vacuum Einstein Equation. For simplicity we consider a 
(
3
+
1
)
-dimensional spacetime defined by the metric

d
​
s
2
=
−
N
​
d
​
t
2
+
N
−
1
​
d
​
r
2
+
r
2
​
d
​
Ω
2
.
(2)
where

N
=
1
−
2
​
M
r
,
(3)
M
 is the mass of the black hole and 
d
​
Ω
2
 is the metric over 
S
2
. The dynamics of a massive scalar field of mass 
m
S
 in this black hole spacetime is given by the Klein Gordon equation

1
−
g
​
∂
μ
(
−
g
​
g
μ
​
ν
​
∂
ν
Ψ
)
=
m
S
2
​
Ψ
.
(4)
Unlike the BTZ black hole banados; giri2, this field equation is hard to solve exactly. However in order to get an idea of the normal modes for the scalar field, a careful look is needed for the corresponding near-horizon approximation of the eigenvalue equation. Because of spherical symmetry, we can write the 
l
-th partial wave-function for the normal mode 
ω
 as

Ψ
​
(
r
,
θ
,
ϕ
;
t
)
=
1
r
−
r
+
​
ℱ
ω
(
l
)
​
(
r
)
​
e
−
i
​
ω
l
​
t
​
Y
l
​
m
​
(
θ
,
ϕ
)
.
(5)
In the above, 
r
+
=
2
​
M
 is the radius of the horizon, and 
ω
l
 the eigenenergies of the scalar field. Substituting the ansatz in (4) the radial eigenvalue equation is obtained to be

H
B
​
H
​
1
r
−
r
+
​
ℱ
ω
(
l
)
​
(
r
)
=
0
.
(6)
The operator 
H
B
​
H
 in explicit form is written as

H
B
​
H
=
r
2
​
N
​
d
d
​
r
​
(
r
2
​
N
​
d
d
​
r
)
(7)
+
(
ω
l
2
​
r
4
−
m
S
2
​
r
4
​
N
−
l
​
(
l
+
1
)
​
r
2
​
N
)
.
Henceforth we consider only the 
l
=
0
 eigenstates that are non-degenerate, and are relevant for our purpose. For simplicity, the 
l
=
0
 quantum number is supressed from now on. Since (6) cannot be solved exactly, we proceed to obtain some information from the near-horizon approximation. In the spirit of ’t Hooft hooft, to avoid divergences in free energy at the horizon, we apply a “brick wall” boundary condition that forces the scalar field to go to zero at the radius 
r
=
r
+
+
r
H
 where 
r
+
+
r
H
 is slightly larger than the horizon radius 
r
+
=
2
​
M
. Our final result is independent of 
r
H
.

III. Near-horizon dynamics.— In this section we consider near-horizon dynamics of a scalar field in Schwarzschild black hole spacetime. In terms of the near-horizon coordinate 
z
=
(
r
−
r
+
)
, the radial equation in the near-horizon limit is given by

H
~
B
​
H
​
ℱ
~
ω
​
(
z
)
=
0
,
(8)
where

H
~
B
​
H
=
d
2
d
​
z
2
+
(
1
4
+
4
​
M
2
​
ω
2
)
​
1
z
2
.
(9)
Terms of 
𝒪
​
(
1
/
z
)
 or lower have been neglected in this limit. In general the operator like (9) occurs in many branches of non-relativistic physics also, but the crucial difference is the presence of the scalar field frequency 
ω
 as the coefficient of inverse square term. This will in fact help us achieve our goal. In order to show the relevance of (9) to the Riemann zeros, let us now calculate quantum mechanical spectrum of (8). There are two independent short-distance solutions of the form

ℱ
~
ω
I
​
(
z
)
=
z
1
/
2
−
i
​
E
,
ℱ
~
ω
I
​
I
​
(
z
)
=
z
1
/
2
+
i
​
E
,
(10)
where

ℱ
~
ω
​
(
z
)
∼
L
​
i
​
m
z
→
0
​
ℱ
ω
​
(
z
)
,
(11)
and

E
=
2
​
M
​
ω
.
(12)
The most general short-distance solution is a linear sum of both,

ℱ
~
ω
​
(
z
)
=
A
1
​
ℱ
~
ω
I
​
(
z
)
+
A
2
​
ℱ
~
ω
I
​
I
​
(
z
)
,
(13)
where 
A
1
 and 
A
2
 are constants. Note, however, that 
H
~
B
​
H
 given by Eq.(9) is a scale invariant operator and in general it does not have any bound state solutions in the interval 
z
∈
[
0
,
∞
]
 because the solutions are not normalizable on the half line. However the asymptotic behavior of the radial equation (6) will make 
ℱ
ω
​
(
z
)
 normalizable at large distance. Restricting the dynamics in a finite interval may therefore give rise to bound state solutions. In the interval 
z
∈
[
r
H
,
L
]
 the operator (9) will be symmetric in a domain 
D
​
(
H
~
B
​
H
)
 if it satisfies the condition

∫
r
H
L
ψ
​
(
z
)
∗
​
H
~
B
​
H
​
ϕ
​
(
z
)
​
𝑑
z
−
∫
r
H
L
(
H
~
B
​
H
​
ψ
​
(
z
)
)
∗
​
ϕ
​
(
z
)
​
𝑑
z
(14)
=
ψ
​
(
L
)
∗
​
ϕ
′
​
(
L
)
−
ψ
′
​
(
L
)
∗
​
ϕ
​
(
L
)
−
ψ
​
(
r
H
)
∗
​
ϕ
′
​
(
r
H
)
+
ψ
′
​
(
r
H
)
∗
​
ϕ
​
(
r
H
)
=
0
,
where 
ψ
​
(
z
)
,
ϕ
​
(
z
)
∈
D
​
(
H
~
B
​
H
)
. We have assumed that the field goes to zero asymptotically at a large distance 
∼
L
. It can be easily seen in the following way. For large distance the effective radial differential equation, after neglecting terms of 
𝒪
​
(
1
/
z
)
 and lower in Eq.(7), becomes

d
2
​
ℱ
ω
​
(
z
)
d
​
z
2
=
(
m
S
2
−
ω
2
)
​
ℱ
ω
​
(
z
)
,
(15)
whose decaying solution is of the form

ℱ
ω
​
(
z
)
=
e
−
m
S
2
−
ω
2
​
z
.
(16)
Note that the quantity (
m
S
2
−
ω
2
) under square root is positive for bound state solutions, and 
L
−
1
≃
(
m
S
2
−
ω
2
)
. Therefore the condition (14) reduces to

∫
r
H
L
ψ
​
(
z
)
∗
​
H
~
B
​
H
​
ϕ
​
(
z
)
​
𝑑
z
−
∫
r
H
L
(
H
~
B
​
H
​
ψ
​
(
z
)
)
∗
​
ϕ
​
(
z
)
​
𝑑
z
(17)
=
ψ
′
​
(
r
H
)
∗
​
ϕ
​
(
r
H
)
−
ψ
​
(
r
H
)
∗
​
ϕ
′
​
(
r
H
)
=
0
,
which depends only on short distance cutoff 
r
H
. The boundary condition consistent with (17) will then be

D
​
(
H
~
B
​
H
)
=
{
ψ
​
(
z
)
:
ψ
​
(
r
H
)
=
0
}
,
(18)
which makes the operator self-adjoint too reed. As mentioned above, the field action corresponding to the operator (9) is scale invariant under the transformation 
t
→
α
2
​
t
 and 
z
→
α
​
z
, where 
α
 is the scale factor. The scale invariance implies that if 
χ
​
(
z
)
 is an eigen-state of the operator 
H
~
B
​
H
 with eigenvalue 
ϵ
B
​
H
 then 
χ
α
=
χ
​
(
z
α
)
 is also an eigen-state of the same operator with eigenvalue 
ϵ
B
​
H
α
2
. Note that the eigenvalue 
ϵ
B
​
H
 has nothing to do with the scalar field eigenvalue 
ω
. In general 
α
 is a continuous parameter, which means the negative energy ground state will become unstable for 
α
→
0
. One way to avoid this problem is to ask for the possible self-adjoint extensions reed which then can make the ground state stable. The self-adjoint extension parameter is related to the boundary condition. In our problem of black hole spacetime, however, black hole area quantization from quantum gravity effects may eventually break the continuous scale symmetry of the problem. As conjectured by Bekenstein beke; beke2 the black hole horizon area 
A
=
4
​
π
​
r
+
2
 has a discrete spectrum

𝒜
n
=
ϵ
​
ℏ
​
n
,
n
∈
ℕ
+
,
(19)
when it is treated as an operator in quantum gravity theory. In Eq.(19) above, we have used units 
G
=
c
=
1
, so that the Planck length 
l
P
∼
ℏ
1
/
2
, and the Planck area is proportional to 
ℏ
. The quantity 
ϵ
​
ℏ
 is the constant spacing between the consecutive levels. The radius of the horizon goes like 
r
+
n
∼
n
 through area quantization for 
D
=
3
. We exploit this quantization while making the scale transformation

α
​
z
=
r
~
−
r
+
m
=
α
​
r
−
α
​
r
+
n
.
(20)
From the second and third equality we see multiplying 
α
 to 
r
+
n
 will take to a different 
r
+
m
 only if 
α
 is quantized, implying that scale symmetry is broken into discrete scale symmetry by the area quantization. In general (20) gives rise to the condition

α
m
=
m
,
m
∈
ℕ
+
(21)
The above scale transformation is rather ugly because it is different for each spatial dimension 
D
. It is more satisfactory, instead, to take the scale transformation to be

α
m
=
m
,
m
∈
ℕ
+
(22)
which is valid for general space dimension 
D
.

Let us now consider the exact differential equation for the scalar field given by (6). Solutions of this equation which are globally valid are not scale invariant. However the near horizon limits of the solutions are certainly scale invariant. Suppose 
ℱ
1
​
ω
​
(
z
)
 and 
ℱ
2
​
ω
​
(
z
)
 are two independent solutions of the differential equation (6). The general solution would be of the form

ℱ
ω
​
(
z
)
=
B
1
​
ℱ
1
​
ω
​
(
z
)
+
B
2
​
ℱ
2
​
ω
​
(
z
)
.
(23)
Due to short distance scale invariance we can construct a set of wavefunctions of the form 
ℱ
ω
​
(
α
m
−
1
​
z
)
,
α
m
∈
ℕ
+
. Although 
ℱ
ω
​
(
α
m
−
1
​
z
)
 are not solutions of (6) we know that the short distance limit 
lim
z
→
0
ℱ
ω
​
(
α
m
−
1
​
z
)
≃
ℱ
~
ω
​
(
α
m
−
1
​
z
)
 are solutions near the event horizon. Note that usually the scale transformation 
z
→
α
​
z
 takes the wave-function function 
ψ
​
(
z
)
→
ψ
​
(
z
/
α
)
. We then take these solutions and make a linear sum of them to impose a symmetric boundary condition of the form (18), which implies

∑
α
m
=
1
∞
ℱ
~
ω
​
(
α
m
−
1
​
z
)
=
0
,
(24)
at the brick wall. We have taken the same weight over the linear sum since there is nothing to prefer one 
m
 from another. Therefore, the behavior of 
ℱ
~
ω
​
(
α
m
−
1
​
z
)
 would be of the form

ℱ
~
ω
​
(
α
m
−
1
​
z
)
=
C
1
​
(
m
−
1
​
r
H
)
1
/
2
+
i
​
E
+
C
2
​
(
m
−
1
​
r
H
)
1
/
2
−
i
​
E
,
(25)
where 
C
1
,
C
2
 are some constants which are not important for our present purpose. The boundary condition (24) then implies

ζ
​
(
1
/
2
+
i
​
E
)
​
C
1
​
r
H
1
/
2
+
i
​
E
+
ζ
​
(
1
/
2
−
i
​
E
)
​
C
2
​
r
H
1
/
2
−
i
​
E
=
0
(26)
The scalar field eigenvalues which are independent of short distance cutoff can be obtained from (26) by separately making the coefficients zero, which implies that eigenvalue equation for the scalar field is

ζ
​
(
1
/
2
+
i
​
E
)
=
0
.
(27)
The scalar field eigenvalues thus coincide with the nontrivial zeros of the Riemann zeta function.

V. Discussion.— Although we considered the background to be a 
(
3
+
1
)
-dimensional Schwarzschild spacetime, the analysis is applicable to a more generic black hole spacetime, because the effective Hamiltonian for the field in the near-horizon region for a class of black holes are known to have the scale invariant form suneeta.

Note that in berry, a similar discrete scaling was made and a sum taken over the scaled states of the symmetrized operator 
D
=
x
​
p
. Then the zeta function 
ζ
​
(
1
/
2
+
i
​
E
)
 came out as the overall coefficient of the resulting state. Unlike in our case, at the zeros of the zeta function, therefore, the wave function 
Ψ
​
(
x
)
 was a null state for all 
x
.

Acknowledgement.— P. R. Giri acknowledges the hospitality of the Department of Physics and Astronomy of McMaster University. This work is supported by a grant of NSERC of Canada. Thanks are due to R. K. Bhaduri, J. Law, M. V. N. Murthy and D. W. L. Sprung for going through the first version of the manuscript carefully.

References
(1)E. Bogomolny, Prog. Theor. Phys. Suppl. 166 19 (2007).
(2)M. V. Berry and J. P. Keating, SIAM Rev. 41, 236 (1999).
(3)J. P. Keating and N. C. Snaith, Comm. Math. Phys. 214 57 (2000).
(4)B. Riemann, Monatsber. Akad. Berlin, 671 (1859). The English translation can be found in the appendix of Edward’s book edwards.
(5)H. M. Edwards, Riemann’s Zeta Function (Academic Press, N.Y. 1974), reprinted in Dover Books, 2001.
(6)A. M. Odlyzko, in Am. Math. Soc. Contem. Math. Series, 290, 139 (2001) (ed. M. van Frankenhuysen and M. L. Lapidus); http://www.dtc.umn.edu/ odlyzko.
(7)G. H. Hardy did prove in 1914 that there are an infinite number of zeros on the 
s
1
=
1
/
2
 line, but not that there are no other complex zeros in the strip between 
s
1
=
0
 and 
1
. See Edwards edwards, chapter 11 for more details.
(8)Hua Wu and D. W. L. Sprung, Phys. Rev. E 48, 2595 (1993).
(9)A. Connes, Trace Formula in Noncommutative Geometry and the zeros of the Riemann Zeta Function, Selecta Mathematica (New Series) (Birkhäuser, Basel, 1999), vol. 5, p. 29.
(10)G. Sierra and P. K. Townsend, Phys. Rev. Lett. 101, 110201 (2008); G. Sierra, New J. Phys. 10, 033016 (2008); G. Sierra, Nucl. Phys. B 776, 327 (2007).
(11)G. ’t Hooft, Nucl. Phys. B 256, 727 (1985).
(12)K. S. Gupta and S. Sen, Mod. Phys. Lett. A 18, 1463 (2003).
(13)M. Banados, C. Teitelboim, and J. Zanneli, Phys. Rev. Lett. 69, 1849 (1992).
(14)S. K. Chakrabarti, P. R. Giri, and K. S. Gupta, Eur. Phys. J. C 60, 169 (2009).
(15)M. Reed and B. Simon, Fourier Analysis, Self-Adjointness ( New York :Academic, 1975).
(16)J. D. Bekenstein, Lett. Nuovo Cimento, 11, 467 (1974).
(17)J. D. Bekenstein, arXiv:gr-qc/9710076v2.
(18)T. R. Govindarajan, V. Suneeta, S. Vaidya, Nucl. Phys. B583, 291 (2000).
◄ ar5iv homepage Feeling
lucky? Conversion
report Report
an issue View original
on arXiv►
Copyright Privacy Policy Generated on Sun Mar 3 15:43:46 2024 by LaTeXMLMascot Sammy