# Chemical potentials recovered from the wider thesis

The user recalled this route during the interrupted Hom-shell verification. The
material is present in both thesis trees. This audit connects it to the entropy
work while preserving the distinctions between exact formulas, computations,
Lean proofs and physical identifications. RH remains unproved.

## Source map

- `thesis_final/02_background_sm_precision/chapter.md:911`: grand-canonical
  fugacity; `:930` onward: Hartnoll–Yang conformal primon gas; `:1006` onward:
  level-167 cuspidal phases and numerical Sato–Tate checks.
- `thesis_final/06_alpha/chapter.md:774`: the proposed chemical-potential origin
  of the eight constraint rows, with the electron curve `E_197`.
- `thesis_final/06_alpha/sage/05_chemical_potentials_pfaffian.sage:47`: saved
  phase calculation and Pfaffian experiment; a concrete error is recorded below.
- `thesis/chapters/ch2_spectrum.md:29` and its chemical-potential discussion:
  the older eight-constraint route.
- `thesis/chapters/ch1_vacuum_part1.md:1139`: the level-197 rational newform
  has `(a_2,a_3,a_5)=(-2,0,0)` according to the saved audit. At `:2411`, the
  separate g-2 symbol `mu=288*pi/alpha` is explicitly distinguished from a
  Hartnoll–Yang chemical-potential sum.
- `thesis_final/lean/Framework/Alpha/ConstraintMatrixStructure.lean:41`:
  the integer identities have Lean proofs; interpreting the evaluation points
  as chemical potentials is still identification-grade in that file.
- `thesis_final/15_self_energy_synthesis/refs/hartnoll2025_READ.md`: detailed
  reading notes. The primary paper was checked directly during this pass:
  [Hartnoll–Yang v2, sections 3 and 6](https://arxiv.org/html/2502.02661v2).

## What the primary construction supplies

For each prime, the paper uses charged bosonic oscillators with energy
`omega_p=log p`, number-difference charge `Q`, and twisted trace
`Z_p(beta,theta)=Tr exp(-beta H+i theta Q)`. Its chemical potential is
`mu=i theta/beta`. The two charge factors are
`(1-exp(i theta)p^(-beta))^(-1)` and its opposite-phase partner. Real phases
for the paper's Maaß family use an explicitly stated Ramanujan assumption
in section 3; that assumption must not be silently imported into our Lean
proofs. Section 6.1 explicitly notes that the Dirichlet coefficients need not
be positive, because of the imaginary chemical potentials. The paper studies
an automorphic L-function family and averaging; it does not prove classical RH.
[Primary source](https://arxiv.org/html/2502.02661v2#S6.SS1).

## Normalizations that the transfer must preserve

For a weight-two Hecke coefficient `a_p`, write

```
a_p = 2 sqrt(p) cos(theta_p).
```

Pure algebra then gives, with arithmetic coordinate `s=t+1/2`,

```
1 - a_p p^(-s) + p^(1-2s)
  = 1 - 2 cos(theta_p) p^(-t) + p^(-2t).
```

Thus replacing `a_p` by the normalized `c_p=a_p/sqrt(p)` entails a half-unit
change in the L-function variable. Some older local-Ihara/primordial-gas prose
omits this shift. Local denominator roots, zeros of a global L-function after
continuation, and zeros of Riemann xi are separate statements. The factor
identity alone does not identify their zero-location problems.

The real-phase parametrization also applies to the tempered cuspidal part,
not automatically to the Ward/photon eigenline. For the actual `B_2(167)`
that eigenvalue is 3, and `3/(2 sqrt(2)) > 1`; there is no real angle with
that cosine. Its local factor instead separates as
`1-3u+2u^2=(1-u)(1-2u)`. This arithmetic observation is consistent with keeping
the photon contribution explicit in `RHClose.HeckeLOperator`.

## A concrete error in the saved phase script

Lines 49–54 of `06_alpha/sage/05_chemical_potentials_pfaffian.sage` claim

```
arccos(-1/(2 sqrt(2))) = 3*pi/4.
```

The script assigns `theta_2=3*pi/4` directly; it does not calculate the arccosine.
The left side is approximately `1.9321634507`, whereas `3*pi/4` is approximately
`2.3561944902`. The latter angle requires `a_2=-2`, since
`2 sqrt(2) cos(3*pi/4)=-2`.

The older level-197 audit records precisely `a_2=-2` for `E_197`. The phase
script instead computes `B_2(167)` and labels the degree-two orbit's trace `-1`
as though it were the individual eigenvalue. The level-167 orbit has two roots
of `T^2+T-1`, not one eigenvalue `-1`. The proposed link between the 197 curve's
phases and the 167 constraint matrix therefore needs to retain both objects
explicitly. The old script and its receipts were preserved rather than
silently rewritten during this read-only audit.

## Exact connection to the current graph entropy

Here is a separate, elementary chemical-potential calculation for the positive
graph density. Let `f_i=p_i/pi_i > 0`, `c_ij=pi_i B_ij=c_ji`, and use the
already formalized reverse relative entropy `R=-sum_i pi_i log f_i`.
Its gradient with respect to the probability coordinate `p_i` is

```
muR_i = -1/f_i.
J_ij = c_ij (f_i-f_j) = c_ij f_i f_j (muR_i-muR_j).
R' = -(1/2) sum_ij c_ij f_i f_j (muR_i-muR_j)^2.
```

The final expression is algebraically the existing checked dissipation
`-(1/2) sum c_ij (f_i-f_j)^2/(f_i f_j)`. The positive mobility is
`c_ij f_i f_j`. This is a direct prospective Lean corollary of
`GraphRelativeEntropy` and `BrandtGraphEntropy`; the new chemical-potential
notation has not yet been formalized.

For forward relative entropy the corresponding gradient differences are
`log f_i-log f_j`. These real variational gradients and the arithmetic
imaginary potentials `i theta_p/beta` require an explicit map to be identified.

One honest possible intermediate object is the positive untwisted Gibbs state:
in the convergence region,
`Z(beta,theta)/Z(beta,0) = E_beta[exp(i theta Q)]`.
The twist is a complex observable of that state; it is not itself a positive
probability density. Positivity and entropy dissipation of the underlying
state alone do not guarantee that this characteristic function is nonzero.

Even at one prime, for `0<r<1`,

```
Z(theta) = 1/(1-2r cos(theta)+r^2),
(log Z)''(0)  = -2r/(1-r)^2 < 0,
(log Z)''(pi) =  2r/(1+r)^2 > 0.
```

This derived check prevents assuming the usual real-chemical-potential
convexity in the imaginary phase variable. It is a paper calculation here.

## Continuation

An additional reuse search found actual Lean work behind the phase average:
`ClassicalRH/KMLogPotentialProved.lean:1153` defines the theorem
`km_log_potential_formula_proved`, giving the Kesten–McKay logarithmic
potential as

```
pi*(q-1)*(log q - (1/2)*log(q^2-2*q*cos(2*theta)+1)).
```

Its positivity corollary at line 1297 explicitly requires
`cos(2*theta) > 1/(2*q)`. The older `KestenMcKay.lean` still contains an axiom
with a similar name; use the `_proved` theorem and audit its dependency list.
This pass inspected the proof source but has not rerun its axiom check.

A separate Sol source audit traced the assembly through local Poisson-kernel,
Abel-limit and change-of-variables lemmas. It found no use of the older formula
axiom, and no `sorry`, `admit` or axiom declaration in the proved file. The
remaining project reference in the proof is the definition of `kmDensity`.
This is additional source evidence, not a substitute for `#print axioms`.
`ClassicalRH/KestenMcKayPositive.lean:63` also distinguishes eventual
finite-level positivity: it requires `SerreWeakConvergence` and
`TraceFormulaUniformIntegrability`, in addition to the angular restriction and
Ramanujan bound. Those hypotheses must remain explicit in any reuse.

That angular restriction matters for the recalled special phases. Substituting
`q=2, theta=3*pi/4` in the displayed formula gives
`pi*log(2/sqrt(5)) < 0`. For `theta=pi/2`, it gives
`pi*(q-1)*log(q/(q+1)) < 0`. These are direct paper consequences of the
formula, not newly Lean-certified corollaries. Thus the particular constraint
phases do not by themselves give a positive averaged logarithmic potential;
any stability argument needs its remaining terms and correct sign conventions.

`RHClose/GraphCasimir.lean` also already states and proves the hyperbolic
photon identity `cosh(log(q)/2)=(q+1)/(2*sqrt(q))`. Reuse this existing
separation of photon and cuspidal coordinates instead of rebuilding it.

Complete the already assigned exact quaternion-shell/Brandt energy bridge.
Then a small next Lean result can rewrite that energy and reverse-entropy
dissipation in the `muR` coordinates above. The arithmetic phase route should
use the correct cuspidal normalization, explicit photon factor, and the actual
prime-indexed operators. `RHClose.PrimonFerromagnet` already supplies finite
Lee–Yang statements in a specified fugacity; the corresponding representation
of the actual xi function remains an open hypothesis. No chemical-potential
identification is to be added as a proof axiom.
