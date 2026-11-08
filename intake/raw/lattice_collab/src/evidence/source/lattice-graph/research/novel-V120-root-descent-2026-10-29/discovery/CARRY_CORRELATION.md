# V120: exact cutoff correlations across root levels

Status at this checkpoint: the arithmetic reductions below are paper arguments;
the finite checks are `exact_external`. `CutCoefficients.lean` separately proves
the actual finite-pair conjugation symmetry and restored full complex exponent
at every positive root degree. It compiled with default limits, exit0 and no
warnings; final fresh full-build/axiom evidence is supplied by root's release.
The report does not claim a signed bound, a full correlation-to-coefficient Lean
identity, or RH. The named original objects are the project's RootTower and
partial desert families, not a new classical-RH proposal.

## Local reuse and duplication check

Read the exact legacy `Generations/RootTower.lean` and `PartialFamily.lean`, the
all-source audit indexes, current signed proof map, and V120 sources. RootTower
already proves all-positive-degree averaging; no degree specialization is new.
PartialFamily proves binary kernels and the opposite-sign correlation.
`research/OBLIGATIONS.md` entries (51)--(53), `HANDOFF.md` entry (48), and
`G-INVENTORY.md` record that kernel-by-kernel AFE/mirror arguments preserve
arbitrary kernel coefficient vectors and therefore supply no cross-prime
constraint. That route is excluded here. The old I1 winding carry uses rounded
height phases; the present carry is the ordinary integer carry of prime
exponents modulo d. They are different constructions.

Scoped local searches for complementary residue/cut pairs, central divisors,
root-family divisor coefficients and cyclotomic cutoff sums found no earlier
copy of the coefficient formula below. This is a local duplicate check, not a
claim of novelty in mathematics. The existing logarithmic-derivative/sieve
identities in `Generations/Compensated.lean` remain prior work; using a log
derivative to select prime powers is not itself a new discovery.

## Exact families and cuts

Fix d>0, a finite set D of primes, N a natural number, s a complex number,
and ζ=exp(2πi/d). Let admissible n mean n>0 and d divides v_p(n) for every
p outside D. For a color vector ε in (Z/d)^D define the original partial family

    F_ε(N,s) = Σ_{1≤n≤N, admissible} χ_ε(n) n^(-s/d),
    χ_ε(n) = ζ^(Σ_{p∈D} ε_p v_p(n)).

For residue r, write q_r=∏_{p∈D}p^(r_p), with 0≤r_p<d, and

    B_r(N,s) = q_r^(-s/d) Σ_{m≥1, q_r*m^d≤N} m^(-s).

Then F_ε=Σ_r χ_ε(r)B_r. Every inner sum keeps its **exact integer inequality**.
There is no substitution of a continuous radius for an integer cutoff.

The unshifted bilinear average (the average of squares, not the square of an
average) pairs r with -r. The one-step shifted correlation is

    C_d,D,N(s) = d^(-|D|) Σ_ε F_ε(N,s) F_(ε+1)(N,s)
              = Σ_r ζ^(-Σ r_p) B_r(N,s) B_-r(N,s).             (1)

Here ε+1 means adding one in each retained coordinate; for d>2 this is not
the antipodal color shift. The coefficient in (1) follows by finite character
orthogonality. With P_r=∏_{r_p≠0}p, integer arithmetic gives

    q_r*q_-r=P_r^d,
    q_r*q_u=q_(r+u mod d)*[∏p^floor((r_p+u_p)/d)]^d.

Thus the paired term in (1) is

    ζ^(-Σr_p) P_r^(-s)
      Σ_{q_r*m^d≤N, q_-r*n^d≤N} (mn)^(-s).                  (2)

The continuous radii have product N^(2/d)/P_r. The integer maximal indices
only satisfy the corresponding upper bound. Formula (2) keeps both cuts.

## Returned full-height coefficient

Set N=M^d for a positive integer M. Orthogonality says that any surviving
ordered pair (a,b) has a*b=k^d. Consequently

    C_d,D,M^d(s) = Σ_{1≤k≤M²} a_d,D,M(k) k^(-s),              (3)

where the coefficient can be written either as the pairs in (2), grouped by
k=P_r*m*n, or exactly as

    a_d,D,M(k) = Σ ζ^(-Σ_{p∈D} v_p(h)),                       (4)

over h|k^d with h≤M^d, k^d/h≤M^d, and d|v_p(h) for p outside D.
The complementary outside-D condition follows automatically because
v_p(k^d) is divisible by d. This is the central interval of the divisors of
k^d, not a continuous approximation to it.

At s=1/2+it, every term in (3) is a_d,D,M(k)k^(-1/2)e^(-it log k).
The height is exactly t. Swapping h with k^d/h conjugates its color weight,
so each a is real. Its real readout is therefore

    Re C_d,D,M^d(1/2+it) = Σ a_d,D,M(k) k^(-1/2) cos(t log k). (5)

`CutCoefficients.lean` uses the equivalent finite set of ordered positive
factors a,b≤N with a*b=k^d and both outside-D divisibility conditions. Its
coefficient uses ζ^(+Σv_p(a)); the proved conjugation symmetry identifies this
with the negative convention in (4). Its main endpoints are
`DesertRoot.rootCutCoefficient_conj` and `rootCutCoefficient_im`.
`rootCutPair_cpow` and `rootCutCoefficient_clock` additionally prove the
restored exponent for the actual pair coefficient at every complex s. The reduction
from the full shifted family to (3), and the divisor/factor-pair reindexing,
remain paper arguments at this checkpoint.

## What disappears without the cuts

If the two size cuts in (4) are removed, each retained prime p^a contributes

    Σ_{e=0}^{d*a} ζ^(-e)=1

when d>1; each outside prime contributes a+1. Thus the complete coefficient
is τ(the outside-D part of k), independently of d>1. In the absolutely
convergent region, the complete correlation is

    ζ_Riemann(s)^2 ∏_{p∈D}(1-p^(-s)).

For d=1 the root is 1 and the local sum is a+1; this exceptional degree is
excluded from this collapse statement. The finite-pair realness theorem does
include d=1. In particular, untruncated color averaging alone provides no
new independent inequality across levels. The only new data here live at
the exact cutoff boundary.

## Finite exact checks and prime-power obstruction

From the V120 directory, `python3 discovery/carry_coefficients.py` computes
in Z[x]/Φ_d(x), using only
integer arithmetic. It compares independent divisor and residue-fiber
implementations for d=2,4,8,16,24, M=8, every 1≤k≤64 and both D={2,3,5}
and a D containing every prime factor of k: 640 matches. It also checks
conjugation symmetry and the complete-coefficient formula. Its output is
`carry_coefficients.json`; finite computation is not a universal Lean proof.
For the all-prime version one may use one fixed D containing all primes≤64;
choosing D=support(k) during coefficient computation gives the same value.

For prime p with M<p≤M², d=2 and d=4 both give -1. At d=8 the coefficient is

    -1-√2   if M^(8/7)<p≤M^(8/5),
    -1      otherwise.

This follows by the exact allowed exponent interval
d-d*log(M)/log(p)≤e≤d*log(M)/log(p); e is an integer. The endpoints include
e=3,5 and exclude e=1,7 precisely in the displayed band. This universal band
formula is a paper argument, not the present Lean endpoint.

Crucially, prime powers do not inherit the prime sign. Exact examples at M=8:

| k | d=2 | d=4 | d=8 |
|---|---:|---:|---:|
| 11 | -1 | -1 | -1-√2 |
| 25 | 1 | 1 | 1+√2 |
| 12 | 1 | 1 | 3+√2 |
| 24 | 1 | -1 | -3-4√2 |

Both 11 and25 receive positive Mangoldt weights. The composite correction
also has both signs and grows at higher levels. Therefore a proposed
uniformly negative cutoff coefficient on the support of Λ is false, and
discarding composite terms is unjustified. Realness is not positivity.

## Prime-power projection and the precise missing inequality

Assume D contains every prime≤M² and d>1. For each k≤M, all divisors of k^d
already satisfy both cuts, so a_d,D,M(k)=1. In the algebra of formal Dirichlet
series, the logarithmic derivative of C therefore has coefficient Λ(k) for
every k≤M. This follows from the finite convolution recurrence

    Σ_{h|k} a(h) b(k/h)=a(k) log k,

with a(1)=1: below M it is the familiar identity Σ_{h|k}Λ(h)=log k.
`python3 discovery/prime_power_projection.py` performs that recurrence with
coefficients in the same exact cyclotomic rings and prime logarithms stored
symbolically. All35 nontrivial coefficients k≤8 across the five levels match
Λ. At degree8, M=8, its explicit boundary coefficients include

    b(12)=(2+√2)log12,    b(25)=(1+2√2)log5,

so composite leakage survives even after the formal log derivative. The
saved result is `prime_power_projection.json`, still exact external evidence.

This retains every prime power, but it also erases every difference between
the root levels in that range. It is an algebraic projection, not an estimate
of an analytic quotient on Re(s)=1/2. Above M its coefficients contain
cutoff-boundary/composite corrections, with no proved sign or norm bound.
The taper could be applied to the recovered coefficients, but doing so
alone merely recovers the original target again.

The concrete missing estimate for this candidate is a bound on the original
weighted real readout recovered from that formal logarithmic derivative,
uniformly at each allowed height, with the effect of the entire cutoff
boundary controlled. One possible sufficient route would bound an analytic
logarithmic derivative of C on the required height line, **and** bound the
coefficient-projection/taper error from its boundary coefficients. Neither
estimate is supplied by (1)--(5), by a norm of arbitrary arrays B_r, by the
negative prime band, or by the now-proved coefficient realness. Assuming
the projected original Mangoldt sum already has the desired half-log bound
would be circular.

This identifies the useful structural input and a decisive failed shortcut.
No quantitative independent constraint reaching the original full weighted
gate has been found in this checkpoint. The exact growing-height gate-to-RH
implication also remains a separate obligation.
