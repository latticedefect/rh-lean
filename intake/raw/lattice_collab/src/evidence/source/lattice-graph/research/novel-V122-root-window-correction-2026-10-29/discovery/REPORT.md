# V122 discovery: a complete controlled correction from unequal cuts

The bounded comparison distinguishes two effects. Increasing root depth in
the tested balanced/intermediate cuts increased composite leakage. A different
regime, with **raw short cutoff2** and a sufficiently long other cut, has an
exact correction supported only on powers of2. Its complete tapered error
admits a height-uniform geometric bound. This supplies a controlled comparison
for that model; it does not independently bound the remaining signed readout.

Status: `AsymmetricCut.lean` compiles cleanly at default limits, including
its actual complex-clock identity (3 definitions,9 theorems). Projection and
finite tapered correction proofs are root/formalizer-owned V122 modules. The
release's fresh build, audit and reviews determine their final verified status.
Exact coefficient experiments remain `exact_external`; decimal L1 diagnostics
remain `numerical_discovery`. The general ceiling-kernel observation below is
paper-level and is not claimed as a Lean theorem.

## Restore, reuse and duplicate checks

Read WORKFLOW/CURRENT, V122 TARGET, V121's frozen report and exact V120/V121
coefficient/family sources. Recovery passed eight manifests and250 unchanged
files. Scoped searches for unequal/asymmetric root cuts, two-cut correlations,
smoothed cutoff corrections and central windows found the V120 complementary
branch cuts and V121 upper-band results, but no actual raw-cut2 rectangular
coefficient theorem. This is a local check, not a global novelty assertion.

The finite Euler/logarithmic derivative and geometric estimates in
`Generations/Compensated.lean:191–209,316–360` are prior mathematical inputs;
finite-prime perturbation is not claimed as a new RH strategy. Existing
HalfDimension finite-Euler mirror identities remain prior work. The new link
being formalized is from this project's actual unequal-cut subdimension
pairs to a completely identified, bounded correction.

The equal-cut geometric-window sign result is a separate V122 task. It does
not itself bound the signed cosine readout, and nonpositive coefficients
need not survive arbitrary signed/complex normalized mixing.

## Actual two-cut object and normalization

For positive degree d and positive frequency k, let P_d(A,B;k) consist of
ordered positive integers a≤A, b≤B with a*b=k^d, retaining the original
outside-D d-divisibility conditions on **both** factors. Let

    R_d(A,B;k)=Σ_{(a,b) in P_d(A,B;k)} rootColor_D,d(a).

The first-factor color is the V120 product of ζ_d raised to its actual prime
exponents in D. Swapping factors sends P_d(A,B;k) to P_d(B,A;k) and conjugates
the color because the product is a perfect d-th power. Consequently

    R_d(B,A;k)=conj R_d(A,B;k),
    a_d(A,B;k)=Re[(R_d(A,B;k)+R_d(B,A;k))/2]=Re R_d(A,B;k).

This symmetrization is explicit: one cannot silently treat an unsymmetrized
rectangular coefficient as real. `rectangularCutCoefficient_clock` reuses
the V120 perfect-power clock identity and proves the entire colored pair sum
equals R_d(A,B;k)*k^(-s) for every complex s. Thus it retains height t at
s=1/2+it.

The Lean definitions are `rectangularCutPairs`, `rectangularCutCoefficient`
and `symmetricRectangularCoefficient`. They use actual natural cuts, not
continuous cutoff radii. The complete asymmetric shifted-family expansion
is a further identity unless explicitly included in the final release; the
actual pair-coefficient statements do not by themselves claim that extension.

## The short-side arithmetic mechanism

Assume k>0, d>0, 2∈D and B≥k^d. With raw A=2, the exact pair set is

    {(1,k^d)} plus {(2,k^d/2)} if 2 divides k.

Every outside-D exponent remains divisible by d: passing from k^d to k^d/2
changes only the retained prime2 exponent. No assumption that D contains all
primes≤k is needed. In particular all other prime powers and all composites
are present, not dropped by a truncated prime-only model.

Put c_d=Re ζ_d, so |c_d|≤1. The actual coefficient is exactly

    a_d(2,B;k)=1+c_d*1_{2|k}.                              (1)

`rectangularCutPairs_two`, `rectangularCutCoefficient_two`,
`symmetricRectangularCoefficient_two` and `rootOf_re_abs_le_one` formalize
this mechanism and its scalar bound. **Raw A=2 is not physical radius2**;
the latter would mean A=2^d and does not satisfy the same conclusion.

At all frequencies through a target X, one sufficient long cut is B≥X^d.
Thus (1) is a genuine finite coefficient identity at each frequency, with
both cuts and all admissibility conditions retained.

## Complete negative-logarithmic-derivative correction

In formal Dirichlet convolution, (1) is the coefficient sequence of
ζ(s)*(1+c_d*2^(-s)), in the sense of matching all coefficients through X.
It does not assert equality of finite analytic polynomials with that infinite
product on the critical line. The **negative logarithmic derivative** has
the original Mangoldt coefficient at every integer except for an additional
explicit contribution at k=2^j, j≥1:

    delta_d(2^j)=(-1)^(j-1)*c_d^j*log2;
    delta_d(k)=0 if k is not a positive power of2.           (2)

The root-owned projection proof is required for the actual finite coefficient
identification. It must not be replaced by an assumed bounded analytic
quotient or inferred convergence. In particular all composite corrections
are proved zero only once that finite convolution statement is established.

The complete tapered real correction at the original height is

    E_d(X,t)=Σ_{j≥1,2^j≤X} (-1)^(j-1)c_d^j log2 * 2^(-j/2)
                   *(1-j log2/log X)*cos(t*j log2).         (3)

For X≥2, the taper lies in[0,1]. The geometric estimate is

    |E_d(X,t)|≤log2 Σ_{j≥1}(|c_d|/√2)^j
              ≤log2/(√2-1).                              (4)

This bound is independent of d, X, t and G; it retains every power of2,
including the zero-weight endpoint if X is such a power. It is not a height
average, a statistical estimate or a bound assuming the desired gate.
The formalizer's finite tapered bound and root's projection link, rather
than the informal infinite-series display, are the intended Lean chain.

At degree4, c_d=0 and this symmetrized model simply recovers the original
coefficient sequence. That zero correction is a collapse to the original
unknown readout, not a signed-bound discovery.

## Bounded exact comparison

`unequal_cuts.py` compares X=64, d=2,4,8,16,24, physical cut pairs
(U,V)=(8,8),(4,16),(2,32),(1,64) with raw cuts(A,B)=(U^d,V^d), and the
distinct raw pair(A,B)=(2,64^d). It enumerates exact divisors of k^d for every
1≤k≤64, uses rational cyclotomic arithmetic, symmetrizes before applying
the complete formal negative-logarithmic-derivative recurrence, and retains
the original taper when computing a diagnostic weighted absolute size.

Exact checks confirm (1) and (2) at every tested frequency and degree. There
is no composite leakage for raw A=2. A=1 gives the original finite zeta
coefficients and zero error; this degenerate endpoint is not counted as
progress. For the intermediate physical cuts, many composite coefficients
remain nonzero, so a positive prime coefficient alone would be insufficient.

Examples of the **numerical**, weighted absolute correction diagnostics are:

| Degree | Physical cuts | Prime terms | Higher prime powers | Composite terms |
|---|---|---:|---:|---:|
| 2 | 8×8 | 3.3210 | 0.6909 | 2.8996 |
| 8 | 8×8 | 4.9558 | 0.8967 | 32.7684 |
| 24 | 8×8 | 11.2004 | 2.9101 | 474.9070 |
| 24 | 2×32 | 7.8865 | 4.4447 | 403.5682 |
| 24 | raw2×64^24 | 0.3945 | 0.3935 | 0 exactly |

These decimal diagnostics are not universal bounds, lower bounds on a signed
readout, or evidence that every asymmetric scheme fails. The exact coefficient
arrays, zero checks and recurrence outputs are in `unequal_cuts.json`.
No height is sampled. Reproduce from the V122 directory with

    python3 discovery/unequal_cuts.py

## General short-cut interpretation and remaining constraint

For a fixed raw short cut A and inactive long cut, define the ceiling kernel

    q_d(a)=∏_p p^ceil(v_p(a)/d).

Then a|k^d iff q_d(a)|k. For retained a satisfying the outside-D condition,
the coefficient is a finite sum of divisibility indicators
Σ_{a≤A}rootColor(a)1_{q_d(a)|k}; symmetrization takes their real parts. This
paper identity suggests an explicit finite Dirichlet factor attached to the
short cut. At A=2 it has just the term c_d*2^(-s), with norm strictly below1
on the critical line, giving the complete correction control above. Larger
A can introduce several prime generators and composite interactions; small
denominator/control cannot be assumed from the A=2 result.

The next genuinely missing estimate is an independent upper bound on the
actual asymmetric readout itself. Equation(4), once the actual projection is
formalized, proves only that this readout and G differ by an absolute constant.
It therefore permits transfer of a future signed bound but supplies none.
To progress toward RH, one must find a constraint on that actual readout
that is easier to establish than the original G-bound, or another model with
both an independently controlled correction and an independently bounded
readout. The same-height signed target, the separate octavian transfer, and
the exact growing-height implication to RH remain open.

## Local proof handoff

`AsymmetricCut.lean` is frozen at SHA256
`971a116ec0e83e8b07b93de0c33a732f3dce6063a90fac5d27261128e7709cb7`.
The local build completed with exit0 and no diagnostics:

    V122_BUILD_DIR="$PWD/lattice-graph/research/novel-V122-root-window-correction-2026-10-29/discovery/build" \
      sh lattice-graph/research/novel-V122-root-window-correction-2026-10-29/check.sh AsymmetricCut

Run from the repository root. The release check and evidence manifest are
authoritative. Root owns the fresh combined build, central
per-declaration transitive axiom audit, and independent review. No live
discovery experiment or compiler job remains at this handoff.
