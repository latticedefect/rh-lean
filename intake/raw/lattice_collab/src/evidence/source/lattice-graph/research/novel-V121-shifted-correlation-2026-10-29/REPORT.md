# V121: shifted root correlation at the original height

The full one-step shifted desert family is now identified with the actual
V120 cutoff coefficients. Both factor cutoffs and the outside-desert
conditions are retained. This holds at every positive root degree,
including 2,4,8,16,24, without sampling or averaging over height.

## Exact Lean result

Write F_e for `partialRootMember D d N (s/d) e` and let e+1 denote the
coordinatewise shift modulo d. Define the literal normalized correlation

    C(D,d,N,s) = d^(-|D|) sum_e F_e F_(e+1).

For d>0, the proved identity is

    C(D,d,N,s) = sum_{1<=k<=N²} rootCutCoefficient D d N k * k^(-s).

At N=M^d, its exact upper limit shortens to M². At s=1/2+it,

    Re C(D,d,M^d,1/2+it)
      = sum_{1<=k<=M²} Re(rootCutCoefficient D d (M^d) k)
          * k^(-1/2) cos(t log k).

The coefficient is the pre-existing actual finite factor-pair sum, not a
sequence defined to fit the answer. The correlation is bilinear. Character
orthogonality first weights the second factor; an actual swap proves that
this equals the original first-factor convention. Unique positive integer
roots justify regrouping without omissions or duplicate counting. The
zero tail follows from the original two factor bounds.

| Endpoint | Source |
| --- | --- |
| Actual modular shift and shifted character sum | `ShiftedCharacters.lean`: `lamN_shiftColors`, `shifted_character_pair_sum` |
| Both admissible factor cuts with their actual weights | `ShiftedCorrelation.lean`: `partial_root_shifted_pair_sum` |
| Unique-root regrouping and exact zero tail | `PairRegrouping.lean`: `sum_admissible_pairs_by_root`, `root_coefficient_sum_pow_cutoff` |
| Normalized identity, M² cutoff and original-height real sum | `FullCorrelation.lean`: `shiftedRootCorrelation_eq`, `shiftedRootCorrelation_pow_cutoff`, `shiftedRootCorrelation_real_readout` |

These identities retain every integer frequency. They do not replace the
coefficients by Mangoldt weights, discard composites, or estimate the sum.
Counting level 1/d and branch real part 1/(2d) remain distinct.

## Exact cutoff obstruction

For any prime p in D and m>0, the natural inequalities

    p^m <= N < p^(m+1)

force the actual degree-2m pair set to be the singleton (p^m,p^m), hence
its coefficient is -1. Any normalized complex combination of levels whose
individual cuts satisfy these inequalities has the same prime coefficient.
This formalizes and generalizes V120's paper-level prime-window formulas;
it does not redo the earlier half-family or subdimensional sign laws.

To change this coefficient, the cutoff must at least reach p^(m+1). For
N=M^(2m) and p>=c*M² with c>0, the Lean necessary condition is

    coefficient != -1  =>  2 log M <= (m+1) log(1/c),

assuming M,m>0, p prime in D, and p^m<=M^(2m). This restricts a proposed
coefficient correction; it does not assert that such a correction is needed
for every possible bound, or that increasing depth supplies a bound.

The seven theorems in `discovery/UpperPrimeBand.lean` include
`upperPrimeBand_pairs`, `upperPrimeBand_coefficient`,
`upperPrimeBand_combination`, `upperPrimeBand_escape` and
`upperPrimeBand_depth_constraint`. Their exact natural-cut hypotheses do
not assert existence or density of primes in a real interval.

## Discovery boundary

The exact external cross-level test at M=8 finds a nonsingular matrix of
composite coefficients at 10,12,14,15,20 for the five requested degrees.
Its polynomial Bezout certificate was independently replayed. Therefore
fixed complex level weights cannot exactly cancel those coefficients while
preserving the original nonzero normalization at that cutoff. This remains
external discovery evidence, not a Lean theorem or a bound. See
`REVIEW-discovery.md` and `discovery/REPORT.md` for its precise scope.

## Verification

The fresh build compiles all five modules and the central audit at default
limits. All 34 named declarations use only `propext`, `Classical.choice`
and `Quot.sound`, or no axioms. No admissions, custom axioms or native
decision shortcuts are used. Independent reviews cover the shifted-family
proof, regrouping/height readout, cutoff obstruction and external experiment.
`VALIDATION.json` records source hashes, unchanged prior inputs and build
evidence; `python3 verify.py --check-only` verifies the saved release.

## Remaining RH obligations

The next discovery target is a root-depth or cut-coupling constraint that
controls the complete original-weight boundary or projection correction,
retaining all prime powers, composite corrections, taper and the required
heights. The proved depth threshold constrains attempts to change the
upper-band prime coefficient. A formal logarithmic derivative also needs
analytic denominator and quotient control before use on the critical line.
Recovering the same unknown Mangoldt sum is not such a constraint.

The uniform octavian transfer, signed every-height inequality, and exact
growing-height implication to actual RH remain separate open obligations.
This release proves the exact shifted-correlation identification and cutoff
obstruction; it closes none of those three quantitative or RH obligations.
