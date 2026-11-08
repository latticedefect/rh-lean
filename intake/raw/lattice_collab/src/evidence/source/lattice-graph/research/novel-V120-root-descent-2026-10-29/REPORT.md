# V120: partial desert branches at every root degree

The binary desert-fiber theorem now extends to every positive integer d,
including 2,4,8,16,24. The original all-degree full-family averaging was
already proved and is reused unchanged. These are additional structural
proofs on the project's desert objects; no RH bound is claimed.

## Lean results

| Result | Exact endpoint |
| --- | --- |
| Unique integer fibers n=q_r*m^d with the exact cutoff m^d<=N/q_r | `RootFibers.lean`: `residueFiber_unique`, `partial_root_fiber` |
| Arbitrary-weight reindexing and all-residue complex-power decomposition | `RootFibers.lean`: `partial_root_fiber_sum`, `partial_root_family_scaled` |
| Kernel clock at t/d, inner shortened sum at the original t | `RootFibers.lean`: `residueKernel_critical_clock` |
| Literal outside-prime averaging, preserving arbitrary weights | `ActualPartialAverage.lean`: `partial_root_weighted_average`, `partial_root_cpow_average` |
| Complementary residues, exact integer carries and mixed-radix refinement | `ResidueAlgebra.lean`: `residueKernel_complement`, `residueKernel_mul`, `residueKernel_refinement` |
| Actual partial-family bilinear identity retaining both shortened sums | `ResidueAlgebra.lean`: `partial_root_family_bilinear` |
| Actual finite-cut coefficients are real and restore the full exponent | `discovery/CutCoefficients.lean`: `rootCutCoefficient_im`, `rootCutCoefficient_clock` |

In the bilinear identity, let P_r be the product of primes with nonzero
residue and Z_r(s) the exact sum over m^d<=N/q_r. Then

    sum_ε F_ε(N,s/d)^2 = d^|D| sum_r P_r^(-s) Z_r(s) Z_-r(s).

For d>2 the two cutoffs need not coincide. No average over height is taken.
The integer cutoff conditions are preserved; their rounded maximal indices
are not asserted to have an exact continuous product.

## Discovery and remaining bridge

The central-cut object retains ordered factors a,b<=N with a*b=k^d and the
outside-D exponent conditions, weighted by the root color of a. Its reality
and exact full-height factor k^(-s) are Lean-proved. The identification of
the **full one-step shifted family correlation** with the sum of these
coefficients remains paper-level. It is distinct from the unshifted bilinear
identity already proved above.

The external integer calculations compare two implementations in cyclotomic
quotient rings: 640 exact coefficient comparisons and 35 symbolic-log
Mangoldt checks. Root independently reran both; outputs matched. These
calculations are discovery evidence, not Lean proofs. The derivations and
scope are in `discovery/CARRY_CORRELATION.md`.

One proposed shortcut fails: negative prime coefficients need not remain
negative on prime powers, and coefficient projection introduces composite
terms above the cutoff. Thus the boundary correction cannot be discarded.
The report does not promote sampled coefficients or paper formulas to
universal Lean theorems.

## Verification

`sh check-all.sh` rebuilt all six modules and the central audit in a fresh
directory, with no errors or warnings. The 67 named definition/theorem audits
use only `propext`, `Classical.choice` and `Quot.sound`; eight declarations
are unchanged prior inputs. Counts describe audit coverage, not discoveries.
No admissions, custom axioms, native-decision shortcuts or raised proof
limits are used.

Independent semantic reviews cover the actual fibers, outside averaging,
root algebra and finite-cut coefficient. The discovery worker additionally
reviewed the other worker's and root's frozen modules. See `VALIDATION.json`
and run `python3 verify.py --check-only` for saved evidence verification.
The earlier all-source audit remains immutable; this release records the
new sources and verifies every earlier inventoried Lean source is unchanged.

## Exact next action

First formalize the full shifted-correlation-to-cut-coefficient identity,
including its finite factor-pair reindexing and original height. Then test
for an independent constraint on the resulting boundary terms that retains
every prime power and the original taper. A formal projection that merely
recovers the same unknown Mangoldt sum is not a bound.

The uniform octavian transfer, the original every-height signed bound, and
the exact implication to RH remain separate open obligations. None is closed
by this structural release.
