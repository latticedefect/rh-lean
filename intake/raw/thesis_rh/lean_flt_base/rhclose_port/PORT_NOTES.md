# RHClose consumer source port

This directory is an isolated source copy of the project-local transitive
imports of `RHClose.ClippedGlobalClose` and the seven fixed-pair/Ihara/Ricci
modules listed below from `lean_rh_final`. It contains 746
copied Lean modules. `SOURCE_MANIFEST.tsv` records each absolute origin path,
the origin SHA256, the port SHA256, and whether the copy was adapted.

743 copied modules are byte-identical. Two ports import `FLTBase.Tower` and
remove only declarations supplied there under the same namespaces and fields:

- `RHClose/HeckeLOperator.lean`: `HeckeTower` and `photon`.
- `RHClose/InvoluteQToP.lean`: `InvolutedHeckeTower` and
  `HeckeEichlerMetric`.

The third adaptation updates only an obsolete Mathlib 4.28 import:
`ClassicalRH/Confluence/ClassNumberComb.lean` imports
`Mathlib.NumberTheory.ArithmeticFunction.Misc`, which defines the used
`sigma_one_apply` in this checkout, in place of the removed aggregate module
`Mathlib.NumberTheory.ArithmeticFunction`.

`RHClose/SSCarrierClose.lean` is new. It instantiates the existing
`ClippedGlobalClose` consumer with `SSCarrier.ssH`, `lvl`, `towerSeq`, and
`metricSeq`. The coefficient map and its coherent-trace and orientation-energy
limits are still explicit hypotheses. It adds no arithmetic or analytic
closure claim.

The copied modules import only project-local modules in this directory,
Mathlib, Batteries, Lean, and the two deliberate `FLTBase.Tower` imports.
The dependency scan includes `public import`, `private import`, `meta import`,
and `import all`, with nested comments and strings excluded.
No compiler or Lake build was run while preparing this port. The original
`lean_rh_final` sources were not changed. Compilation is a separate check;
source preparation and import resolution do not establish that this port
elaborates on Lean 4.33.

## September 25 fixed-pair and operator extension

The isolated source cone now includes `RHClose.TwistedHorizonFixedPairLimit`,
`RHClose.TwistedVFixedPairLimit`, `RHClose.WardVClassBound`,
`RHClose.WardTraceBound`, `RHClose.MovingDoubleSumConvergence`,
`RHClose.RicciPhotonProjection`, and `RHClose.IharaRicciOperator`. Their
transitive local imports required 19 additional byte-identical source copies.
The three existing adaptations and the new `RHClose.SSCarrierClose` endpoint
were preserved. A read-only `tools/check_bridge.py --plan` over all seven
targets reported 741 selected/missing modules and zero unresolved imports.
This is a static import check only; these seven ports have not been compiled
under Lean 4.33.

## Reproducible check

From `lean_flt_base`, run:

```sh
python3 tools/check_bridge.py --memory 12288 RHClose.SSCarrierClose
```

The checker uses the pinned Lean 4.33 environment, one Lean process with at
most two workers, and a 12 GiB memory cap. It compiles selected targets and
missing imports directly, reuses available package objects, and does not run
`lake build` or fetch dependencies. Per-module source hashes, commands, exit
codes, and log paths are recorded in `receipts/bridge_2026_09_25/runs.jsonl`.
The endpoint prints its own axiom dependencies and those of the carrier
fields. Those reports must be inspected before describing it as verified.

The first carrier-dependency attempt at 6 GiB exhausted Lean's memory in
`Definitions.Def_WeierstrassCurve_DivPolyMulFormula`. The same dependency
passed on the serialized 12 GiB retry. The carrier dependency run passed 205 modules at the 12 GiB cap, then was
interrupted deliberately to use the single compiler lane for targeted
Ihara/Ricci and Ward-bound proofs in the existing RH environment. The
interrupted module has exit code -2 in the receipt. The carrier and consumer
remain unverified; no final axiom report has yet been obtained.

## Exact remaining analytic obligations

The new endpoint uses one linear coefficient map in both hypotheses of
`ClippedGlobalClose.ClippedCompleteWaveLimits` (lines 38–55 of that source).
The existing suppliers do not yet discharge these two hypotheses:

- `HouseholderHorizonLift` gives a finite normalized V-trace covariance
  identity with a class-error term (line 528), while `LowerHorizonVariance`
  gives a covariance limit with fixed cutoff and smoothing (lines 280–307).
  These statements do not yet give a moving-support coherent limit.
- `CoherentHouseholderSplit` gives a finite sum of coherent and difference
  squares (lines 142–151). `CuspVOrientation` in the original RH project
  makes the difference packet's lower-prime-power correction explicit
  (lines 152–174). Neither supplies its required energy limit.
- `TwistedCuspSynthesis` in the original RH project supplies a prime-energy
  limit for a different, Hilbert-valued packet and assumes an
  `EichlerTraceTower`. `SSCarrier` constructs the tower and metric but does
  not construct this trace-formula structure. `TwistedHorizonResidual` has
  an iterated limit for a different residual.

Thus the source connection supplies the arithmetic carrier and cofinal
sequence. It does not replace either same-coefficient limit by a theorem
about a different packet, and it does not assert unconditional RH.


## Trace-contract counterexample found during the connection attempt

The original `BrandtEichlerTrace.levelHurwitz` uses
`H(D) * (1 - Jacobi(-D,p)) / 2` for every positive discriminant. That
omits the local case in which the prime divides the quadratic order's
conductor. The unrestricted `EichlerTraceTower` target therefore cannot
be assumed to hold for the actual supersingular tower.

The exact rational probe `tools/check_eichler_trace_contract.py` reproduces
the original finite sums, with their literal bounds and reduced-form
weights. Its receipt is `receipts/bridge_2026_09_25/eichler_trace_contract.json`:

| Outer prime | Good prime index | Current formula | Rank-one Ward trace |
| --- | --- | --- | --- |
| 5 | 19 | 65/3 | 20 |
| 7 | 37 | 121/3 | 38 |

These are exact computations, independently reproduced, not Lean proofs.
For the first case, the three reduced forms of discriminant -75 are
(1,1,19), (3,3,7), and (5,5,5), with weights 1, 1, and 1/3.
The carrier rank formula gives rank one at these two levels, and its
prime Ward law fixes the corresponding traces to index+1.

Hatcher, *Heights and L-Series*, pp. 538–539, defines the conductor-sensitive
modified Hurwitz invariant before giving the Brandt trace formula:
https://doi.org/10.4153/CJM-1990-028-x . This finding concerns the unrestricted
trace-formula target; `SSCarrierClose` does not assume that target.

The fixed-index route may use a bounded formula instead: `4N < p^2`
excludes the conductor-divisible case for every positive discriminant in
that trace. For products with both teeth at most B, p>2B suffices.
A moving-support argument would then need a separate uniform tail bound.
`RHClose/WardTraceBound.lean` in the RH project now proves the raw
normalized trace-product polynomial bound from nonnegativity, Ward row
sums, and a normalized rank bound alone. It does not prove the fixed-index
limit or the full tail-to-limit argument.
