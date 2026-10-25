# Pólya prime tails and quantitative Abel summation — 2026-09-06

RH remains unproved. This continuation targets the arithmetic needed for
moving prime tails while preserving the actual Pólya kernel and jump weights.

## Verification status

Six additive modules are accepted: `PolyaPrimeNumberTheorem` (2 public
declarations), `PolyaContinuousPrimeTail` (5), `PolyaPrimeEscape` (9),
`PolyaPrimeBlocks` (6), `PolyaPrimeAbel` (2), and `PolyaPrimeAbelBound` (2).
All 26 declarations passed warning-free selected checks and the isolated
combined axiom audit, using only `propext`, `Classical.choice`, and
`Quot.sound`. All 18 actual guarded MCP requests passed across three sessions;
all sessions exited zero, with complete diagnostics and no verification
warnings. Root's final host process check found no Lean or Lake process.

The six Gate imports and 26 queries match the passed isolated audit. The full
Gate/project was not built. Exact source/cache/receipt hashes and the recovery
copy are recorded in:

- `verification/September06PolyaPrimeTail.accepted-manifest.json`.
- `verification/September06PolyaPrimeTailRecovery/manifest.json`.
- `verification/September06PolyaPrimeTailAxioms.json` and `.out`.
- `verification/September06PolyaPrimeTailAnalytic.safe-mcp.json` (7 requests).
- `verification/September06PolyaPrimeTailArithmetic.safe-mcp.json` (8 requests).
- `verification/September06PolyaPrimeNumberTheorem.safe-mcp.json` (3 requests).

## A current-version PNT supplier was found

`PolyaPrimeNumberTheorem.lean` checks the exact statements of two existing
project results:

```
psi(x)/x -> 1
psi(x)-x = O(x/log(x)^2).
```

Both have complete axiom reports using only `propext`, `Classical.choice`,
and `Quot.sound`. The second is supplied by the existing MediumPNT chain.
These are audited reexports, not new proofs of PNT.

This resolves the previous audit's uncertainty about imported `sorry`
reachability for these exact declarations. A file containing an unrelated
`sorry` does not imply that a given theorem uses it. The older StrongPNT
repository still has its version/porting issues, but this continuation does
not need that port to obtain the displayed PNT bounds.

The first two direct MCP probes returned standard-only axioms but triggered
the guard's source-scan warning for a `local notation` in the original file.
They are preserved as rejected audit runs. The small explicit-statement
wrapper then passed selected compilation, complete diagnostics, and both
theorem checks with no warnings. No guard condition was disabled.

## Analytic and arithmetic statements

`PolyaContinuousPrimeTail.lean` defines the actual continuum integral

```
Qcont(w) = integral_{u>0} exp(u/2) [Phi(w-u)+Phi(w+u)] du
           / [4*cosh(w/2)].
```

It proves genuine integrability, the affine change-of-variable decomposition

```
numerator = exp(w/2)*integral_{v<=w} exp(-v/2)*Phi(v) dv
          + exp(-w/2)*integral_{v>w} exp(v/2)*Phi(v) dv,
```

and `Qcont(w) -> 1/8`. The proof uses the accepted pole moment `1/4` and
integral exhaustion. It does not identify this continuum integral with the
discrete prime sum. A global `Qcont<=1/8` theorem is not included.

`PolyaPrimeEscape.lean` defines the actual individual rate

```
r_n(w) = [Lambda(n)/sqrt(n)] * [Phi(w-log n)+Phi(w+log n)]
         / [4*cosh(w/2)].
```

It proves nonnegativity, Phi's right-tail limit, and `r_n(w)->0` for every
fixed n, hence `sum_{n in S} r_n(w)->0` for every fixed finite S. This is a
rate statement. It neither proves the full truncated energy has zero gap nor
permits S to grow with w inside that same limit theorem.

`PolyaPrimeBlocks.lean` packages the finite von Mangoldt mass in
`(floor(a*exp(w)),floor(b*exp(w))]`, identifies it with the exact difference
of the two psi endpoints, and proves

```
blockMass(a,b,w)/exp(w) -> b-a,     0<a<b,
```

with the eventual lower bound `(b-a)*exp(w)/2`. This gives moving prime mass;
the Pólya weight still has to be inserted.

`PolyaPrimeAbel.lean` proves the exact finite discrepancy identity for C1 f,
`0<=a<=b`, and `f(a)=f(b)=0`:

```
sum_{floor(a)<n<=floor(b)} f(n)*Lambda(n) - integral_(a,b] f(t) dt
  = -integral_(a,b] f'(t)*(psi(t)-t) dt.
```

`PolyaPrimeAbelBound.lean` proves an actual quantitative consequence of PNT:
there exist C>0 and A>1, independent of f,a,b, such that for A<=a<=b and every
C1 f vanishing at the endpoints,

```
|discrepancy| <= C/(log(a))^2 * integral_(a,b] t*|f'(t)| dt.
```

The supplied-bound lemma and the theorem discharging that bound from PNT are
separate. The final theorem discharges the PNT estimate; its constants are
uniform in the test function and interval.

## Next bridge and its limits

The driver derivation applies this bound to
`H_w(x)=x^(-1/2)*F(w-log x)` for one fixed smooth compact F. It predicts

```
|exp(-w/2)*sum Lambda(n)/sqrt(n)*F(w-log n) - poleMoment(F)|
 <= C/(w-R)^2 * integral exp(-v/2)*|F(v)/2+F'(v)| dv.
```

That substitution, support/endpoint proof, and its limit are not yet
formalized here. The written derivation and an independent Sol review are
saved separately. The useful quantifier order is to fix a Pólya cutoff first,
then let w grow, then use a finite prime cutoff N(w) large enough for its
translated support. One must not promote a fixed-finite-set limit into a
growing-cutoff statement.

This could supply finite-rate lower approximations approaching `1/8` without
assuming pointwise summability of the full prime rate. A real-valued full
`tsum` requires a separate summability proof. Even a proved rate lower bound
does not bound the energy from below: destination values in
`(f(w)-f(w+log n))^2`, the central region, and the archimedean contribution
still require a quantitative path or operator comparison with the sharp
constant.

The next bounded assignments are:

1. Define the compact moving weight on all real x, and prove its global C1
   extension, positive-domain derivative, support, and endpoint values.
2. Prove the logarithmic change of variables for its main integral and
   weighted absolute derivative integral, with genuine integrability.
3. Apply the accepted uniform Abel bound to obtain the fixed-compact-weight
   limit, then use the accepted Pólya cutoffs for the finite-rate epsilon
   statement. Keep the energy comparison as a separate unsolved target.

The packing/billiard route remains available if it supplies that comparison
or an independently positive form with a proved energy-preserving map. No
physical identification has been assumed in these modules.

## Numerical evidence and records

The new single-thread probe uses 81 points in `[0,5]`, prime-power cutoff at
most 8192, and one-dimensional arrays. On these samples the truncated prime
rate and continuum rate approach `1/8` from below, with no sampled oscillation.
For example, at w=5 they are approximately `0.124163350` and `0.124163394`.
The cutoffs needed to approximate the reference grow with `exp(w)`.

These calculations have no certified prime-tail or quadrature errors and
provide no uniform spectral lower bound. Their roles are checking
normalization and identifying a scaling issue.

Records:

- `verification/September06PolyaPrimeRateProbe.py`, `.json`, `.out`.
- `verification/September06PolyaPrimeRateAudit.md`.
- `verification/September06PolyaMovingWeightDerivation.md`.
- `verification/September06PolyaMovingWeightReview.md`.

Root drives research and reviews; GPT-5.6-Sol agents prepare and check bounded
modules. Lean is serialized, with no dependency or full-project build. The
fixed-prime module's initial 4096 MiB import failed; its documented 6144 MiB
retry reuses accepted positivity instead of duplicating the proof. Analytic
and combined audits used 6144 MiB; PNT and arithmetic used 4096 MiB. There was
one CLI at a time, with no CLI/MCP overlap and at most two MCP file workers.
All three Sol agents returned their compiler lanes. Chapter 4 and all nine
proof sources from the preceding two accepted swings retain their hashes.
Successful and failed attempts are preserved separately.
