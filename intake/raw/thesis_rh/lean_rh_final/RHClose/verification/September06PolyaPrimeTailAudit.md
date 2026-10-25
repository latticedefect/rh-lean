# Strong PNT and the Pólya prime-tail candidate (2026-09-06)

## Status

This is a source and normalization audit.  No Lean, Lake, MCP, or build process
was run.  The prime-tail limit below is an unproved candidate, not an imported
theorem and not an RH result.

## What the vendored Strong PNT source contains

The separate repository is vendored at
`thesis_final/14_number_theory/rh_proof/refs/strongpnt`.  Its Git evidence is:

- branch `main`, local `HEAD` and `origin/main` both
  `2f5835c322314f55f1026ec2f139d704b7c45c69`;
- commit date `2025-09-10T22:49:57+02:00`, subject `Let there be light`;
- `StrongPNT/PNT5_Strong.lean` SHA-256
  `39791eb009badf1dac198e3ebc58a3fc2390d131c610f9c738896ee2f6ffe32d`;
- `git status` shows the Lean sources unchanged from that commit.  The only
  working-tree change is `lake-manifest.json`, discussed below.

`StrongPNT/PNT5_Strong.lean:5911-5914` proves the source theorem

```lean
theorem Strong_PNT : exists c > 0,
  (psi - id) =O[atTop]
    fun x : Real => x * exp (-c * (log x) ^ (1/2 : Real))
```

where `ChebyshevPsi` is defined at lines 42-43 as the finite sum of the von
Mangoldt function.  The proof starts from `SmoothExistence`, combines
`SmoothedChebyshevClose`, `MellinOfSmooth1cExplicit`, the zero-free-region
inputs, and the five contour bounds `I1Bound` through `I5Bound`; its declared
dependency summary appears at lines 6593-6595.  The file ends with
`#print axioms Strong_PNT` at line 6599.

The direct import chain is:

- `PNT5_Strong` imports `PrimeNumberTheoremAnd.ZetaBounds`,
  `PrimeNumberTheoremAnd.ZetaConj`, six Mathlib modules, and
  `StrongPNT.ZetaZeroFree`;
- `ZetaZeroFree` imports `PNT4_ZeroFreeRegion` plus Mathlib and
  `PrimeNumberTheoremAnd` analytic files;
- `PNT4_ZeroFreeRegion` imports `PNT3_RiemannZeta` and `Z0`;
- `PNT3_RiemannZeta -> PNT2_LogDerivative -> PNT1_ComplexAnalysis`, while
  `Z0` also imports `PrimeNumberTheoremAnd.ZetaBounds`.

An exhaustive text search found no `sorry`, `admit`, or added `axiom`
declaration in the seven files under `StrongPNT/`.  The relevant directly
imported `PrimeNumberTheoremAnd` analytic source files in the present corpus
also produced no such text hits.  This is useful source evidence, but it is not
an axiom audit of the elaborated declaration.

There are no `.olean` or `.ilean` files, saved build logs, or captured output
of `#print axioms Strong_PNT` in the vendored repository.  Its GitHub workflow
does invoke `leanprover/lean-action` and `checkdecls`, and the source contains
`\leanok` blueprint markers.  Without a saved successful run for this exact
commit, these do not replace a local artifact and axiom receipt.

## Version and reuse boundary

The committed StrongPNT environment uses Lean `v4.21.0`.  Its committed
manifest pins:

- Mathlib commit `308445d7985027f538e281e18df29ca16ede2ba3`;
- `PrimeNumberTheoremAnd` commit
  `47f29a1e5a4fe1daf5c3f8c5fc8408626e95fda5`;
- exact commits for `checkdecls`, `doc-gen4`, and inherited dependencies.

The active `thesis_final/16_riemann_hypothesis/lean_rh_final` project uses
Lean/Mathlib `v4.28.0`.  A separate sibling project lake file explicitly
excludes StrongPNT because of the Batteries/String API conflict
(`thesis_final/14_number_theory/rh_proof/lean/lakefile.lean:20-25`); that file
does not configure the active project.  The prior port record at
`thesis_final/14_number_theory/rh_proof/TODO.md:289-304` says a
v4.28 dependency update succeeded after removing an unused dependency from the
early files, but `PNT1_ComplexAnalysis` then had 18 API errors.  Those included
renamed continuity lemmas, a changed `derivWithin` API, a removed convexity
argument, a changed tangent-cone shape, and tighter simplification behavior.

The vendored working `lake-manifest.json` currently reflects that incomplete
v4.28 experiment: it points to Mathlib v4.28, omits the original direct
StrongPNT dependencies, and conflicts with the unchanged v4.21 toolchain and
lake file.  It is not evidence that StrongPNT builds on v4.28.  There is no
`.lake` directory there.

To reuse `Strong_PNT` in the current kernel one must therefore:

1. reconstruct the committed v4.21 environment in an isolated checkout for an
   independent provenance check, preserving the present modified vendored
   manifest in place, and capture the full build plus `#print axioms Strong_PNT`
   output;
2. port the transitive StrongPNT chain to v4.28, or add a maintained v4.28 fork
   as a dependency; old `.olean` files cannot be imported across Lean versions;
3. reconcile the expected `PrimeNumberTheoremAnd` revision with the current
   in-tree version and repair API changes without introducing axioms or
   `sorry`;
4. run the current project's selected-file, complete axiom, and guarded MCP
   checks under the recovery resource rules.

A targeted port of only the final theorem is not small: its proof uses the
zero-free-region and contour-bound chain.  A separate current-tree candidate is
`PrimeNumberTheoremAnd.Consequences.WeakPNT''`
(`Consequences.lean:104-115`), which states `psi ~ id` and is mathematically
strong enough for many smoothed limits.  It cannot presently be treated as a
clean substitute without an axiom audit: its proof passes through
`WienerIkeharaTheorem'`, and `PrimeNumberTheoremAnd/Wiener.lean:321-343`
contains two `sorry` proofs used by the Fourier-decay infrastructure.  The
dependency reachability should be confirmed by an actual axiom print before
using it in this route.

## Prime-tail normalization

Define, only as a mathematical candidate,

```text
q_prime(w) =
  [sum_n Lambda(n)/sqrt(n) * (Phi(w-log n)+Phi(w+log n))]
  / [4 cosh(w/2)].
```

For `w -> +infinity`, replace the von Mangoldt measure by `dx`.  The main
minus-shift term becomes

```text
integral x^(-1/2) Phi(w-log x) dx
  = exp(w/2) * integral_{-infinity}^w exp(-v/2) Phi(v) dv,
```

after `v=w-log x`.  The plus-shift term becomes

```text
exp(-w/2) * integral_w^infinity exp(v/2) Phi(v) dv.
```

The exact current normalization is available at
`RHClose/PolyaCutoffMoments.lean:31-42`:

```lean
poleMoment_Phi : poleMoment Phi = 1 / 4
```

and `poleMoment Phi` is
`integral Phi(v) * exp(-v/2) dv`
(`RiemannHypothesis/WeilForm.lean:76`).  Evenness of `Phi` gives the same value
with `exp(v/2)`.  Hence the continuous main term is asymptotic to
`exp(w/2)/4`, while

```text
4 cosh(w/2) ~ 2 exp(w/2).
```

The predicted ratio is therefore exactly `(1/4)/2 = 1/8`.  The factor in the
candidate is consistent with the accepted weighted-energy normalization.

## Missing analytic suppliers

Strong PNT does not by itself prove this convolution limit.  A formal proof
still needs:

1. an Abel/Stieltjes summation lemma converting the finite von Mangoldt sum
   against `x^(-1/2) Phi(w-log x)` into its `dx` main term and PNT error;
2. uniform control of the derivative of this `w`-dependent weight;
3. a compact-`v` argument on which `x=exp(w-v)` tends uniformly to infinity,
   followed by weighted tail bounds using the two endpoint integrals of
   `Phi`;
4. control of the small-`x` endpoint, floors, prime powers, and the separate
   plus-shift sum;
5. a summable majorant or a quantitative split proving that the PNT error,
   after division by `exp(w/2)`, tends to zero.

The strong error term should make item 5 tractable: on a fixed compact
`v`-range it contributes an `exp(-c sqrt(w-O(1)))` factor.  The super-exponential
Pólya tails can then handle the complementary ranges.  Weak PNT should also be
enough in principle if accompanied by a uniform linear Chebyshev bound and a
tightness argument, but the current weak-PNT proof provenance is not yet clean.

Finally, even a proved `q_prime(w) -> 1/8` would only explain why unbounded
prime translations repair the tail defect seen in the finite-cutoff probe.  A
pointwise asymptotic exit rate is not a Poincare inequality for arbitrary even
windows.  The remaining global step would still require a path/comparison or
coercivity argument that controls variance on the central region and its
coupling to both tails.
