# Golden-prime Banach/Ricci closure receipt — 2026-09-13

## Result

The Banach idea gives a valid new sufficient route to RH, but it has not yet
proved RH. The new Lean module works with the exact discrepancy already
isolated by the complete golden-prime wave:

\[
d_k=
 \operatorname{primeWaveGram}(P_k)-
 \operatorname{goldenPolyaCutoffResidual}(P_k).
\]

This is the actual complete-\(Q\le P_k\) graph-to-analytic error, not a proxy
norm and not a single-fiber observable. Its Lean definition is
`lean_rh_final/RHClose/BanachResidualClosure.lean:51-62`.

Three successively sharper closure interfaces now compile.

1. **Uniform scalar contraction.** If, for each window, there is one
   \(0\le\kappa<1\) such that

   \[
   |d_{k+1}|\le \kappa |d_k|
   \]

   at every golden rung, then \(d_k\to0\). The geometric-series proof is
   `BanachResidualClosure.lean:27-49`; the complete golden-family interface is
   `:64-84`; and the resulting theorem to RH is `:86-111`.

2. **Literal Banach self-map.** If the discrepancies are iterates of a single
   strict contraction \(T:\mathbb R\to\mathbb R\), and \(T(0)=0\), then the
   preceding uniform contraction follows. Requiring \(T(0)=0\) is essential:
   Banach alone supplies a unique fixed point, but without this identity it
   could be a nonzero residual. The interface and proof are
   `BanachResidualClosure.lean:113-169`.

3. **Complex-time Ricci scaling.** If the real complex-time advance from rung
   \(k\) to rung \(k+1\) is \(\Delta_k\), with a uniform lower bound
   \(\Delta_k\ge\delta>0\), and the *whole discrepancy* is covariant under the
   fiber scale,

   \[
   d_{k+1}=e^{-\Delta_k}d_k,
   \]

   then \(e^{-\delta}<1\) is the Banach constant. Lean proves this implication
   and the resulting RH theorem at `BanachResidualClosure.lean:171-230`.

The last version is the precise stitch between the already formalized
complex-time fiber scaling and the global golden-prime limit. It isolates the
new mathematical target as a covariance identity, rather than treating
"Ricci flow contracts" as if it automatically acted on the RH discrepancy.

## Why the existing Pólya contraction is not yet the supplier

`lean_rh_final/RHClose/PolyaContraction.lean:4-21` explicitly proves a Markov
normal-contraction property. Its pointwise result contracts the jump after
replacing a window \(f\) by \(\eta\circ f\)
(`PolyaContraction.lean:46-85`), and its final theorem contracts the full Pólya
energy under the same replacement (`:200-209`).

That acts in **window-amplitude space**. The required new theorem acts in
**golden-level space**, comparing the same window's discrepancy at \(P_k\) and
\(P_{k+1}\). Iterating a scalar shrinkage of \(f\) only drives the window to
zero; it does not establish the needed level transition. The window
definition itself contains smoothness, evenness, and support but no fixed
amplitude normalization (`RiemannHypothesis/WeilForm.lean:60-70`), so this
amplitude iteration would have the trivial zero window as its endpoint.

Therefore `PolyaContraction` is compatible with the proposed route, but it
does not prove `GoldenPrimeWaveRicciScalingMatch`.

## Exact remaining obligation

For every window, construct the level-dependent Hecke inner products, vectors,
and coefficients already appearing in `GoldenPrimeWaveResidualMatch`, and
then prove both:

\[
\Delta_k\ge\delta>0,
\qquad
d_{k+1}=e^{-\Delta_k}d_k
\quad\text{for every }k.
\]

The first inequality is a uniform noncollapse/positive-time statement. The
second is the hard global arithmetic-geometric covariance law. Existing
Fricke and Ricci-fiber results establish reciprocal scale on the geometric
fiber, but no current theorem transports the complete all-\(Q\) Hecke Gram and
the Pólya cutoff residual together with this exact multiplier.

This route does not require Deligne-circle input. It does not assume Weil
positivity or RH inside the reduction. But proving the covariance identity
would itself be an RH-strength result, because the compiled theorem then closes
RH.

## Lean verification

Commands run from `thesis_final/16_riemann_hypothesis/lean_rh_final`:

```text
LEAN_NUM_THREADS=2 lake build RHClose.BanachResidualClosure
LEAN_NUM_THREADS=2 lake build RHClose.verification.September13BanachResidualClosure
```

Both builds completed successfully: 8412 and 8413 jobs respectively. The
verification file prints eleven selected declarations. Every one reports
only:

```text
[propext, Classical.choice, Quot.sound]
```

No selected new declaration reports `sorryAx`. The large dependency graph
does replay warnings from older unrelated modules containing `sorry`; this
receipt makes no claim that the entire RHClose import graph is axiom-free.

Verification source:
`lean_rh_final/RHClose/verification/September13BanachResidualClosure.lean:1-13`.

## Status

- **Lean-proved:** uniform contraction of the exact discrepancy implies its
  vanishing limit and hence RH through the existing golden residual-match
  theorem.
- **Lean-proved:** a genuine strict self-map with fixed point zero supplies
  that contraction.
- **Lean-proved:** uniform positive complex-time steps plus exact Ricci-scale
  covariance supply the contraction factor \(e^{-\delta}<1\) and hence RH.
- **Open:** construction of the arithmetic level-transition/Ricci action and
  proof that the entire complete-wave discrepancy obeys the covariance law.
- **Conclusion:** this is a sharper proof path, not a proof of RH.
