# Brandt class remainder on Pólya edge vectors — 2026-09-19

`RHClose/ClassBoundPolynomial.lean` and `RHClose/BrandtPeterssonEdgeError.lean`
are selected-file checks. Each was run with the command shape:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtPeterssonEdgeError.lean
```

Both exited 0. All twelve printed declarations across the two files depend
only on `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

The finite reduced-form census gives, unconditionally,
`H(N) <= N(2N+1)` and
`classBound(N) <= (4N+1)^2(8N+1)`. The latter feeds a coarse polynomial
bound on `classProductBound(m,n)` of degree five in `mn`, sharpened to
`225(mn)^5` for positive indices. No general
Kronecker--Hurwitz identity was assumed.

The file reuses `BrandtMassLink.waveTraceProduct_eq_massInner_add_class`,
`BrandtSerreTrace.abs_classTerm_le`, and
`GlobalPeterssonLift.abs_error_contraction_le`. Under a supplied
`EichlerTraceTower`, for positive indices coprime to its level it proves

```text
|Tr(T_m T_n) - (p-1)/12 * massInner(m,n)| <= classProductBound(m,n),
|12/(p-1) * Tr(T_m T_n) - massInner(m,n)|
    <= 12/(p-1) * classProductBound(m,n).
```

`classProductBound(m,n)` is a finite sum of level-independent Hurwitz-class
majorants. Pairing the second inequality with the explicit real `L²` Pólya
edge vectors gives the finite moving-support bound

```text
|Σ_{m,n<p} normalizedBrandtError_p(m,n) * inner(e_m,e_n)|
 <= Σ_{m,n<p} 12/(p-1) * classProductBound(m,n)
                     * norm(e_m) * norm(e_n).
```

The checked theorem `edgeError_tendsto_zero_of_weighted_summable` proves
the moving-support class-error contraction tends to zero along any cofinal
sequence of supplied Eichler trace towers, **conditional on** the one
explicit analytic series `Σ_n n^5‖e_n‖ < ∞`. It uses the finite bound
`2700/(p-1) * (Σ_{n<p} n^5‖e_n‖)^2` and the existing `sum_le_tsum` API.
The separate `PolyaWeightedJumpRapidTail.summable_pow5_primeEdge_norm`
now discharges that analytic hypothesis for every genuine window. Thus
`edgeError_tendsto_zero_of_eichler_tower` proves the moving-support
class-error contraction vanishes **conditional only on the supplied cofinal
Eichler trace tower**. The earlier `summable_fullWeightedPrimeTerm` alone
would not have sufficed; the rapid shifted-jump proof is essential.
The all-level Eichler trace tower, Plancherel normalization of prime-power
teeth, archimedean horizon limit on the same carrier, and variance limit
remain separate obligations.

## Existing-source route for the remaining analytic series (not Lean-checked)

`RiemannHypothesis/PolyaKernelSchwartz.lean:920` proves two-sided
super-exponential decay of `Phi`; `RHClose/DeBruijnNewman.lean:105` already
uses that decay to absorb arbitrary Gaussian/exponential factors. For a
window supported in `[-R,R]` and `u > 2R`, the integrand defining
`weightedJump Phi f u` is supported only where `w` or `w+u` lies in that
fixed interval. At the other endpoint, `|w|` or `|w+u|` is at least `u-R`.
The existing decay should therefore yield, for every chosen `A`, a
window-dependent bound `weightedJump Phi f u <= C_A exp(-A u)`.

Taking `u=log n`, `A=15`, and the existing
`ArithmeticFunction.vonMangoldt_le_log` would make
`n^12 * ‖e_n‖²` summable. Cauchy--Schwarz with `Σ n^(-2)` would then give
`Σ n^5‖e_n‖ < ∞`, discharging the sole analytic hypothesis of
`edgeError_tendsto_zero_of_weighted_summable`. This is a pen-and-paper
estimate and a specific Lean work order, **not** a compiled theorem. The
older 175b room measurement used ordinary autocorrelation with an offset
error; the registered 175c correction has no saved source/receipt; neither
may be substituted for this weighted-jump tail proof.
