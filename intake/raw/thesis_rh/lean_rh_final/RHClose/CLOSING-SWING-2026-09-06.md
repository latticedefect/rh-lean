# Closing attempt after the shell/entropy audit — 2026-09-06

The user asked to return to Lean and take a swing at the close. RH is not
proved. This note records the actual target, an accepted Lean obstruction to
the current point-sample transfer, and the normalization a replacement must
preserve. The translated-window construction below remains a paper
calculation; it has not supplied the closing bound.

## Exact closing target

`RiemannHypothesis.GroundState.groundState_iff_rh` consumes

```
∀ x > 1, ∀ g, IsWindow x g →
  kappa x * (∫ w, g w ^ 2) ≤ energy x g
```

with `energy = 2*poleMoment² + levyEnergy + combEnergy` and
`kappa = 2*combMass - archKernel 0`.
`RHClose.ArchDominance.rh_iff_archDominatesComb` removes the cancellation
between the two occurrences of `combMass` and gives the equivalent target

```
2 * primeComb x g ≤
  2 * poleMoment g ^ 2 + levyEnergy g
    + archKernel 0 * (∫ w, g w ^ 2).
```

Nonnegativity of the graph or quaternion-shell Dirichlet form does not yet
give this coercive lower bound. The new finite certificate identifies the
edge weights arithmetically; it supplies neither the map from windows nor
the required lower bound on their images.

The other exact gate, `WidthInduction.StepCondition x1 x2`, demands both
nonnegative flank energy and a Cauchy–Schwarz inequality for the **Weil**
bilinear cross term after a cutoff. A Cauchy–Schwarz inequality for a graph
form cannot be substituted without identifying these two forms. Using
Weil positivity to obtain its own cross-term inequality is circular.

## A concrete test of an existing candidate map

The actual definitions in `RiemannHypothesis/BrandtTowerWitness.lean` are

```
cCoef g m = Λ(m) * m^(-1/2) * g(log m)
Zmat = Σ cCoef g m • Tm(m)
Q5 = 12/(p-1) * (Tr(signOp ∘ Zmat²) - eCoef²).
```

The Weil prime term instead uses `autocorr g (log m)`, where
`autocorr g t = ∫ w, g(w) g(w+t)`.

Set `L = log 2 > 0`. Take the standard even nonnegative smooth bump centered
at zero with inner radius `5L/8` and outer radius `3L/4`. It is a window at
`x = 4`, since `log 4 / 2 = L`. Every `g(log m)` vanishes for `m ≥ 2`, and
the `m = 1` coefficient vanishes because `Λ(1) = 0`. Thus every coefficient,
every `Zmat`, `eCoef`, and `Q5` is zero, regardless of the Brandt level.

But `g(-L/2) g(L/2) = 1`. The integrand defining `autocorr g L` is
continuous, compactly supported, and nonnegative, so its integral is
strictly positive. The `m = 2` contribution makes `primeComb 4 g > 0`.

Consequently the proposed form `Q5 + arch/pole side` cannot converge to the
Weil form on this window: it is constantly the arch/pole side, while the
Weil form is strictly smaller. Comparing the bump with the zero window proves
more: `primeComb 4` does not factor through the complete `cCoef` sequence on
`IsWindow 4`, even through an arbitrary nonlinear recovery function.

The same zero-coefficient calculation applies on paper to the existing
`phi4Witness`, whose terms all vanish when `Zmat` and `eCoef` vanish. That
optional extension is not part of the new Lean module or its acceptance.

This rejects that particular coefficient map and that specified correction.
It does not rule out a modified coefficient construction, a separately
derived correction `S`, or arbitrary spectral towers. It is not an RH
counterexample and makes no assertion about the sign of the Weil form on
this window. It also does not address the separate Fourier-sampled witness
in `FiniteBornPositivity`.

**Accepted:** `PointSampleTransferObstruction.lean`, source SHA-256
`24a6b4f55100a0548ace8cd6e7bb25db498d204237b77e49f8394aca77381944`.
Direct compilation passed with two threads and the isolated 6144 MiB cap;
an import-only probe confirmed that its existing `BrandtTowerWitness`
dependency exceeds 4096 MiB. Root independently matched all 26 public
declarations to all 26 complete axiom reports, using only `propext`,
`Classical.choice`, and `Quot.sound`. Actual guarded Lean MCP returned complete
diagnostics and independently verified both
`primeComb_four_not_factor_through_cCoef` and
`not_tendsto_Q5_add_archPoleSide` with those same axioms and no warnings.
The source contains no `sorry`, `admit`, new axiom, or `native_decide`.
Evidence is in `verification/September06PointSampleTransferObstruction.*`;
the compact inventory is
`verification/September06PointSampleTransferObstruction.accepted-manifest.json`.

Reusable sources for the witness are Mathlib's
`Analysis/Calculus/BumpFunction/{Basic,InnerProduct}.lean` and
`Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero`, used already
in `RiemannHypothesis/KappaNoncollapsing.lean`. The existing
`RiemannHypothesis/LevyEnergy.lean` supplies the autocorrelation and
translation-energy identities. The search also covered `RHClose`,
`ClassicalRH`, `RiemannHypothesis`, `SpherePacking`, and Mathlib for
autocorrelation Gram/positivity and point-sampling transfer statements.

## A faithful translated-window construction, and what it does not gain

The following is a paper calculation to guide a replacement. Put
`c_ij = pi_i B_ij` for the certified Brandt rates, and use functions
`F_i(w)` on the class index times the real line. The reversible generator
uses both translations `+t` and `-t` with rates `B_ij/2`. Its Dirichlet form
can be written

```
D_t(F) = (1/2) Σ_i,j c_ij ∫ (F_i(w) - F_j(w+t))² dw.
```

Detailed balance and a change of variable identify the two orientations.
For the class-constant, photon-sector embedding `F_i(w)=g(w)`, the proved
row sum `Σ_j B_ij=3` and stationary normalization `Σ_i pi_i=1` give

```
D_t(F) = (3/2) ∫ (g(w)-g(w+t))² dw
       = 3 * (mass(g) - autocorr g t).
```

With the normalized rates `B/3`, this becomes exactly
`mass(g) - autocorr g t`. Summing with the actual coefficients
`2 Λ(n)/sqrt(n)` and translations `t=log n` recovers `combEnergy`.
The archimedean exponential translation weights similarly recover
`levyEnergy`. These coefficients are taken from the target explicit formula;
this construction does not derive them from the finite quaternion data.

This representation preserves the missing overlap information and offers a
precise place for the arithmetic shell weights. However, on the photon
sector it returns exactly the existing jump energy. A positive spectral gap
on the class-orthogonal cuspidal sector cannot be applied to this
class-constant image. The sharp `kappa` bound therefore remains to be
proved; adding the finite graph has not discharged it.

For the alternative entropy/zero-flow route, the required supplier remains
an upper bound of the form `B_local(t) ≤ A R_graph(T-t)+b`, uniform over
compatible approximants on each compact positive-time interval, with
nonvanishing local weights and controlled mirror/tail/boundary terms. The
direction and counterexamples are in `ENTROPY-COLLISION-TARGET-2026-09-06.md`.
