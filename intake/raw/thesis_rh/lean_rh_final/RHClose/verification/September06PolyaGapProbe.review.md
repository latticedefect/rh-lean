# Independent review of the Pólya weighted-gap probes

Date: 2026-09-06

Scope: read-only audit of `September06PolyaGapProbe.py/.json` and
`September06GroundStateVarianceSanity.py/.json`, plus a small independent
single-thread NumPy sensitivity run. No Lean, MCP, build, or source-script
edit was performed. This is an exploratory normalization review, not a
certification of a spectral bound or of RH.

## Inputs and hashes

- `September06PolyaGapProbe.py`:
  `0da48af73f86aaebfa4e3a7c79fbf962528f0679852a3fbf92418f865496dbe9`
- `September06PolyaGapProbe.json`:
  `9cb7ab5c2a118e9be21ff9cf02edf682318ea0194f2541d77ba7f25913f89062`
- `September06GroundStateVarianceSanity.py`:
  `c027f074612854a53ba29810ccdfa5d9423fbf0664a410ed592c331be03e752a`
- `September06GroundStateVarianceSanity.json`:
  `15d8a1c7dda644e6a044157fbf7c5235b6ecb4cf53fda29fbf2b63c1cefad30d`
- `RHClose/NEXT-SWING-2026-09-06.md`:
  `117dde887ebc5a5ceb43b7d66d811140dc43098d7111011ee9d0b3af536a8281`

## Normalization and factor audit

The factors implemented in `D_Phi` agree with the active project definitions.

1. `RiemannHypothesis.LevyEnergy.levyTerm` in
   `RiemannHypothesis/LevyEnergy.lean:491` is

   ```text
   integral_(u>0) 2 exp(-(2n+1/2)u) (||g||^2-A_g(u)) du.
   ```

   Summing in `n` gives `2 K(u)` with
   `K(u)=exp(-u/2)/(1-exp(-2u))`. Also
   `||g||^2-A_g(u) = (1/2) integral (g(w+u)-g(w))^2 dw`; the project proves
   the expanded identity in `LevyEnergy.lean:176-208`. Consequently the
   positive-shift form has coefficient exactly `K(u)`. Equivalently, its
   symmetric ordered-pair form is

   ```text
   (1/2) integral integral K(|w-v|) Phi(w)Phi(v)(f(w)-f(v))^2 dw dv.
   ```

   The script sums the full ordered grid and divides `edge` by two, so its
   continuous factor is correct. Setting the exact diagonal to zero is also
   the correct point value after multiplication by the squared difference.

2. `RiemannHypothesis.LevyEnergy.combEnergy` in
   `RiemannHypothesis/LevyEnergy.lean:602` is

   ```text
   sum_n 2 Lambda(n)/sqrt(n) (||g||^2-A_g(log n)).
   ```

   Applying the same difference-square identity leaves one
   `Lambda(n)/sqrt(n)` multiplying the positive shift integral. The probe's
   prime term therefore has the correct coefficient; it should not have an
   additional factor of two. Its sieve also assigns `log p` exactly to prime
   powers through the finite cutoff.

3. For even `g`, `RiemannHypothesis.WindowL2.poleMoment_eq_integral_cosh`
   (`RiemannHypothesis/WindowL2.lean:211`) gives
   `M_0(g)=integral g(w) cosh(w/2) dw`. Thus for `g=Phi*f`, with even `f`, the
   finite-model pole vector is `p(w)=cosh(w/2)`, and

   ```text
   nu(dw) = cosh(w/2) Phi(w) dw / S.
   ```

   Moreover `RiemannHypothesis.PolyaKernel.polyaTransform_holds` and
   `Xi.xi_zero`/`Xi.xi_one` give formally and exactly

   ```text
   S = integral cosh(w/2) Phi(w) dw
     = (mellinWindow Phi 0 + mellinWindow Phi 1)/2
     = 1/4.
   ```

   Hence the receipt's shorthand `nu=4 cosh(w/2) Phi(w) dw` and target
   `2 S^2=1/8` have the correct normalization.

## `Phi''` and covariance audit

For either positive-side summand `C exp(a u-t(u))`, where
`t(u)=pi*n^2*exp(2u)`, direct differentiation gives

```text
d^2/du^2 [C exp(a u-t)]
  = C exp(a u-t) ((a-2t)^2-4t).
```

The script uses `a=9/2` and `a=5/2` with the correct signs and coefficients.
Because the actual `Phi` is even, evaluating both `Phi` and its second
derivative at `abs(w)` is mathematically valid. It relies on the proved theta
functional-equation evenness, rather than on termwise evenness of the displayed
positive-side series.

The covariance is the centered moment matrix under the normalized quadrature
weights. If `C=L L^T` is its Cholesky factor, the generalized eigenproblem
`E x=lambda C x` becomes
`L^{-1} E L^{-T} y=lambda y`. The two `np.linalg.solve` calls implement exactly
this congruence. Symmetrizing before `eigvalsh` only removes floating-point
asymmetry. No transpose or inverse-order defect was found.

At 1601 points the three-mode covariance eigenvalues in an independent run
were approximately
`[1.56e-6, 7.95e-5, 4.16e-3]`, with condition number about `2.66e3`.
This is usable for an exploratory computation, but it amplifies small energy
and quadrature errors near the proposed threshold.

The reported mean of `Phi''/Phi` is also normalized correctly: two formal
integrations by parts give

```text
(1/S) integral cosh(w/2) Phi''(w) dw = 1/4,
```

provided the boundary terms vanish. The numerical value near `1/4` checks
this normalization; it does not prove the needed boundary/domain statement.

## Exact finite identity

The rational sanity script's algebra is correct. For symmetric `J>=0`,
positive `p,phi`, `S=sum p_i phi_i`, and

```text
V_i phi_i = -sum_j J_ij(phi_i-phi_j) - 2 p_i S,
```

the constructed matrix satisfies `H phi=0`. Substitution of `v_i=phi_i f_i`
and symmetrization of the jump term gives

```text
<phi*f,H(phi*f)>
  = (1/2) sum_ij J_ij phi_i phi_j (f_i-f_j)^2
    - 2 S^2 (sum_i nu_i f_i^2-(sum_i nu_i f_i)^2),
nu_i = p_i phi_i/S.
```

The script's rates
`r_ij=J_ij phi_i phi_j/nu_i` obey
`nu_i r_ij=nu_j r_ji`; its exact cases and the threshold coefficient
`2 S^2` are therefore correct. The examples also correctly show that a
positive null vector alone does not imply nonnegativity: a separate Poincare
gap estimate is essential.

## Concrete numerical defects and limitations

No factor, derivative, covariance-transform, or finite-algebra error was found.
There are two small implementation hazards and several decisive mathematical
limitations:

- `phi_and_second(abs(points))` is only approximately smooth at zero after
  finite truncation and floating arithmetic. The independently evaluated
  right derivative of the 12-term approximation at zero was
  `7.13e-17`, rather than exactly zero, while the returned `second` is the
  analytic right-side formula. This is negligible at the displayed precision
  but means the finite evaluator is not literally a twice differentiable
  function at zero.
- `basis` silently replaces `Phi''/Phi` by zero where the computed
  `Phi<=1e-280`. This does not activate on the base `[-2,2]` grid (the observed
  minimum was about `5.10e-70`), but it does activate for sufficiently remote
  shifted arguments. Their prime weights are numerically tiny or underflowed
  in this run, yet a certified computation must bound them instead of changing
  the basis value.
- The diagonal kernel behaves as `K(d)~1/(2d)`. Multiplication by
  `(f(w)-f(v))^2` makes the integral finite and gives zero on the diagonal, but
  the integrand has limited smoothness across that diagonal. Ordinary tensor
  trapezoid quadrature under-resolves the diagonal cells and has no signed
  error bound here.
- The 401, 801, and 1601 minima differ from `1/8` by approximately
  `-8.14e-6`, `-1.71e-6`, and `-3.77e-7`. The analogous `Phi''/Phi` errors also
  shrink toward zero from below. At fixed mesh width `0.005`, changing the
  radius among `1.5, 2.0, 2.5` produced the same displayed values; changing
  `prime_end` among `32, 64, 128` did as well. This supports a mesh-error
  diagnosis at floating precision, but supplies no certified error sign or
  bound. Values below `0.125` are not evidence of a counterexample.
- The radius, 12-term Pólya sum, and prime cutoff have no rigorous remainder
  bounds in the probe. Numerical insensitivity does not replace such bounds.
- Minimizing on a three-dimensional polynomial subspace gives an **upper**
  bound on the infimum over the full even form domain. It cannot establish the
  desired global lower bound. The `Phi''/Phi` quotient is one additional test
  direction, not a domain or spectral theorem.

## Missing bridge to the closing estimate

The active project identity `LevyEnergy.weilForm_eq_ground_state` applies to
compactly supported `IsWindow` functions and a finite prime cutoff. `Phi` is
noncompact, and the raw diagonal prime mass diverges as the cutoff grows.
Therefore the positive weighted jump expression must be obtained through a
jointly renormalized cutoff limit; one cannot pass the separate `combMass`
and diagonal-potential terms to infinity.

Likewise, nullity of the Mellin transform at zeta zeros does not by itself
produce an infinite operator with `H Phi=0`. Establishing the form domain,
the cutoff limit, the identity
`W(Phi*f)=D_Phi(f)-2S^2 Var_nu(f)`, and then the all-function Poincare bound
`D_Phi>=2S^2 Var_nu` are all still required. The finite rational script assumes
the analogous null-vector equation by defining its potential to make it true;
it does not supply any of these continuum steps.

The separate formal direction `f=Phi''/Phi` is expected to saturate the
normalization if the required noncompact explicit-formula and integration-by-parts
steps hold. Its quotient near `1/8` is thus primarily a consistency check and
possible evidence of sharpness, not independent evidence for the lower bound.

