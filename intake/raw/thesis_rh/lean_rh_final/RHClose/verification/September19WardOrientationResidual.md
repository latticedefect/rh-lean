# Ward orientation residual — 2026-09-19

## Lean result

`RHClose/WardOrientationResidual.lean` is a selected-file check, not imported by
`RHClose.lean`. `LEAN_NUM_THREADS=2 lake env lean -j2 -M6144
RHClose/WardOrientationResidual.lean` exited 0. Each of its eleven printed axiom
sets is exactly `[propext, Classical.choice, Quot.sound]`.

For identity-tooth amplitudes `(A,B)` and a lower tooth `(a,b)` at distances
`u_1 > u_n`, let `t > 0` be its coefficient times its photon eigenvalue.
The coherent Ward adjustment is `delta = -(a+b)t/(A+B)`. Lean proves

```text
(A*delta+a*t) + (B*delta+b*t) = 0,
0 < B*delta+b*t.
```

The strict sign follows from `A*b-B*a > 0`, because the reflected/forward
amplitude ratio is larger for every tooth `1 < n < p` than for tooth 1.
Thus coherent centering does not center the two separately squared
orientations. This is a finite statement, not a limit theorem.
`finite_centered_reflected_pos` extends the scalar identity to an arbitrary
finite tooth set. More importantly, `reflectedWardMoment_centered_eq` identifies
the residual with the **actual all-tooth Hecke Ward moment**, and
`reflectedWardMoment_centered_pos` proves it is positive whenever all base
coefficients are nonnegative and one non-identity tooth is positive.
`latticeWindow_centered_reflected_pos` specializes that statement to the
existing fixed lattice window under a named positive-tooth hypothesis.
`latticeWindow_centered_orientation_photon_sq_pos` proves the corresponding
sum of the two scalar photon squares is strictly positive.
These scalar photon statements do not yet give a trace-square lower bound for
the full `horizonOrientationEnergy`, nor a moving-level divergence theorem.

## Exploratory Sage check (not a certificate)

Using `BrandtModule(167)`, the exact integer values of `tr(T_q^2)` for primes
`q` between `167/3` and `2*167/3` were:

| q | 59 | 61 | 67 | 71 | 73 | 79 | 83 | 89 | 97 | 101 | 103 | 107 | 109 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| trace | 4476 | 4450 | 5336 | 5958 | 6626 | 7484 | 8164 | 9238 | 11484 | 11664 | 12526 | 12702 | 13076 |

The window was the `350_octant_limits_golden_tower.sage` test profile
`f(w)=cinf_bump(w/1.4)` with its `Phi` implementation and a 4001-point
trapezoid grid on `[-4,4]`. Only the nonnegative horizon-relative part of
each tooth weight was included, so the reported photon moments are lower
diagnostics for the positive-coefficient lattice window, not evaluations of
its whole trace form. For this prime subset:

```text
forward photon F = 0.01728031088633592
reflected photon R = 0.012855365720898508
F^2 + R^2 = 0.0004638695721464721
coherent Ward adjustment delta = -0.028054821268829175
centered F = -0.010690889268714462
centered R =  0.010690889268714464
centered F^2 + R^2 = 0.00022859022671182816
```

The earlier saved `350` log gives `arch + prime_full ≈ 0.00014434697` for this
profile, with an `u <= 6` truncation and uncertified quadrature. The numerical
comparison suggests that the raw lattice window, and even its single-coefficient
coherent Ward centering, may miss the proposed orientation-energy limit. It is
**not** a certified finite counterexample and cannot establish asymptotic
divergence. A genuine global obstruction would require uniform Brandt norm
bounds, prime mass estimates, and a precise trace-versus-photon inequality in
the Lean carrier.

## Consequence for proof search

`BrandtPlancherelWindow` removes fixed-support mass-form cross terms; it does
not remove this photon residual. A viable replacement must account for both
effects and still derive the moving Pólya energy and variance limits. In
particular, projecting each orientation to the cuspidal subspace is only a
candidate until the removed photon contribution is recovered in the analytic
target.
