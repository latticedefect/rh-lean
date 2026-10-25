# Pólya prime-rate diagnostic (2026-09-06)

## Scope

`September06PolyaPrimeRateProbe.py` compares the positive discrete rate

```text
q_N(w) = [sum_{n<=N} Lambda(n)/sqrt(n)
          * (Phi(w-log n)+Phi(w+log n))] / [4 cosh(w/2)]
```

with the continuum-density benchmark

```text
q_cont(w) = [integral_{u>0} exp(u/2)
             * (Phi(w-u)+Phi(w+u)) du] / [4 cosh(w/2)].
```

The coefficient and translated Pólya factors agree with
`RHClose/PolyaPrimeEnergyLimit.lean:34-36` and
`RHClose/WeightedJumpIdentity.lean:40-42`.  The denominator agrees with the
probability normalization whose exact endpoint moment is
`RHClose/PolyaCutoffMoments.lean:31-42`.

This is an 81-point floating-point diagnostic on `0<=w<=5`, not a certified
prime-tail estimate, spectral gap, or RH proof.  The prime-power cutoff is
8192.  The calculation is serial and retains only one-dimensional arrays.

## Continuum normalization

With `v=w-u`, the first continuum term is

```text
exp(w/2) * integral_{-infinity}^w exp(-v/2) Phi(v) dv.
```

The second is

```text
exp(-w/2) * integral_w^infinity exp(v/2) Phi(v) dv.
```

Since the full endpoint integral is exactly `1/4` and
`4 cosh(w/2) ~ 2 exp(w/2)`, this benchmark tends to `1/8`.  The probe's
trapezoid checks of the two endpoint integrals were
`0.249999999999861`, agreeing with `1/4` to about `1.4e-13`; that agreement is
only a consistency check, not a quadrature certificate.

## Results

| `w` | continuum | primes through 8192 | prime minus continuum |
|---:|---:|---:|---:|
| 0.0 | 0.0679021734 | 0.0003361520 | -0.0675660214 |
| 0.5 | 0.0778378455 | 0.0382843363 | -0.0395535093 |
| 1.0 | 0.0913823223 | 0.0848958729 | -0.0064864494 |
| 2.0 | 0.1100996347 | 0.1097782469 | -0.0003213879 |
| 3.0 | 0.1190717659 | 0.1190548406 | -0.0000169253 |
| 4.0 | 0.1227517238 | 0.1227508576 | -0.0000008661 |
| 5.0 | 0.1241633936 | 0.1241633500 | -0.0000000436 |

On all 81 sampled values:

- the continuum rate and cutoff-8192 prime rate were nondecreasing;
- the prime rate remained strictly below `1/8`;
- the prime rate remained below the continuum benchmark;
- both deviations increased toward zero, with no sampled oscillation or sign
  change.

This sign pattern is empirical and restricted to the sampled interval.  It
does not establish a one-sided PNT error or exclude crossings later.

## How the required cutoff moves

The first preset cutoffs within 1% of the cutoff-8192 value were:

| `w` | 0 | 0.5 | 1 | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| cutoff | 2 | 4 | 8 | 16 | 32 | 128 | 256 |

Within 0.1%, they were `2,4,8,16,64,128,512`.  Across the full grid, the
first cutoff divided by `exp(w)` ranged from 1.37 to 3.22 at 1% tolerance and
from 1.56 to 3.82 at 0.1% tolerance.  The median ratios were 2.17 and 2.50.

These are coarse-cutoff measurements against the finite 8192 result.  They
nevertheless support the structural scale `n` proportional to `exp(w)`, or
equivalently `log n` near `w`: the full prime family reaches farther into the
Pólya tail as `w` grows, while any fixed cutoff eventually misses it.

For example, at `w=5` the rates through cutoffs 64, 128, 256, and 512 were
approximately

```text
0.000000366, 0.027824818, 0.123329121, 0.124163350.
```

The transition occurs around the expected multiplicative scale rather than
through accumulated contributions from small primes.

## Interpretation and limits

The convergence toward the continuum value is numerically much faster than
the continuum value's own convergence toward `1/8`.  At `w=5`, the discrete
minus continuum difference is about `-4.4e-8`, while the continuum remains
about `8.37e-4` below `1/8`.  This makes the continuum endpoint identity a
credible asymptotic main term and isolates the remaining analytic work as a
uniform PNT convolution estimate.

The probe uses the first 12 positive summands of `Phi`, log-sum-exp evaluation
for the discrete terms, a trapezoid rule on `v in [-6,6]`, and 1,078 nonzero
prime-power terms through 8192.  It supplies no certified truncation or
quadrature error.  Values that underflow are negligible at displayed precision
but have not been bounded formally.

A pointwise limit `q(w)->1/8` would explain tail transport only.  It would not
prove the accepted integrated inequality `D_Phi >= V_Phi/8`; a global
path/comparison argument is still needed for arbitrary even windows.

Separately, root reported a provisional guarded-MCP result that
`RiemannHypothesis.PNTCite.psi_div_self_tendsto_one` has only the standard three
axioms.  The wrapper/source-scan audit was still pending when this note was
written, so this diagnostic does not rely on that result.

## Receipt

- Script SHA-256:
  `aed3bc483183a7a00b38ad8d0206a0bad37b68f355a4e2a8dbfd5f75512d6ebf`.
- JSON and captured stdout SHA-256:
  `81dea5d9f161afdb3ea87e81c088c77f615b1262dc9461feee5ef70f662ea7c2`.
- The JSON contains every sampled row, cutoff threshold, sign run,
  normalization check, and limitation.
