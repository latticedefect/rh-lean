# September 13 Wick-curvature verification

The selected checks were run serially with two Lean threads and a 6144 MiB
interpreter cap. No full project or dependency build was run.

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/CanonicalWickTrace.lean
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/WickCovariance.lean
```

Both commands exited `0`. The sixteen printed declarations depend only on
subsets of:

```text
propext
Classical.choice
Quot.sound
```

No printed declaration contains `sorryAx`.

The verified mathematical interfaces are:

- the complete arbitrary-level Hecke spectral partition and its first two
  complex derivatives;
- `Z_Hecke''(0) = coherentHorizonTraceSquare`;
- unit-modulus imaginary-time packet phases;
- normalized, first-order-flat Hecke evenization with the same curvature;
- the finite weighted partition curvature identity
  `Z(0) Z''(0) - Z'(0)^2 = (1/2) sum_ij w_i w_j (f_i-f_j)^2`;
- the direct compact-horizon specialization;
- normalized, first-order-flat endpoint-pair evenization whose curvature is
  exactly the compact horizon covariance.

These are finite identities. They do not prove equality of the Hecke and
horizon curvatures along the golden cascade or the required continuum limits.
