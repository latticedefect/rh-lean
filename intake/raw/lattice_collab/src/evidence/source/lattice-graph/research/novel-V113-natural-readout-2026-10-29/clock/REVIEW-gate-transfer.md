# Independent review of the exact gate transfer

2026-10-29. Reviewed `../readout/GATE_TRANSFER.md` against the exact
weighted gate in `research/G-INVENTORY.md`. The weights, normalizations,
prime-power extension, and error exponent pass. No computation is needed
for this corollary of the already reviewed uniform-return theorem.

The E8 shell count gives `r_n=240σ_3(n)`. Divisor complementation writes
this as `240n³Σ_(d|n)d^-3`. The elementary estimate
`ζ(3)≤1+1/8+∫₂^∞x^-3dx=5/4` proves `r_n≤300n³`.
Primality was not used in the phase-separation or integration-by-parts
argument, so its exponent remains 1279/421 for all integer n≥2.

The normalization `L_n=Σ m_(n,α)²/r_n` is fixed arithmetic data. Since
all multiplicities are even and sum to r_n, it satisfies L_n≥2. The
two-step full-norm ratio extracts exactly n^-it: its endpoint is
`n R_zR_x y`, and the field norm is homogeneous of degree eight.
The 1/r_n shell-pair normalization leaves `||B_n g_t||²`, with no extra
factor of r_n. This proves the return identity directly at every n;
no unproved multiplicativity of octavian operators is used.

For n=p^k the weight is exactly
`log(p) p^(-k/2)(1−k log(p)/log(X))`, and the phase is
`cos(k t log(p))`. Thus every prime power of the specified gate is
retained with its original von Mangoldt weight, taper, and height.
There is no frequency replacement or independent torus parameter.

Dividing the uniform amplitude error by L_n costs at most 1/2. The gate
weights are nonnegative and bounded by `(log X)n^-1/2`. Therefore the
absolute transfer error is bounded by

    C |t|^(-1/421) log X · Σ_(2≤n≤X)n^(1279/421−1/2)
      ≤ C |t|^(-1/421) X^(2979/842) log X.

The last sum bound follows directly because its exponent is positive:
there are at most X terms and each is at most the corresponding power
of X. The arithmetic exponent is correct:
`1279/421+1/2=2979/842`. A negative power of |t| beats the resulting fixed
powers of log|t| and log log|t|. Hence the error tends uniformly to zero
for every fixed range `2≤X≤(log|t|)^a`.

The common-state operator identity is also exact. Each `D_n=B_n²/L_n`
is fixed, positive, and self-adjoint, and its expectation in the original
unit clock state is A_n(t)/L_n. Taking the real part of n^-it gives
precisely the cosine coefficient in K_X(t). A gate upper bound transfers
in either direction with a bounded additive loss and with its leading
coefficient 1/2 unchanged.

This is a transfer theorem, not a cancellation theorem. Neither positivity
of the individual D_n nor their approximately unit expectations bounds
the signed cosine sum. The required upper bound on the natural-return
observable remains the exact unresolved gate obligation in the stated
asymptotic sense. The note states that limitation correctly.
