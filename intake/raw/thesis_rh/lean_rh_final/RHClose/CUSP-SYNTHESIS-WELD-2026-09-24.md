# Cusp synthesis and clipped orientation connections

Continuation of Tom Blackburn's RH programme. These are finite structural
connections and a reuse of the existing conditional prime-energy limit.
They do not establish RH or the two fields of `ClippedCompleteWaveLimits`.

## The twisted trace uses actual squared synthesis norms

`TwistedCuspSynthesis.lean` connects the actual `twistedCuspTraceGram` to
`GlobalPeterssonLift.harmonicSynthesisEnergy`. It uses the existing cusp
matrix entries and normalized Pólya L² edges, with the same support and
level factor `12/(p-1)`. The identity is

    twisted cusp trace = cosine synthesis energy + sine synthesis energy.

Both syntheses sum over the full V-label support before taking the squared
norm. The phase is attached to a V label before expanding its lower-power
subtraction. This retains all cross-prime terms and proves nonnegativity
of the actual finite twisted cusp trace, without an Eichler trace-law input.

The scalar square mechanism already existed in
`verification/September21TwistGramNonneg.lean`. This connection uses the
Hilbert-valued Gram expansion from `GlobalPeterssonLift` and the existing
`cuspPacketGram_eq_trace`, avoiding a coordinate basis for L².

`twistedCuspEnergy_tendsto_fullPrime` inherits the established prime-energy
limit with exactly its existing tower, metric, carrier, cofinality and
Eichler trace-law hypotheses. No new matching condition is assumed.

`TwistedHorizonResidual.lean` imports this connection. Its public residual
definition is unchanged. `finiteResidual_eq_synthesis` exposes its positive
prime term, and the existing `finiteResidual_tendsto_cutoff` now uses the
synthesis limit directly. The subsequent cutoff-to-Weil limit is unchanged.

## The V cusp packet and clipped coherent operator agree

`CuspVOrientation.lean` connects the existing V-to-T coefficient map to the
existing metric normalization and photon projection. For scalar V-label
coefficients `c`, with prime powers below the level and nonempty carrier:

    centeredPacket (vToRawHeckeCoefficient c) = sum_i c_i cuspPacketV_i.

After the existing inverse-amplitude split, the sum of the clipped forward
and reflected operators is that same cusp V packet. Equality is also proved
after squaring the complete operator and taking its trace. No prime-power
term, including the T₁ subtraction at exponent two, is dropped.

## The difference filter has an explicit lower-power correction

For any scalar raw-index multiplier `r`, the proved coefficient identity is

    r * vToRaw(c) = vToRaw(r(q^a) * c) + lowerToothCorrection(c, r).

The contribution from a label `(q,a)` with `a >= 2` is supported at
`n = q^(a-2)` and has coefficient

    (r(q^a) - r(q^(a-2))) * c(q,a).

`differenceCoefficient_vToRaw` specializes this to
`r(n) = tanh(log(p/n)/4)`. `clipped_difference_vToRaw` supplies the corresponding
exact matrix identity after photon clipping. This is the term that would
be lost by treating the raw T filter as a multiplier of each V label.

## Verification and remaining work

The new modules and changed residual were checked directly with one
serialized Lean process, two workers, and a 6144 MiB cap, against cached
dependencies. Public axiom prints contain only `propext`, `Classical.choice`,
and `Quot.sound`. There is no added axiom, `sorry`, or `native_decide`.
This is not a clean rebuild of the project or of the separate FLT carrier.
Receipts are under `verification/September24CuspWeld/`.
The unchanged September 20 global-balance proof was also checked against
the updated residual, in an environment importing `CuspVOrientation`;
all three existing balance theorems still check with standard axioms only.

The finite coefficient and matrix connections are now explicit. The
remaining mathematical comparison must include the lower-power correction,
the radial Lévy term, and the subtracted covariance. The rapidly decaying
Pólya edge coefficients have not been identified with the moving Householder
coefficients. In particular, positivity of the prime synthesis alone does
not prove nonnegativity of the full residual, and no same-map global
energy/variance limits have been supplied by these connections.
