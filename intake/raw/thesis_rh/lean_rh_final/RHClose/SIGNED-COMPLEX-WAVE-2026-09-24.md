# The signed pairing and the complex-time Q-to-P wave

Continuation of Tom Blackburn's construction, with assistant-supported Lean
connections. Two different calculations are kept separate below.

## The actual endpoint clock on the complete wave

`ComplexPrimeEndpoint.lean` instantiates the existing complex-time clock at
the actual Hecke endpoint, with outer level P and all indices n <= P:

    A_P(c) = sum_{1 <= n <= P} c_n T_n,
    C_P(z) = cosh(z) I + sinh(z) T_P = exp(z T_P).

The coefficients can select the prime and prime-power teeth. The endpoint
is included, and the whole sum is assembled before multiplication. The
involution and commutation laws are derived from `InvolutedHeckeTower`.
No eigenpacket sign is fixed in advance.

For one fixed complete coefficient packet c, the proved calculation is

    (C_P(-z) A_P(c)) (C_P(z) A_P(c)) = A_P(c)^2,
    Tr(T_P (C_P(-z) A_P(c)) (C_P(z) A_P(c)))
      = sum_{m,n <= P} c_m c_n Tr(T_P T_m T_n).

Thus time reversal cancels the clock, retaining all mode weights and all
cross-prime terms. It does not turn an arbitrary complete wave into T_P or
replace A_P(c)^2 with I.

`packing_complexClock_intertwines` transports this clock through the existing
`KerrPackingHeckeRealization.toBrandt`. That all-index geometric realization
remains supplied data. The separate geometric `ComplexTimeRicciFiber` theorem
identifies z -> -z with fiber inversion and its Fricke projection; neither
that theorem nor this connection constructs the Kerr shell dynamics.

The signed arithmetic kernel retains T_P. Applying the existing good-prime
Hecke multiplication formula expresses it using traces at indices P*mn/d^2.
`BrandtEichlerTrace.EichlerTraceTower` explicitly requires its traced index
to be coprime to P. It therefore cannot be applied to those ramified traces.
The signed Petersson formula recorded in section 2 of
`../../FRICKE_SIGNED_COMPLETION_TEST_2026-09-12.md` is relevant arithmetic input;
the ordinary unsigned class-error limit is not a replacement for it.

## What the cosine-minus-sine calculation actually gives globally

`SignedCuspPairing.lean` calculates conjugation on the existing cusp V packet,
without inserting T_P. It proves the exact finite decomposition into the
cosine-modulated prime diagonal, signed class error, and signed photon.
The old uniform bounds imply both corrections vanish along the supplied
cofinal Eichler tower, even for an arbitrary moving real phase gamma(k).
For a fixed gamma the result is the explicit global limit

    C_P(f,gamma) - S_P(f,gamma)
      -> sum_n cos(2 gamma log n) fullWeightedPrimeTerm(f,n).

The series is proved summable on the existing window domain. At gamma=0 it
is exactly the full prime energy. This identifies the conjugation component;
it is not the full complex-time endpoint pairing above and does not assert
that the result is minus variance/8.

On the continuous Levy component, the same diagonal phase/conjugation
calculation gives integral cos(2 gamma u) k(u) weightedJump(Phi,f,u) du.
The coefficients and finiteness come from the existing global energy results.
That full-carrier expression is an analytic calculation here, not an added
Lean identification with the variance.

## Scope and verification

The modules reuse the existing constructions, adding no axioms or admitted
proofs. Direct source checks use one serialized Lean process, two workers,
and a 6144 MiB cap against cached dependencies. The old
`September20KreinComplexTime.lean` is checked and cached as the imported
dependency. Receipts are in `verification/September24SignedComplexWave/`.

No whole-project build, toolchain port, or RH proof is claimed. The full
prime-plus-Levy arithmetic involution and its pairing with the four-channel
variance remain the actual research target of the signed-completion note.
