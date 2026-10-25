# Pólya–Petersson edge dictionary — 2026-09-19

`RHClose/PolyaPeterssonEdge.lean` is a selected-file check. Command:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/PolyaPeterssonEdge.lean
```

It exited 0 with no warning. All seven printed declarations depend only on
`propext`, `Classical.choice`, and `Quot.sound`.

For a continuous compactly supported Pólya multiplier `f`, the constructed
real `L²` edge vector is

```text
e_n(w) = sqrt(Λ(n)/sqrt(n)) * sqrt(Phi(w)*Phi(w+log n))
         * (f(w)-f(w+log n)).
```

Lean proves `‖e_n‖² = fullWeightedPrimeTerm f n`, therefore
`Σ_{1≤n≤P} ‖e_n‖² = fullWeightedPrimeEnergyTo P f`, and imports the existing
prime-cutoff convergence to show those diagonal Hilbert sums tend to the full
Pólya prime energy. The vector keeps the
translated profile, unlike a scalar tooth weight.

Specializing the pre-existing `GlobalPeterssonLift` Gram identity to these
vectors gives, for any finite automorphic coefficient family with Gram
`δ_{mn} + error(m,n)`, the exact identity

```text
harmonicSynthesisEnergy(P,f)
  = fullWeightedPrimeEnergyTo(P,f)
    + Σ_{m,n≤P} error(m,n) * inner(e_m,e_n).
```

This is an exact source-to-consumer type connection, not an RH proof. The
arithmetic Petersson trace formula for the actual Brandt/automorphic packets,
the bound forcing its **moving-support** error contraction to zero, the
archimedean energy match, the variance match for the same coefficient family,
and the cofinal arithmetic tower remain open. It does not turn the finite
pressure/Bessel upper bound into either required asymptotic equality.
