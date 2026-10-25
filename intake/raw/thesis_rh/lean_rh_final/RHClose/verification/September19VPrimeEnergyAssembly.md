# Complete prime-power V trace / Pólya edge assembly — 2026-09-19

Selected-file Lean checks, serialized with two threads and `-M6144`, exited
0 for `RHClose/BrandtAllPrimePowerV.lean`,
`RHClose/PrimePowerLabelSupport.lean`, and
`RHClose/BrandtVEdgeTrace.lean`. Their twenty printed declarations report
only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or warnings
occurred. These are selected-file checks, not a full umbrella build.

## What is now exact

`BrandtAllPrimePowerV` extends the pre-existing mass orthogonality from
exponents `a>=2` to every prime-power tooth `a>=1`, including mixed primes.
With `V_q=T_q` and `V_{q^a}=T_{q^a}-T_{q^{a-2}}`, the mass Gram of their
normalized real Hilbert vectors is diagonal. For the actual Pólya edge
vectors of `PolyaPeterssonEdge`, its diagonal is exactly the finite sum of
`fullWeightedPrimeTerm` over the selected labels.

`PrimePowerLabelSupport.primePowerLabels p` is a finite, injectively indexed
set of all prime powers below `p`. Mathlib's `Nat.Prime.pow_inj'` and the
existing `vonMangoldt_ne_zero_iff` show that its Pólya sum is exactly the
integer-cutoff prime ledger and tends to `fullWeightedPrimeEnergy f` along
cofinal prime levels.

`BrandtVEdgeTrace` identifies the signed trace-product definition with the
trace of the **actual** V-Hecke matrix product. It splits the normalized
trace Gram into the diagonal mass/Pólya prime sum plus the V-class error.
Its finite error is at most
`10800/(p-1) * (sum_{n<p} n^5 norm(e_n))^2`; the previously checked rapid
tail makes that mass uniformly finite. Lean therefore proves
`normalized_vTraceGram_tendsto_fullPrime`: for any supplied cofinal
`InvolutedHeckeTower` family satisfying `EichlerTraceTower`, the complete
moving V trace Gram on every prime-power tooth tends to the full Pólya
prime energy for every admissible window.

## What this does not close

The theorem assumes the cofinal arithmetic/Eichler family; no concrete
inhabitant is constructed. Its Hilbert-valued trace Gram is not yet identified
with the finite `horizonOrientationEnergy` or `toothResolvedPrimeEnergy`
consumed by the RH theorems. It supplies the **prime** energy leg only;
the horizon/archimedean energy and the Pólya variance for the same carrier
remain unmatched. It is not an unconditional RH proof.
