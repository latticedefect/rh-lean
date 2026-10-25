# Photon-free V packet — 2026-09-19

`BrandtVPhotonSplit.lean` makes the photon removal on the *prime-side V
trace packet* explicit. It does not project either of the two horizon
orientations.

For a nonempty class-set carrier, the normalized common Ward vector defines
a unit rank-one projector. `vTraceProduct_eq_photon_add_complement` gives the
exact product-trace split, and `cuspPacketV_photon_zero` proves that the
complementary matrix annihilates that vector. The resulting
`packetEnergy_eq_photon_add_cusp` is a full finite Hilbert-valued synthesis
identity, retaining every tooth covariance.

On the canonical all-prime-power support, `vMassNorm_le_pow5` and
`photonSynthesis_norm_le_pow5` bound the photon synthesis by the existing
summable weighted Pólya edge ledger. Thus `photonEnergy_tendsto_zero` is
unconditional for any cofinal sequence of prime levels, and
`cuspPacketEnergy_tendsto_fullPrime` transfers the earlier conditional full
prime-energy limit to the photon-free matrix packet. The latter still assumes
a supplied cofinal `InvolutedHeckeTower`, `HeckeEichlerMetric` at each level,
nonempty class-set carriers, and `EichlerTraceTower`.

Selected serialized check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtVPhotonSplit.lean
exit 0; no warnings
```

All seven printed axiom sets contain only `propext`, `Classical.choice`, and
`Quot.sound`. This is not an arithmetic Jacquet--Langlands/newform
identification and supplies neither the two corrected color moments nor the
same-coefficient horizon/archimedean limit. The known separately squared
horizon-orientation photon residual remains a different issue.
