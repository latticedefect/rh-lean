# Brandt cusp columns as class profiles: selected Lean check, 2026-09-19

Source: `RHClose/BrandtCuspColumnProfile.lean`.  The cached direct selected-file
outputs of `BrandtVPhotonSplit` and `BrandtCovarianceProjector` were used;
there was no full build or dependency regeneration.

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtCuspColumnProfile.lean
exit 0
columnProfile_weightedMean_zero: [propext, Classical.choice, Quot.sound]
pointwiseMul_columnProfile: [propext, Classical.choice, Quot.sound]
columnProfile_covariance_eq_rowNorm: [propext, Classical.choice, Quot.sound]
unitPacketPhoton_coord_ne_zero: [propext, Classical.choice, Quot.sound]
cuspPacketV_columnProfile_covariance: [propext, Classical.choice, Quot.sound]
sum_columnProfile_covariance_eq_mass_mul_trace: [propext, Classical.choice, Quot.sound]
cuspPacketV_sum_columnProfile_covariance: [propext, Classical.choice, Quot.sound]
```

For a matrix `C` with `C u = 0` and nonzero photon coordinates, the class
profile `Y_i(j) = C_{ji}/u_i` has `Σ_i u_i² Y_i(j)=0`.  Its weighted class
covariance is `(u·u) Σ_i C_{ji}²` for each row `j`.  Lean instantiates this
with the actual photon-free first-and-higher-power V-Hecke matrices.  Summing
over `j` gives `(u·u) trace(C²)` because each cusp V matrix is symmetric.

This is a finite rearrangement on **Brandt class vertices**, not a Pólya
horizon profile.  A literal point sample of a window at `log n` is already
ruled out by `PointSampleTransferObstruction`; the unsigned Gross theta
supplier also has an endpoint-sign selection and misses the negative-sign
golden packet at measured levels 107, 167, and 383 (Sage receipt 345).
Neither fact is repaired by this column identity.  A signed/all-cusp
window-to-vertex construction and its same-coefficient horizon limit remain
unproved; RH is not claimed.
