# Brandt covariance/projector join: selected Lean check, 2026-09-19

Source: `RHClose/BrandtCovarianceProjector.lean`.  It imports the cached
`MovingBrandtVariance` and `ProfileEdgeVariance` modules.  The former was
checked with explicit `.olean`/`.ilean` outputs before this downstream check.

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 RHClose/BrandtCovarianceProjector.lean
exit 0
covarianceNumerator_sq_eq_photonComplement: [propext, Classical.choice, Quot.sound]
packetPhoton_sq_eq_invWeight: [propext, Classical.choice, Quot.sound]
brandt_covariance_eq_photonComplement: [propext, Classical.choice, Quot.sound]
covarianceNumerator_quadratic_eq_mass_mul_cuspNorm: [propext, Classical.choice, Quot.sound]
eighth_brandtCovariance_le_mass_mul_dirichlet: [propext, Classical.choice, Quot.sound]
```

The generic matrix identity is
`CovNumerator(u_i²) = (u·u) diag(u) (I − (u·u)⁻¹ uuᵀ) diag(u)`.
For the actual canonical Brandt photon, Lean checks `u_i² = 1/weight_i`.
On a profile centered for these same weights, its covariance quadratic is
the photon mass times the cusp norm; the existing conditional Ramanujan
estimate then gives the `1/8` Brandt Dirichlet inequality.

This is on **Brandt vertices**, not on Pólya horizon shell indices.  The
all-level Ramanujan bound, concrete cofinal tower, canonical window-to-vertex
map, same-coefficient prime/horizon limits, and RH remain open.
