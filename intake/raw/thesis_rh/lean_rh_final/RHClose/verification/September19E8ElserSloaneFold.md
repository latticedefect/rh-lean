# E8 fold and ambient involution — 2026-09-19

Source: `sage/27_elser_sloane_fold_sieve.sage` and its saved `_out` text.
`E8ElserSloaneFold.lean` formalizes its explicit `4×8` matrix with
`g-1 = 1/g` for either golden root. The two conformal Gram factors are
`5+sqrt(5)` and `5-sqrt(5)`; the mixed Gram is zero.

The second fold is not a second application of the rectangular map.
`foldProjection phi` is an idempotent `8×8` orthogonal projector and
`foldInvolution phi = 2*foldProjection phi - I` is a symmetric orthogonal
involution. The two fold matrices satisfy the exact right-action
laws `R_phi * J = R_phi` and `R_psi * J = -R_psi`.

Selected serialized check:

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M4096 RHClose/E8ElserSloaneFold.lean
exit 0; no warnings
```

Seven `#print axioms` outputs contain only `propext`, `Classical.choice`, and
`Quot.sound`. The file imports the concrete E8 lattice source but does not
yet prove root membership, the 240-root enumeration, or the 120/120 partition.
The exact Sage follow-up `315_e8_fold_involution_root_test.sage` enumerates all
240 standard E8 roots and checks that **none** is mapped to an E8 root by
this ambient `J`; for example, the root `(-1,-1,0,0,0,0,0,0)` acquires first
coordinate `-sqrt(5)/5`. This is an exact external computation, not a Lean
theorem. `J` must not be used as an E8-root or Hecke permutation.
