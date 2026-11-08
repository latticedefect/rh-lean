# V123 profile filter candidate

Status: **lean_candidate**, frozen for fresh combined validation and independent
non-author review. All five modules passed targeted Lean 4.28 compilation before
an unused-simp-argument cleanup in three supplier files. The final endpoint
compiled after that cleanup using the existing successful supplier oleans.
The root-owned clean combined build must therefore validate these exact frozen
sources; the author does not promote this to `lean_verified`.

## Exact scope

`DesertOctavian.mixed_profiles_odd_shell_filter` proves both literal function
inequalities on the existing `ClockSphere`, for **every natural n>=1 with Odd n**
and every ordered k,l in the existing complete `shell n`. The source vectors are
`physicalVec mixedX12 = 1+i` and `physicalVec mixedZ12 = sqrt(2)+i`, with proved
membership in shells2 and3. The test point is
`profileY = weigh (physicalVec (octB 0))`, proved to lie on the unit sphere.
The ordered function rotates by its first argument and then its second.
No polynomial proxy or external numerical calculation is substituted for the
actual `leftRotate` / `unweigh` / `fieldNormPoly` expressions in the endpoint.

This excludes these two concrete source components from odd (n,n) profiles.
It does not determine net signed source multiplicities or calibration, and it
does not prove any gate inequality, uniform transfer, or RH implication.
The full polynomial's primitivity was neither assumed nor formalized.

## Proved suppliers

- `LatticeIntegral.lean`: the four displayed integer quadratic forms equal
  normSq,2*cm2,3*cm3,cm2-3*cm6 on every physical lattice vector. `ring`
  proves the exact factorization and hence `physical_fieldNorm_integral`:
  every physical octavian has9*fieldNormPoly equal to an integer.
- `LatticeClosure.lean`: `physical_basis_star` transports the existing original
  `Generations.oct_order` table through the scale12 physical encoding.
  Bilinearity and finite-sum reordering prove `physical_star_closed` for all
  integer lattice combinations. This is not a closure premise.
- `MixedProfile.lean`: the actual two-rotation norm has denominator
  normSq(second)^4*normSq(first)^4. Thus an (n,n) shell pair has denominator n^8.
- `ProfileWitness.lean`: exact source coordinates, actual shell memberships,
  and the sphere test point are proved. Rational arithmetic uses only ordinary
  Lean simplification and `norm_num`. The two raw unnormalized field norms are
  1 and1089, giving9*profile values1/144 and121/16 after the exact rotation
  normalization. The casts are proved to equal the actual physical vectors.
- `OddProfileFilter.lean`: two applications of physical lattice closure and
  universal integrality give the target numerator integer/n^8. Equality with
  either source value would force an odd integer to equal an even integer,
  after clearing the real denominators and casting the equality to integers.
  The final declaration expands the two actual sphere functions explicitly.

## Inputs and reproduction

All imports ultimately use the already verified V115 modules in
`../novel-V115-lean-foundations-2026-10-29/build-verified.nvpuCC`.
`OriginalOctavians24.lean` supplies oct_order; `OctavianLattice.lean` supplies
IsOctavian, the complete shells and the four-square lattice membership;
`PhysicalLifts.lean`, `ClockAlgebra.lean`, `ClockGeometry.lean` and
`SphereMeasure.lean` supply the exact existing physical/rotation/sphere objects.
V116 ProfilePolynomials was inspected for normalization; it is not needed as an
import because the endpoint is directly on sphere functions.

From `/Volumes/data/Projects/motu`:

```sh
sh lattice-graph/research/novel-V123-signed-extraction-2026-10-30/check.sh
```

The default order is LatticeIntegral,LatticeClosure,MixedProfile,ProfileWitness,
OddProfileFilter. The script mounts source and V115 dependencies read-only,
writes only to its build output, and runs the existing Linux arm64 Lean4.28 image
with `--network none`. `V123_BUILD_DIR` can select a fresh output directory.
Root additionally owns the comprehensive clean build and generated axiom audit.

The raw author logs are under build/. Successful supplier evidence is
lattice-first.log, closure-second.log, and the ProfileWitness portion of
profiles-eighth.log; the corrected complete endpoint is filter-second.log.
Earlier failed iterations remain diagnostic evidence only. No forbidden
admissions/custom axioms/native shortcuts/raised proof limits occur in these
sources. Every printed successful declaration reports exactly
`propext, Classical.choice, Quot.sound`. Endpoint audits are transitive.
`formalizer-check.log` collects the successful named audits without promoting
the failed earlier iterations.

No processes remain live; all author build commands have completed.
Exact next action: root's fresh combined build at these hashes, then a fresh
independent semantic reviewer. Files are frozen pending that review; no further
author edits are planned.

## Frozen source hashes (SHA256)

- `LatticeIntegral.lean`: `0d10b568879fcc687f15c08ffad9821f1de69ca2570222a9ae3bbfb1afee6e6d`
- `LatticeClosure.lean`: `753c36fda5018366d53b761ff71cf8be65f4b482c06cd1ed84f9edc45d29efb5`
- `MixedProfile.lean`: `c96516e6ebbd3d154861745b3e22d9a222bb886e59247c65382d489738ba278a`
- `ProfileWitness.lean`: `25900b482edd8bd96c950992fff5c57e55269121d2f1643cd50ee4ade51b08fa`
- `OddProfileFilter.lean`: `266167f9d8c913157a5c6eb1782f61e9b974e2d9b8657fcef9c77cb442743183`
- `check.sh`: `4c56af151d1b234cf1daa1aa6864f1b4168c84401c42c3186a7b54ebc4e10f7d`
