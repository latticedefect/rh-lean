# Independent V123 proof review

2026-10-30. Reviewer: `/root/v123_proof_review`, a fresh non-author reviewer.
**PASS at the stated positive-odd-shell profile-exclusion scope.** No mathematical
correction was required. This review authorizes no broader signed calibration,
phase, transfer or RH claim. Root and the coordinator own release integration
and canonical status promotion.

I read the saved `v123-independent-review` packet, project instructions,
`lean-proof-review/SKILL.md`, the current proof map, all five frozen V123 modules
and their substantive V115 suppliers. Recovery passed nine manifests and 295
unchanged files. Only this review file was written; no proof source, prior
release, packet or build artifact was edited, and no proof build was repeated.

## Exact endpoint and intended objects

`DesertOctavian.mixed_profiles_odd_shell_filter`
(`OddProfileFilter.lean:75`) quantifies over every `n : ℕ` with `1 ≤ n` and
`Odd n`, and every `k l : VecZ` with `k ∈ shell n` and `l ∈ shell n`.
It proves that both actual ordered functions

```text
y ↦ fieldNormPoly (leftRotate z (leftRotate x (unweigh y)))
y ↦ fieldNormPoly (leftRotate x (leftRotate z (unweigh y)))
```

on `ClockSphere` differ from

```text
y ↦ fieldNormPoly
  (leftRotate (physicalVec l) (leftRotate (physicalVec k) (unweigh y))),
```

where `x = physicalVec mixedX12` and `z = physicalVec mixedZ12`.
The first profile argument acts first. The endpoint expands these functions
literally; it is not a polynomial proxy, an unspecified collision relation,
a sampled statement, or a statement for finitely many shell indices.
Its only hypotheses are positivity, oddness and the two actual memberships.

`physicalVec k = (1/12) • castZ k` is the existing physical encoding.
`IsOctavian k` is the integer span of the original `Generations.octB`.
The proved `mem_shell` equivalence gives exactly this membership together
with `Generations.normZ k = 144*n`; the coordinate box contains every such
vector by the proved bound. Thus these are complete shells, not selected
subsets. V115's existing `shell_nonempty` also prevents vacuity on positive
odd indices.

The coordinate basis is `(1, √2, √3, √6, i, i√2, i√3, i√6)`.
The proved stored coordinates are `mixedX12 = (12,0,0,0,12,0,0,0)` and
`mixedZ12 = (0,12,0,0,12,0,0,0)`, representing `1+i` and `√2+i`.
`mixedX12_mem_shell` and `mixedZ12_mem_shell` prove membership in shells 2
and 3 through the existing explicit four-square lattice lift.

`star` is the original coordinate multiplication: `star_int_eq` is literal
equality with `Generations.starZ`, and `star_map` transports it to the real
coordinates. `fieldNormPoly` is the existing degree-eight coordinate field
norm, with its previously proved four-embedding-moduli factorization.
No new abstract-number-field identification is assumed here.
`leftRotate u v = (sqrt (normSq u))⁻¹ • star u v` is the existing normalized
left multiplication. Parentheses and multiplication order are preserved;
no associativity of three octavians is used.

`ClockSphere` is the actual unit sphere in `EuclideanSpace ℝ (Fin 8)`.
`weigh` and `unweigh` use the positive metric weights `(1,2,3,6,1,2,3,6)`.
The same witness `profileY = weigh (physicalVec (octB 0))` is proved to lie
on this sphere. Its unweighted coordinates are `(1/2,0,0,0,0,0,1/2,0)`,
and `profileY_unweigh` proves the exact identification used in both orders.

## Supplier and contradiction review

`LatticeIntegral.lean` proves, for arbitrary integer coefficient vectors,
that its four integer quadratic forms equal respectively `normSq`,
`2*cm2`, `3*cm3`, and `cm2-3*cm6` of the physical lattice vector.
`fieldNormPoly_integral_form` is an unrestricted real polynomial identity.
Together these supply `physical_fieldNorm_integral`: every actual physical
octavian has `9*fieldNormPoly` equal to an integer. The integer-valued
property is proved, not an endpoint premise or an external certificate.

`physical_basis_star` in `LatticeClosure.lean` transports the original
kernel-proved `Generations.oct_order` table with its factor 12 through the
physical scale `1/12`. Bilinearity and the explicit integer coefficient
vector `latticeProduct` then prove `physical_latticeProduct` and
`physical_star_closed` for all integer combinations. This discharges
closure over the intended lattice, rather than assuming it.

`fieldNormPoly_two_rotations` proves the exact denominator
`normSq z ^ 4 * normSq x ^ 4`. Positivity comes from actual shell
membership. `orderedSphereProfile_shell_formula` consequently gives
denominator `n^8` for any ordered `(n,n)` pair.

`ProfileWitness.lean` proves the rational casts agree with the actual
physical vectors. Its raw nested-product evaluations are exactly 1 and
1089 in the two orders, using ordinary kernel-checked rational arithmetic.
After the common denominator `3^4*2^4 = 1296`, the proved values of
**nine times** the normalized profile at `profileY` are `1/144` and
`121/16`. These are not asserted values of the unmultiplied profiles.

`ordered_shell_profileY_integer` applies the proved closure twice to
`l ⋆ (k ⋆ profileY12)` in physical coordinates, followed by universal
integrality. Therefore nine times every target profile at this witness
is `a/n^8` for an integer `a`. Equality with the first mixed profile
would imply the integer equality `n^8 = 144*a`; equality with the
second would imply `121*n^8 = 16*a`. Positivity permits clearing the
real denominators; exact casts give integer equalities. Reduction modulo
2 contradicts `Odd n` in both cases. The private parity lemmas are
covered transitively by the audited public endpoints.

The two public inequalities, `mixed_profile_forward_ne_odd_shell` and
`mixed_profile_reverse_ne_odd_shell`, use equality of sphere functions
only to evaluate both at this valid common witness. The final conjunction
therefore has exactly the intended quantifiers and no hidden integrality,
closure, primitivity, calibration or source-nonvanishing premise.
V116 `ProfilePolynomials.lean` was checked for normalization consistency;
it is not imported or needed to replace the literal sphere endpoint.

## Build, axiom and provenance evidence

The reproducible combined command is

```sh
sh lattice-graph/research/novel-V123-signed-extraction-2026-10-30/check-all.sh
```

I inspected `check.sh`, `check-all.sh`, `prepare-audit.py`, `Audit.lean`,
`audit-declarations.json`, and the complete `lean-full-check.log`.
The root-owned fresh run completed with exit 0 and the terminal marker
`V123_BUILD_COMPLETE .../build-verified.gWxkvF`. Its output directory
contains the five newly compiled modules plus `Audit.olean`. `set -eu`,
a fresh output directory, sequential compilation and `/out:/v115` import
precedence ensure the final audit imports these rebuilt V123 modules.
Sources and frozen V115 dependencies were mounted read-only; network access
was disabled. Earlier author logs and stale supplier oleans are not the
validation basis for this verdict.

The complete log is diagnostic-free. All **40/40 public declarations**
listed in `audit-declarations.json` have named transitive axiom results in
the final audit, including the universal integrality and closure suppliers,
the actual evaluations and the final endpoint. All axiom sets are subsets
of `{propext, Classical.choice, Quot.sound}`; the final endpoint uses exactly
these three. Private helpers are included transitively. Source inspection
and the supplementary scan found no admissions, unproved custom axioms,
native shortcuts, unsafe implementations or raised proof limits.
Ordinary `decide` and `norm_num` are kernel-checked uses, not `native_decide`.

The log records Lean 4.28.0, aarch64 Linux, Lean commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, and image
`motu-lean-audit:lean4.28.0-arm64` with ID
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
A read-only, network-disabled query of the image's `lean-toolchain` and
`lake-manifest.json` confirmed `leanprover/lean4:v4.28.0` and mathlib
`v4.28.0`, revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

All five frozen Lean hashes and `check.sh` match `formalization-notes.md`:

| File | SHA256 |
| --- | --- |
| LatticeIntegral.lean | `0d10b568879fcc687f15c08ffad9821f1de69ca2570222a9ae3bbfb1afee6e6d` |
| LatticeClosure.lean | `753c36fda5018366d53b761ff71cf8be65f4b482c06cd1ed84f9edc45d29efb5` |
| MixedProfile.lean | `c96516e6ebbd3d154861745b3e22d9a222bb886e59247c65382d489738ba278a` |
| ProfileWitness.lean | `25900b482edd8bd96c950992fff5c57e55269121d2f1643cd50ee4ade51b08fa` |
| OddProfileFilter.lean | `266167f9d8c913157a5c6eb1782f61e9b974e2d9b8657fcef9c77cb442743183` |
| check.sh | `4c56af151d1b234cf1daa1aa6864f1b4168c84401c42c3186a7b54ebc4e10f7d` |
| check-all.sh | `e98e1f5f6322f6a01f5f6b78b74e7dbc7ab9ac2d4a0dbd6cc764335013a7926a` |
| prepare-audit.py | `a05b3ae06e445de03054b8b022c013334dcfc4b17f50d0d26606cac59c18b8f0` |
| Audit.lean | `9d89463d83f6db6d7bfdd4a56d90d0d57bbc8818145fe26366c52713fc946689` |
| audit-declarations.json | `55bb56d52abdde358b47a04792da843f6f1aec4f08ddbd9285d32d30ec764757` |
| lean-full-check.log | `fd464ed25596a6d2a099e118dee3d848f0630267b4f8b723b293e69513019230` |

The imported frozen dependency directory is
`../novel-V115-lean-foundations-2026-10-29/build-verified.nvpuCC`.
Its corresponding eight source files all match the intact V115
`VALIDATION.json` manifest:

| V115 source | SHA256 |
| --- | --- |
| OriginalOctavians24.lean | `65db7bd884837aad5b502ec7e060af4d9cf5611cdc8e2d19edbe66cb329e8458` |
| OctavianTypes.lean | `e7a8336763fa0068bc611df9171c3d2c963f24c9c3405efaa66165e70e7a0dc2` |
| OctavianLattice.lean | `2a2b692a0803328a05cf1f0fc7a11345dabb4bad5974a3ce86069574cb369fa0` |
| ClockAlgebra.lean | `02dbcd9f1c9ff4afbbb14641e4d1f99d3d3b08c6c8ea3fe8ccb8cd7574baa63e` |
| MetricCoordinates.lean | `c5599c86d9d4626c4656a61e4dac73a69ec218ad36ae28a35a09af1b03e4af9c` |
| ClockGeometry.lean | `d8b6de8220ecac3c9dc4b179a4ab76291c0bb97ea10f6dea2b9c1ab8aaf12777` |
| PhysicalLifts.lean | `7406ee4804eba85f41eff4b3188b5a401158658af1127c1c3ea2d4c785994792` |
| SphereMeasure.lean | `16aba049ffd0ec5b226e9ade8d66967fb2c0f5511c3a210050e92bcc60cce4e1` |

The V115 manifest hash is
`ad84182ae998fe77c132bb11802bed8958cca49266d2630e7cdd20bf387e5ba3`.
Its saved combined log and `REVIEW-model.md` / `REVIEW-algebra.md` also
match that manifest. I checked the relevant named supplier audits in the
saved log, including `Generations.oct_order`, complete-shell membership,
the four-square lift, scalar/cast/rotation identities and sphere coordinate
bridges. They use only permitted axioms. `OriginalOctavians24.lean` remains
byte-identical to `lean-generations-2026-10-26/Generations/Octavians24.lean`.
This reuses intact prior validation; it is not a fresh V115 rebuild.

## Scope retained after PASS

The result excludes two specified actual mixed profile functions from every
positive odd `(n,n)` target profile, hence covers odd prime powers. Function
inequality means a common witness distinguishes them; it does not claim
pointwise inequality at every sphere point. No statement about equality or
inequality of phases at every height, almost-everywhere phases, orthogonality,
or quantitative decay is established by this bundle.

For the four-word source reader, net signed multiplicities of these profile
classes, all remaining source classes, full calibration and a controlled
original-weight comparison remain open. Other source paths may contribute
to the same classes and cancel. The candidate does not estimate the reader's
signed arithmetic sum and does not prove an original-Mangoldt-weight gate
bound, including the required prime powers, taper, exact integer cutoffs and
actual-height quantifiers. Universal polynomial primitivity is neither
assumed nor proved.

Uniform octavian transfer, an independent signed every-height inequality,
and the exact growing-height gate-to-RH implication remain distinct open
obligations. The previously proved actual-height connection is preserved.
The correct next use of this theorem is an arithmetic support constraint in
further calibration work; no RH conclusion follows from this scoped PASS.
