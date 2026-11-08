# V125 independent proof review

2026-10-30. Reviewer: `/root/v125_review`, fresh nonauthor of both bundles and the discovery. **PASS at the exact scope below.** This verdict covers the unchanged frozen sources, root's fresh combined build, and all named transitive axiom audits. Root owns release integration and the coordinator owns canonical promotion.

I read the applicable AGENTS instructions, current workflow/packet/proof map, local `lean-proof-review` skill and release requirements. Recovery passed: 11 manifests and 405 unchanged files. I read both complete proof modules and the substantive source suppliers. I independently matched both author-freeze manifests and all 46 entries in each identical dependency manifest: 23 source files and 23 compiled dependency files from the preserved V115/V123 releases. No frozen source was edited.

## Intended objects and denominator theorem

The imported definitions are literal: `VecR = Fin 8 → ℝ`, `VecZ = Fin 8 → ℤ`; `latticeVec` uses the original `Generations.octB` table, `IsOctavian` means an integer coefficient preimage, and `physicalVec k = k/12`. The canonical finite `shell n` has exactly the lattice members of stored norm `144*n`, by `mem_shell`; no cached enumeration or theta count enters the proofs. `normSq` uses weights `(1,2,3,6,1,2,3,6)`, `star` is the original nonassociative multiplication, and `fieldNormPoly` is the established degree-eight coordinate polynomial. `leftRotate x v = (sqrt(normSq x))⁻¹ • star x v`. `orderedSphereProfile x z` rotates by x first and z second on the actual sphere, through `unweigh`.

`orderedSphereProfile_eq_iff_vector` correctly extends equality from every actual unit-sphere point to every real vector by the proved degree-eight homogeneity and `weigh`/`unweigh` inverse identities. Zero is covered by the upstream radial theorem. The converse restricts to the sphere; there is no sampled-input substitution.

`ordered_shell_vector_integer` uses actual lattice closure twice and the proved `physical_fieldNorm_integral`. For positive m,r it exhibits an integer numerator for nine times the mixed profile at **every** physical lattice input, over `(m*r)^4`. `ordered_equal_shell_vector_integer` gives `n^8` for two norm-n factors. These are exact displayed denominator representations, not assertions that the fractions are reduced.

`integer_of_coprime_denominators` supplies a genuine integer Bezout combination, with nonzero denominators explicit. `ordered_profile_collision_integral` consequently proves: for every positive m,r,n with `Nat.Coprime n (m*r)`, and actual x,z,a,b in shells m,r,n,n, equality of their complete sphere profiles implies nine times the common homogeneous profile is integral on every physical lattice vector. `mixed_shell_vector_integers` and `mixed_profiles_coprime6_integral` specialize this to both source orders `(2,3)` and `(3,2)` and every positive n coprime to 6. They establish a necessary condition, not its sufficiency or a classification of all collisions.

## Integral-real-part pairing

Here `Re` means the octavian scalar coordinate 0 of the ⋆ product, not a complex-embedding real part. The coordinate proofs of `star_left_moufang` and `star_sandwich_coordinates` preserve the parentheses of ⋆. For `normSq x = 2` and `p = Re(x⋆z)`, they establish

`z' = p*x − conj(z) = ((x⋆z)⋆x)/2`,

`leftRotate z (leftRotate x v) = leftRotate (conj x) (leftRotate z' v)`.

The mate preserves z's norm and the real part p, and applying `(x,z) ↦ (conj x,z')` twice recovers both factors. These are identities of complete linear maps on every real vector, stronger than equality of field-norm profiles. The proof does not interchange ⋆ with ordinary field multiplication.

The actual lattice construction is `sandwichMateZ p k l = p • k − conjZ l` with **p an integer**. Its physical identification, lattice membership, norm-shell membership, real-part preservation and involution are proved. `IntegralSandwichDomain m p` explicitly retains membership in shells 2,m and `Re(physicalVec k ⋆ physicalVec l) = p`; it does not derive this integer condition from a coprime6 collision. `sandwichShellMap` and `sandwichShellEquiv` are actual involutions/equivalences on this domain for every natural m and integer p. The formulas even permit m=0 using Lean's total rotation definition; the intended mixed-source application is m=3 and is positive.

`SignedSandwichHistory = Bool × IntegralSandwichDomain` retains both ordered histories. True means `(2,m)`, false `(m,2)`. Flipping the Boolean and applying the shell involution reverses the integer sign, has no fixed point, and preserves the complete normalized map in either order. `signedSandwichMap_test_cancel` therefore proves a **per-pair** cancellation for every such history, every actual sphere input and arbitrary `F : VecR → ℂ`. No clock approximation or restriction of F is present. This is not yet a theorem summing all source paths or matching the literal V114 calibration normalization.

The remaining supplier is `matching a positive coprime6 return profile ⇒ Re(x⋆z) ∈ ℤ`, for both source orders, or an equivalent complete actual-shell classification. Finite-sum reindexing over all matching paths and calibration normalization are also outstanding. The denominator result alone does not establish the real-part condition. These scoped Lean results close neither uniform H−G transfer, the original-weight signed every-height inequality, nor the exact growing-height RH implication.

## Build and axiom validation

Root's `sh check-all.sh` fresh validation completed with exit 0 in `build-verified.poTiQQ`. I inspected the entire `lean-full-check.log`: Lean 4.28.0, aarch64, commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`; all four modules `DenominatorBridge`, `Audit`, `SandwichPairing`, `PairingAudit` built; the final `V125_BUILD_COMPLETE` marker is present; no warning/error diagnostics occur. The immutable Docker image is `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`. The check scripts use this image, read-only source/dependency mounts and default Lean limits. `TOOLCHAIN.json` records the root's read-only query of the image's `/opt/lean-audit/snapshot/source/lake-manifest.json`: mathlib revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, input revision `v4.28.0`. I inspected this saved pin/query record; the immutable image and compiled dependency hashes identify the build inputs.

I matched the 9 denominator and 35 pairing public declarations against their audit modules and the fresh log, with no omitted public declaration. The eight additional named upstream suppliers are `homogeneous_eight_eq_of_sphere_eq`, `physical_star_closed`, `physical_fieldNorm_integral`, `fieldNormPoly_two_rotations`, `physicalVec_norm_shell`, `physicalVec_norm_pos`, `leftRotate_smul`, and `fieldNormPoly_smul`. All 52 distinct named transitive axiom outputs contain only `propext`, `Classical.choice`, `Quot.sound` (some subsets). Sources and scripts contain no admission, custom axiom, native-decision shortcut, or raised proof limit. The local `irreducible shell` attributes only prevent enumeration during elaboration and introduce no assumption or limit change.

The new audit coverage is listed verbatim below. Definitions and equivalences are included; imported/private proof dependencies are covered transitively.

`formalization/DenominatorBridge.lean` (9):

```text
DesertOctavian.orderedVectorProfile
DesertOctavian.orderedVectorProfile_smul
DesertOctavian.orderedSphereProfile_eq_iff_vector
DesertOctavian.ordered_shell_vector_integer
DesertOctavian.ordered_equal_shell_vector_integer
DesertOctavian.integer_of_coprime_denominators
DesertOctavian.ordered_profile_collision_integral
DesertOctavian.mixed_shell_vector_integers
DesertOctavian.mixed_profiles_coprime6_integral
```

`pairing/SandwichPairing.lean` (35):

```text
DesertOctavian.star_left_moufang
DesertOctavian.star_sandwich_coordinates
DesertOctavian.sandwichMate
DesertOctavian.sandwichMate_eq_half_sandwich
DesertOctavian.sandwichMate_norm
DesertOctavian.sandwichMate_realpart
DesertOctavian.sandwichMate_involutive
DesertOctavian.sandwichMate_intertwines
DesertOctavian.sandwichMate_rotations
DesertOctavian.latticeVec_integer_sub
DesertOctavian.isOctavian_integer_sub
DesertOctavian.sandwichMateZ
DesertOctavian.physicalVec_conjZ
DesertOctavian.physicalVec_sandwichMateZ
DesertOctavian.sandwichMateZ_isOctavian
DesertOctavian.sandwichMateZ_involutive
DesertOctavian.sandwichMateZ_mem_shell
DesertOctavian.sandwichMateZ_realpart
DesertOctavian.sandwichMateZ_rotations
DesertOctavian.IntegralSandwichDomain
DesertOctavian.sandwichShellMap
DesertOctavian.sandwichShellMap_involutive
DesertOctavian.sandwichShellEquiv
DesertOctavian.sandwichShellMap_rotations
DesertOctavian.sandwichShellMap_profile
DesertOctavian.SignedSandwichHistory
DesertOctavian.signedSandwichMap
DesertOctavian.signedSandwichSign
DesertOctavian.signedSandwichRotation
DesertOctavian.signedSandwichMap_involutive
DesertOctavian.signedSandwichEquiv
DesertOctavian.signedSandwichMap_sign
DesertOctavian.signedSandwichMap_no_fixed_point
DesertOctavian.signedSandwichMap_rotation
DesertOctavian.signedSandwichMap_test_cancel
```

## Reviewed SHA-256 evidence

Both complete `AUTHOR_FREEZE.json` manifests matched, including author logs, notes, audit lists, check scripts and the pairing author oleans. Both copies of `DEPENDENCIES.json` are identical and all their entries matched. The hashes below pin the reviewed public proof and fresh validation evidence.

| Artifact | SHA-256 |
| --- | --- |
| `formalization/DenominatorBridge.lean` | `f5e8918896a0f3987322c8abeb5152f1f82bdb2e734eacb7f6ede84be1aaa3ec` |
| `pairing/SandwichPairing.lean` | `017452ecb9d9792352bfe338bb4171ad3d95f0c80ca5004856debdf74be61edc` |
| `formalization/Audit.lean` | `4de89e58cc50ca0588d8b7759566b53c18af3f300a8b6bc246ff63178a4f8c1c` |
| `pairing/PairingAudit.lean` | `30f6fc6235c6c58d23c1357b27d83e9e8f5bc37a53649915389fea9fc185f333` |
| `formalization/DEPENDENCIES.json` | `6749dd3bed12c33a6684c5dda3db55b8244a23e47e54ddc60cbd1b5a5b1e686c` |
| `formalization/AUTHOR_FREEZE.json` | `1f1abc7f3197ac52bc8bbc2ebb4e5581a401d98ed65935ca693cca5517e251bc` |
| `pairing/AUTHOR_FREEZE.json` | `1f08d9247aacf26e03181e274e8d3b69fe696961301940f318c704c22bd51d47` |
| `TOOLCHAIN.json` | `831a2c9138ef43a25b68971e0327cfc29b611d957c4d7654b953639ba2ce6d1b` |
| `check-all.sh` | `73c0b03731020363aacb7a5b847ff31d252e2f7349166034504a09d769f91739` |
| `lean-full-check.log` | `931a77fabd14c612257d2d73d9e096d94ad607da8e3df6b846ac7e8f200c24bc` |

No correction to the frozen proof sources is required at this scope. No review job remains live. Any later source/dependency change requires reassessment.
