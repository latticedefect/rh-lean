# Independent V126 proof review

Verdict: **PASS at the stated scopes** of the six outer-factor theorems and
six local-congruence theorems, plus the integer-form definition. Reviewer:
`/root/v126_review`, a fresh nonauthor, 2026-10-30. No proof source was edited.
This review does not prove scalar integrality (P), the full signed sum (T),
literal calibration, uniform transfer, a signed bound, or RH.

## Exact claims and semantic review

All names below are in `DesertOctavian`.

`OuterFactor.lean` contains exactly these six public declarations:

- `orderedVectorProfile_conjugate_input`
- `single_shell_vector_integer`
- `ordered_integral_outer_integral`
- `ordered_profile_collision_outer_integral`
- `mixed_ordered_integral_outer_integral`
- `mixed_profiles_coprime6_outer_integral`

The principal theorem at line 36 quantifies over every positive natural pair
`m,r` with `Nat.Coprime m r`, every actual `x ∈ shell m`, `z ∈ shell r`, and
every physical octavian input. Its premise is integrality of nine times the
ordered profile **on the entire lattice**. The first factor rotates first;
the conclusion concerns the second, outer factor. It is not an assertion
that eight basis tests alone supply the entire-lattice premise.

The proof evaluates the premise at the actual lattice product
`octConj(x) ⋆ u`. V123 closure and V125 conjugation preserve membership.
V115's proved `star_octConj_right` gives the nonassociative inverse identity
without assuming associativity. Degree-eight homogeneity and the normalized
rotation formula yield `m^4` times the outer profile. The latter independently
has integer numerator over `r^4`; V125's integer Bezout argument removes the
coprime denominators. Positivity hypotheses exclude zero denominators.

The collision corollary additionally assumes positive `n`, coprimality of
`n` with `m*r`, and equality of the actual functions on `ClockSphere` with a
complete `(n,n)`-shell profile. V125 supplies the homogeneous all-vector
extension and all-lattice integrality. The two mixed corollaries preserve
which factor is outer: norm three in order `(x,z)`, norm two in order `(z,x)`.
No shell cache, residue classification, scalar-integrality premise, or
analytic estimate is hidden in these proofs.

`LocalCongruence.lean` contains `fieldIntegerForm` and exactly these theorems:

- `fieldIntegerForm_dvd_sixteen`
- `fieldIntegerForm_dvd_eightyone`
- `fieldIntegerForm_dvd_1296`
- `latticeFieldInteger_dvd_sixteen`
- `latticeFieldInteger_dvd_eightyone`
- `latticeFieldInteger_dvd_1296`

For arbitrary integers `N,Q,C,E`, the first three prove the stated
equivalences at moduli 16, 81 and 1296, under `2 ∣ N`, `3 ∣ N`, and `6 ∣ N`
respectively. The integer polynomial is exactly V123's polynomial
`(3N²+Q²+2QE−2E²−C²)²−2(3NQ−C(Q−2E))²`. Private integer residue arguments
use ordinary kernel-checked tactics. The last three specialize definitionally
to the original coefficient forms `latticeN/Q/C/E` and `latticeFieldInteger`,
for every coefficient vector; they do not classify admissible factors.
V123's `latticeFieldInteger_eval` identifies this integer with nine times the
actual physical field norm, using the established scale `/12`.

These are completed universal reductions. Applying them to the particular
product coefficient vectors and assembling the remaining classifications
into (P) is a separate proof obligation. Scalar coordinate zero of the
octavian product is not a complex-embedding real part.

## Build, dependencies, and axioms

Root's fresh command was `sh check-all.sh`, from this release, with output
captured in `lean-full-check.log`. Root reported exit status zero; the reviewer
read the entire clean log, including the final marker:

```text
V126_BUILD_COMPLETE /Volumes/data/Projects/motu/lattice-graph/research/novel-V126-scalar-congruence-2026-10-30/build-verified.HUIMF6
```

The script first verifies preserved V125 evidence, creates a new empty build
directory, then builds both proofs and both audit modules. Lean is 4.28.0,
commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, linux/arm64; mathlib revision
is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
Builds use no network and default proof limits; source mounts are read-only.
Preserved dependencies are reused, not unnecessarily rebuilt.

The reviewer independently matched both author freezes (10 captured files
each), all 56 outer-factor dependency paths, and all 47 local-congruence
dependency paths to their saved hashes, including source/olean pairs. The
substantive V115/V123/V125 supplier statements above were inspected directly.
The four new Lean files contain no admissions, custom unproved axioms,
native-decision shortcuts, or proof-limit overrides. The local irreducibility
attribute on `shell` changes elaboration only; `mem_shell` still identifies
the original complete shell.

The fresh log has 36 named transitive axiom outputs, 35 distinct names:
all 13 new public declarations and 22 distinct upstream suppliers.
`physical_fieldNorm_integral` is intentionally audited twice. The union is
exactly `propext`, `Classical.choice`, `Quot.sound`; the definition and one
supplier use smaller subsets. Audit coverage matches both source inventories.
The log has no error, warning, or admission diagnostics.

## Reviewed SHA-256 pins

| File | SHA-256 |
| --- | --- |
| `formalization/OuterFactor.lean` | `294fdb6aaa87e385bb5c1832e50b6782b16ae46e45a77d2a9cbbbcf94a855ffd` |
| `formalization/OuterFactorAudit.lean` | `e6e8b4606166ec7e6d128b99a18de9840cc00f6976f8f544b03cb1f6d935fe2c` |
| `local-congruence/LocalCongruence.lean` | `730c9c7d9883036e8cb82afa714cdd26fe06e4756316feb113726672a0af09a4` |
| `local-congruence/LocalCongruenceAudit.lean` | `f46a026ad48b840d9eebb1795640acfd4b4edfe89eaec17dd97978bc12ada4ea` |
| `lean-full-check.log` | `0358d5f1e20f52fec0f1f0a24207671b77ef8b15b0302e5c2755bc96a034e4e3` |
| `check-all.sh` | `a69423cc51f455b5a5f3837dff05a7bbe79a684d349d8b70c8c1eefadb764103` |
| `TOOLCHAIN.json` | `831a2c9138ef43a25b68971e0327cfc29b611d957c4d7654b953639ba2ce6d1b` |
| `formalization/AUTHOR_FREEZE.json` | `28ed5b72579d4c0b23573959100f14c33e92d40b8c2e86772e7ac4ded9ac06bc` |
| `local-congruence/AUTHOR_FREEZE.json` | `8bbda2493f9e6355bd51c7f9033a78d2f87a76a2e0bfb004ae7cfd7a4d9be8af` |
| `formalization/DEPENDENCIES.json` | `c4145d09d7ffdde73bd86efa17ea1a5703d8dcb61c71e56d16deb767a8f75436` |
| `local-congruence/DEPENDENCIES.json` | `481c4ab83708051787b13beac7c7da0fc3f986f1622e3de01038b21484ad4026` |

Root and coordinator own canonical promotion/integration. Any changed proof,
dependency, or audited endpoint requires reassessment before reusing this PASS.
