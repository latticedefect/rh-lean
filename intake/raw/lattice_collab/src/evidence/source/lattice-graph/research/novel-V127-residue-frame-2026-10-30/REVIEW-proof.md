# V127 independent proof review

**PASS at the stated scope.** Reviewer `/root/v127_review` authored none of
these proofs and made no proof or dependency edits. Final review: 2026-10-30.
The release establishes the original profile/congruence bridge, exact frame
facts and conditional norm-two axes, the standalone modulo-three residue
restriction, and the actual forward-order norm-three outer-factor parity
consequence. It does **not** establish scalar integrality P, complete signed
sum T, literal calibration, or any of the three RH obligations.

## Semantic review

The original `latticeVec`, `IsOctavian`, `physicalVec=k/12`, `latticeN,Q,C,E`,
`Generations.octB`, and V123 `latticeProduct` are retained. No empirical table,
shell cache or unproved custom axiom supplies a proof premise.

**Bridge (14 public theorems).** `latticeVec_mem_shell_iff` connects the actual
complete shell to the original integer norm, for every coefficient vector and
natural shell index. `latticeN_product` follows the actual physical product.
The single/ordered coefficient formulas and integral iff statements retain nine
times the degree-eight field-norm profile and the fourth powers of the factor
norms. In particular, the ordered numerator is exactly
`latticeProduct d (latticeProduct c v)`; no associativity or order interchange
is used. Norm multiplicativity supplies the hypotheses of V126's 16/81/1296
congruence equivalences. `mixed_all_lattice_integral_iff` and the norm-two/three
complete-input equivalences unpack `IsOctavian` into arbitrary original integer
coefficients. They do not replace all inputs by basis tests. The two
`mixed_integral_norm_*_outer` endpoints use V126's proved coprime extraction,
yielding norm three for order (2,3) and norm two for order (3,2).

**Frame (3 definitions, 13 theorems).** The frame, raw axes and original axis
coefficients preserve the saved order. The frame is twice the saved V125 matrix;
the actual raw and coefficient reconstruction weights are explicitly `D_i/4`.
Ring proofs check reconstruction against `Generations.octB` and the identity
`sum D_i^2 = 8*latticeN c`. All frame entries have parity `c 1`.
`norm_three_even_of_five_frame_dvd_three` uses its explicit five-divisibility
premise: odd common parity makes those entries nonzero and contributes at least
45, whereas norm three gives 24. The generic integer-square and finite-sum
bounds are valid for arbitrary integer modulus, including zero.
`norm_two_signed_axis_of_even` retains the explicit first-seven-even premise;
norm two then forces a single frame coordinate ±4, and reconstruction gives
one of 16 signed axes. That premise has not been proved by this release.

**Residue (42 definitions/abbreviations, 65 theorems).** The four cast bridges
identify the modular forms with the original integer forms. `residueProduct_cast`
and `residueProduct_basis` retain the order `c⋆basis_j` and the unchanged
`Generations.octC` coefficients. Each of the eight basis-action formulas is
proved against that table. All 24 reduced quadratic formulas are linked to
those actual products by ring identities with a discrepancy divisible by three.
The Python generator and historical JSON are not logical inputs.

`residueTests_seven` uses 27 ordinary-kernel `decide` cases, each universally
quantifying five `ZMod 3` coordinates. `fin_cases` exhausts the first three
coordinates, covering all 3^8 assignments. `standalone_normThree_residues`
therefore proves, for every original integer coefficient vector c, that
`3 ∣ latticeN c` together with all eight original basis-product Q/C/E
congruences implies reduction into
`0, ±e6, ±e7, ±(e3−e5+e6−e7)`. This is a necessary residue restriction. It
neither asserts the converse nor treats basis tests as sufficient for the
all-input profile-integrality premise.

**Assembly (6 public theorems).** `seven_residues_frame_count` transports the
seven modular cases to at least five actual integer frame entries divisible
by three. `norm_three_even_of_basis_congruences` combines this with the exact
norm-three bound, removing the earlier unproved frame-count premise.
`norm_three_all_integral_even` and `mixed_two_three_integral_outer_even` derive
the necessary basis tests from the original complete-input hypotheses.
`mixed_shell_two_three_outer_even` extracts coefficients using actual shell
membership. Finally, `coprime_return_norm_three_outer_even` applies V125's
proved collision-integrality supplier: for every positive natural n coprime
to 6, every actual x in shell 2 and z in shell 3, and every actual a,b in shell n,
equality of their ordered sphere profiles implies
`∃ d : VecZ, latticeVec d = z ∧ 2 ∣ d 1`.
This quantifies the entire actual shells and keeps the forward order (2,3).
Evenness of this coefficient is not the scalar coordinate of x⋆z.

## Build, axioms and preservation

The final `sh check-all.sh > lean-full-check.log 2>&1` run exited 0 and has no
warnings or errors. It built six proof modules and four audit modules into the
fresh `build-verified.3E1NBi` directory. The inspected script uses the pinned
Lean 4.28.0 Linux/ARM64 image with networking disabled and read-only source and
preserved-dependency mounts. Assembly resolves the newly built modules from
`/out` first. All ten final oleans independently hash-match the final author
outputs; all 45 frozen file entries and 244 dependency/guidance entries match
current bytes. The substantive earlier suppliers were read directly and their
preserved validation reused. Initial canonical recovery passed 13 manifests /
503 unchanged captured files; no broad mathematical audit or external scan was
repeated. The incremental preservation record retains 7,224 unchanged prior
Lean sources and exactly ten additions; each new source hash was independently
matched to this review. The inspected release verifier rechecks that baseline.

All **143 public declarations (98 theorems and 45 definitions/abbreviations)**
are covered by their exact named per-bundle `audit-declarations.json` inventories
and audit sources. The final log has **188 audit outputs, 173 distinct names,
and 30 distinct upstream names outside V127**. Exact name multiplicities match
all four audit modules. Transitive axioms are only `propext`,
`Classical.choice`, and `Quot.sound`. No admissions, custom unproved axioms,
native-decision shortcuts, or raised proof limits occur. The sole source option
is `set_option linter.unusedSimpArgs false`, which changes a linter only.

Toolchain: Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`; image
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`;
mathlib `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

The original residue author log and first combined build had eight linter
warnings, despite the original clean-build metadata. Their exact snapshots
remain in `superseded-author-snapshots/`. This review checked archive hashes
and every one of the 25 archived residue/assembly freeze entries. The final
source delta is exactly two unused-parameter renames and six unnecessary
`<;>` to `;` tactic changes. No theorem statement or definition value changed;
assembly theorem/audit sources are unchanged. Fresh clean author and combined
builds validate the corrected hashes below. The generator remains unchanged
with the cosmetic post-generation step documented.

## Final reviewed SHA-256 hashes

| Proof source | SHA-256 |
| --- | --- |
| `bridge/ProfileCongruence.lean` | `625535f2eeee28ecd82d979d2469e892795a3393b1d97df694da8dc21c6c4942` |
| `frame/IntegerFrame.lean` | `55be85618a778860862a773f45880932269db0e06f6d120499c3468856344e57` |
| `residue/ResidueData.lean` | `6dfc7bcc1f0f9e2863af4cbdbc33579c4e79a674877ab2d43f175584dbd05ee4` |
| `residue/ResidueCertificates.lean` | `5a9d960e6a27e692b71b22dbe48968d4bc15204586c4e3d88821574eac3f63b8` |
| `residue/NormThreeResidue.lean` | `7a1dee020f918968439446486a8b3a16a3e2c04ea4cf0662b082c848dffc6c9a` |
| `assembly/NormThreeParity.lean` | `2b159d72c0fe3b7389a6c9209f1de1bdcfe9c3a94e4647951429457ffbeef087` |

| Audit source | SHA-256 |
| --- | --- |
| `bridge/ProfileCongruenceAudit.lean` | `f11d9d7ae6311d439501440b822595f273969771fdbe39492602e326e340fdaa` |
| `frame/IntegerFrameAudit.lean` | `9ec27dfe873504e848c7d19f3d077b877c9efe95a2b539405f58dc134b4de014` |
| `residue/ResidueThreeAudit.lean` | `cff01869efb4feabcf05e30ea110ff4c3484b8bec47e1f830f95ec830e92614a` |
| `assembly/NormThreeParityAudit.lean` | `4ee3281f676e802c8b715d9887db201d95d1ddf662a2dc7b8bbfd5ce55ed3a88` |

| Frozen evidence | SHA-256 |
| --- | --- |
| `bridge/AUTHOR_FREEZE.json` | `1434d35c3d5c7328b614317ffbfd71925f11a37f26525258ac7b3c6cc182d429` |
| `frame/AUTHOR_FREEZE.json` | `167c9cf77194a73862e8122d98f25afda00ee510d68102156ef2e1241e785daa` |
| `residue/AUTHOR_FREEZE.json` | `ef306c0b278220eb5e2714c28cdde2f62506226f00bdd1660e5390de91a918fa` |
| `assembly/AUTHOR_FREEZE.json` | `493df974976cabfd2a4a453713266ec2364a827d7f6ef9387fd3c7c57e9cc82a` |
| `lean-full-check.log` | `1f767eebf36a1c9ec442e83345d4b8d3c9197e9363af0efe0a3415215f00b3e0` |
| `incremental-sources.json` | `5858fd756d9101e228577667e0754e26a87a8e78a83ff5db9a20efb5281cf86c` |
| `check-all.sh` | `11cf8d5539a125d353923ddd2f90fa6835ff5a4e1997a1d8eb87eabf875bf8f1` |

## Remaining obligations

No mathematical corrections remain for the stated release. The norm-two
standalone residue restriction, reverse-order transported modulo-three
restrictions, and mixed modulo-two trace identity remain separate missing
suppliers for P. Neither the forward-order parity consequence nor the
conditional axis theorem closes P. Complete signed-sum reindexing T and
literal calibration remain open. Uniform actual transfer, the independent
original-weight signed bound at every required height/cutoff, and the exact
growing-height gate-to-RH implication remain distinct open obligations.
