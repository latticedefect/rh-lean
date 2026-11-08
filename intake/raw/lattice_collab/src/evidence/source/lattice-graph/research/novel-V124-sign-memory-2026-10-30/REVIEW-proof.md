# V124 independent proof review

2026-10-30. Reviewer: `/root/v124_independent_review`, a fresh agent that
authored none of the mathematics or proof sources. **PASS at the exact scope
below, including the fresh integrated-source build and named transitive axiom
audits.** Root owns integration and canonical promotion. This review edits
only the two assigned review artifacts.

I read the live coordination workflow, current packet, proof map, applicable
AGENTS instructions, and local `lean-proof-review` skill and release reference.
Canonical recovery passed 10 manifests and 322 unchanged files. I inspected
both complete candidate sources, every public audit entry, build scripts,
author freeze and notes, and the substantive original-model dependencies.
The 17 V115 and six V123 source hashes in their reviewed release manifests
remain unchanged. Their existing build/dependency evidence was reused.

`UnitCompensation.lean` imports V115 `NaturalReturn`; `HistoryWitness.lean`
imports it and V123 `MixedProfile`. The checked suppliers include the literal
`star`, `normSq`, `fieldNormPoly`, `leftRotate`, `physicalVec=k/12`,
`latticeVec`, `IsOctavian`, and `mem_shell`; the actual `ClockSphere`,
`clockRotation`, `sphereRotation`, `sphereFieldNorm` and `sphereClock`;
and the positive-scale equivalence between stored and physical rotations.
These are the original complete-shell objects, not an enumerated substitute.
`shell` is the proved finite set of all lattice vectors with stored norm
`144*n`. `ShellIndex n` indexes every member. `normalizedRotationSum` uses
the reciprocal square root of the full index cardinality. The new
`probabilityShellSum` separately uses the reciprocal literal shell cardinality.
The actual clock is `exp(I*(-(t/8)*log(Q)))`.

The fixed-unit result has no missing mathematical supplier. `unitI_physical`
and `unitI12_mem_shell` identify `i=octB 4/12` in shell one. The explicit
integer map `unitJCoefficients` proves that `unitJ` preserves the lattice;
its norm preservation and involution give `shellUnitJ n`, a permutation of
the entire shell for every natural `n`. `unitJ_conjugation`,
`unitI_intertwines` and `unitI_leftRotate_intertwines` establish the correctly
parenthesized original multiplication and rotation identities. The sphere
transport and `unitI_fieldNorm` then prove invariance of the actual clock
for every real height.

The principal endpoints are:

- `shellRotationSum_unitI` and `normalizedShellSum_unitI`: every positive
  natural shell index, every complex observable invariant under this fixed
  unit, and every actual sphere input. The observable-invariance premise is
  explicit and is fully supplied by `unitISphere_clock` at the clock endpoint.
- `completeShell_insertion`, `completeShell_clock_insertion`, and
  `completeShell_clock_commutator_insertion`: all positive `m,n`, every real
  `t`, every actual sphere point, with the existing square-root shell
  normalization. Insertion is exactly between the two ordered factors.
- `probabilityShellSum_unitI`, `probabilityShell_insertion`, and
  `probabilityShell_clock_commutator_insertion`: the corresponding statement
  with reciprocal-cardinality probability normalization.

The proofs use a literal finite-sum reindexing. No enumeration count, theta
formula, limiting operation, missing invariance hypothesis at the clock
endpoint, or desired signed estimate is assumed. The symmetry concerns the
specified unit `i`; it does not quantify over arbitrary inserted operators.
This is the fixed-i formalization of prior paper symmetry.

The history result concerns exactly four representatives: positive `a` then
`b` and `a'` then `c`, negative `e` then `a'` and `e` then `a`, where
`a=1+i`, `a'=1-i`, `b=sqrt2+i`, `c=sqrt2-i`, `e=sqrt2-1` in the original
field coordinates. `history12_isOctavian`, `history12_mem_shell`,
`historyVec_physical` and `historyVec_norm` provide explicit integral
coefficient witnesses, physical identification, and norms 2,2,3,3,3.
`history_sphere_pair_one` and `history_sphere_pair_two` identify the paired
ordered sphere maps at every input. Consequently
`history_exterior_cancellation` holds for every common pair of sphere maps
`A,B`, every complex-valued test function, and every sphere input. It is
paired equality of complete maps, not merely a zero sum of matrices tested
against a nonlinear observable.

`memoryY12_mem_shell` and `memoryY_normalized_norm` supply the actual sphere
point from `(1+sqrt2+sqrt3)/sqrt6`. `inserted_fieldNorm_formula` retains the
degree-eight scaling and both shell normalizations. Integer raw computations
are kernel-decided and transported through the proved `star_intCast` and
`fieldNormPoly_intCast` identities. `memory_inserted_values` yields
`961/6561` for each of the two positive representatives and `49/81` for each
negative one. `memory_inserted_signed_value` and `memory_insertion_nonzero`
give exactly `-6016/6561 ≠ 0`. The internal unit is the same actual `i`.

There is no sixteen-history or complete-profile-class theorem in this bundle.
The four-history value is not the external sixteen-path value `-24064/6561`.
The inserted witness is a field-norm sum at one actual sphere point, not an
every-height signed clock gain. It does not contradict the complete-shell
compensation theorem. The external counts and coprime-to-6 screen are reviewed
separately in `REVIEW-discovery.md` and supply no premise to either Lean module.

The author-frozen source had a successful build and 66 named transitive audits.
Root's first fresh build is preserved in `lean-first-check.log`, SHA-256
`3d2dd43c983d245aba2c7c33a829365c4f9f2ad7a9cab722ee2507a12e4df681`.
It completed all three modules using Lean 4.28.0 default limits, with three
unused-simp-argument warnings and no error. I matched all 66 public definitions
and theorems one-for-one against `audit-declarations.json`, `Audit.lean`, and
the named log output; every transitive axiom set is contained in `propext`,
`Classical.choice`, `Quot.sound`. Private arithmetic helpers are covered
transitively by the public endpoints. The sources and command contain no
admission, custom axiom, native-decision shortcut, or raised proof limit.

Root then preserved the original history source as `HistoryWitness.author.txt`
and recorded `INTEGRATION_ADJUSTMENTS.json`. I independently compared the
files: the complete diff deletes only the three compiler-reported unused
`Fin.reduceFinMk` simp arguments at lines 68, 76 and 232. No definition,
statement, quantifier, mathematical dependency, or proof step beyond those
unused arguments changes. This semantic reassessment passes. Root also
preserved `check.author.txt` and changed the build command from its unavailable
local Docker tag to the identical previously recorded image ID
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
I inspected that exact diff and the final `check-all.sh`; network isolation,
read-only dependency mounts, module order, and default proof limits remain.
The image lookup failure is retained separately and is not build evidence.

The final fresh run of `sh check-all.sh` exited zero and built all three
modules into `build-verified.TWIPdP`. I inspected the completed
`lean-full-check.log` and independently matched its 66 named audits to the
manifest and `Audit.lean`: no errors or warnings, and only the three permitted
axioms above. It reports Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, with the same image ID and a single
`V124_BUILD_COMPLETE` marker. Its SHA-256 is
`82f1985042a456c3e78c4e9a511378debbbc2229ef42ec4cbd3faa0396326df1`.
The integrated source and preserved author hashes were rechecked after this
run. No further source change is covered by this verdict.

Reviewed source hashes:

| Artifact in `formalization` | SHA-256 |
| --- | --- |
| `UnitCompensation.lean` | `c7187730a1d8af0bcf14ea7c26cbf5fa95d9620203a2565f352c457ce7cf3301` |
| `HistoryWitness.author.txt` | `c553cb4661c187658a571b5f97d61d8733d88016bf1d261032965b98f68e6171` |
| integrated `HistoryWitness.lean` | `70ec2ba3f5bf2c29152608a441ac960438752df80869bc7035d982518560e7a4` |
| `Audit.lean` | `8407d550a1b43ec629fc87e392c8294d9f6105ca1aa5cb60b7a5fccf336d9f95` |
| `check.author.txt` | `4734950278ab2e52bc7d3fa488b5a8abb74aafb0c34a0f47ef3c8c73e774f9a1` |
| integrated `check.sh` | `32a61e48a2fe988cc3c1771c600d3eaef544301a4bde568f1c054f8739643b01` |
| `audit-declarations.json` | `efe9777c892c36c29dfdced9a476f4fa4ded281f2a0abb7a561a1023c806b890` |
| `author-check.log` | `4b67664ba8c93109fcb86810c1c8863eda76e70c4e07bdefa25fcdc61dbf7688` |

No mathematical correction or review item remains outstanding. No reviewer
job is live. Uniform actual transfer, original-weight signed every-height
control, and the exact moving-height RH implication remain open regardless
of this scoped result.
