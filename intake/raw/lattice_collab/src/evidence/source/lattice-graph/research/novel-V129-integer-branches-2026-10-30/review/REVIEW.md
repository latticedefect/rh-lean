# Independent V129 review

2026-10-30. Reviewer `/root/v129_review`, independent of the proof author.
**PASS at the stated actual-lattice branching and fixed-left-continuation scope.**
No mathematical corrections were required. The sign-family screen passes as
source reconciliation/paper derivation, and the bounded probe passes separately
at exact external scope. Root and the coordinator own integration and status
promotion. RH remains open.

I read the project instructions, canonical workflow/current state, proof/sign
maps, saved review packet, `lean-proof-review` skill and proof-release rules.
Recovery passed 15 manifests/663 unchanged files. I reviewed all three current
proof modules, the complete public/supplier audit, actual lattice/physical-scale
and algebra suppliers, V110 provenance, the root integration report, the sign
screen's exact source statements, and the continuation calculation. Only this
`review/` directory was written. No author source or preserved release was edited.

The objects are the original `Generations.octB` integer span, encoded by
`latticeVec c`, with physical vector `physicalVec k = (1/12) • castZ k`.
`mem_shell` is the proved equivalence with original lattice membership and
`Generations.normZ k = 144*n`. Thus the shell assertions retain their physical
scale and use the actual complete shells. `star` agrees definitionally with
the original `Generations.starZ` on integers, and `star_intCast` transports
that multiplication to the real vectors. `fieldNormPoly` is the existing
degree-eight coordinate field norm, with its proved four-embedding-moduli
factorization; no new abstract-number-field identification is assumed.

The reviewed mathematical endpoints are:

- `sameQuarterFiber_at_most_two`: for arbitrary integer coefficient vectors
  c,d whose physical points share N and all three quarter measurements,
  `J(c)=J(d)` or `J(c)=J(d)-24*N(d)*orientation(d)`. The imported integer forms
  equal N, 2b, 3c3 and b−3d6; hence the defined orientation is exactly
  `36*b*c3*d6`, and `J=9*fieldNormPoly`. The proof shows the integer center
  `A=J-12*N*orientation` and the orientation square are constant on each fiber.
  Equality of squares over integers gives the two signs. The accompanying
  quadratic identity, candidate-collapse condition, and J/orientation equality
  equivalence at nonzero N have exactly the stated hypotheses. This gives at
  most two candidate outputs; it does not assert universal occupancy or a
  lattice operation implementing an arbitrary sign flip.
- `witness_fiber_outputs`: the complete represented actual quarter fiber of
  the V110 norm-three reference has integer outputs exactly `{241,457}`.
  Both concrete coefficient vectors are checked against the original basis,
  lie in shell 3, and have quarter measurements `(17/2,26/3,15/2)`, center 349,
  and orientations −3,+3. The forward direction uses the universal two-value
  theorem; the reverse direction supplies both actual witnesses. This is a
  full fiber statement, not only two sample evaluations. V110 already supplied
  the paper mechanism and witnesses; V129 formalizes the actual-lattice scope.
- `latticeFieldInteger_nonneg` and `sameQuarterFiber_single_of_reflected_negative`:
  the existing factorization proves nonnegativity on actual physical vectors,
  and a negative reflected candidate is consequently impossible. There is no
  positivity assumption imported as an unproved premise.
- `continuation_input_fiber_singleton`: the complete actual quarter fiber of
  u=(1,1,1,0,0,0,0,0) has present J=576. Its N=6 and orientation 288 give the
  reflected candidate −40896, which nonnegativity excludes.
- `no_full_modulus_left_reader`: there exists no function from the full real
  tuple `(N,b,c3,d6)` to a real value computing `9*fieldNormPoly(a star w)` for
  every original lattice coefficient vector, with the one fixed actual factor
  a=(1,1,0,0,1,0,0,0). The contradiction uses actual shell-6 inputs u and
  v=(0,0,0,0,1,1,1,0), both having full modulus `(6,2,2,2)` and orientation 288.
  The factor lies in shell 4. Their literal common left `star` products are
  explicitly represented in shell 24 and have J=112896 and J=1329408.
  Both real multiplication certificates are derived from the exact integer
  identities and the physical encodings. The operation is the displayed raw
  octavian multiplication, with no hidden normalization or reassociation.

Every substantive input in these arguments is a proved supplier, a definition,
or an explicit hypothesis delimiting the compared fiber. No enumeration,
analytic estimate, closure/calibration oracle, or external calculation is a
Lean premise. Ordinary `decide`, `ring`, `norm_num`, casts and order tactics
produce kernel-checked proofs.

The frozen author manifest is
`66a0997a123aa7b6e0e5caa2ca47f528d0a5d46386290f63f8371057bd4509ce`.
After receiving the stable freeze, I ran `sh review/check-frozen.sh`, writing
`fresh-build.log` and the new `build-fresh.PpNPmS/`. It completed with exit 0.
The script checks the freeze before and after building, mounts author and
dependency inputs read-only, disables network access, and places the empty
review output first in `LEAN_PATH`. The initial sandbox attempt could not
access the Docker socket; its separate `sandbox-preflight.log` contains no
Lean build. Authorized escalation ran the successful independent build.

The pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
The log records Lean 4.28.0, commit
`7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`, ARM64 Linux, and mathlib v4.28.0
revision `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All four fresh objects
are byte-identical to the author's fresh build. Eight preserved source/object
pairs match their prior validated manifests; all 21 author dependency hashes
match. The original octavian source copy remains byte-identical to its
Generations source. This reuses intact reviewed supplier builds rather than
rebuilding historical releases.

I independently matched all **60 public declarations plus 33 substantive
upstream names** against the source inventory, `Audit.lean`, and fresh named
transitive axiom output. Every axiom set is a subset of
`{propext, Classical.choice, Quot.sound}`. The source scan and direct inspection
found no admissions, custom axioms, native shortcuts, unsafe declarations or
raised proof limits. The fresh log has no warnings or errors.
`REVIEW_VALIDATION.json` contains every declaration's axiom set, the exact
project-relative reviewed hashes, toolchain, output hashes and scope flags.
`validate_review.py` checks the evidence; it does not replace semantic review.

The independent rational `replay_probe.py` imports no Prime evaluator. It
parses the preserved Lean `star`, `fieldMul` and original `octB` tables,
computes the full modulus by field conjugation/multiplication, reconstructs
every original lattice coefficient, and exactly matches all eight saved
input/factor/output records. It preserves the norm-five control as well as the
norm-four separating case. The saved Prime source hash and all six sign-screen
source pins match. `probe-replay.json` records this separate finite evidence.

The sign screen correctly preserves the fixed integer support under ε↦!ε:
at `n=q_T*m²`, the second coefficient is `(-1)^|T|` times the first. Kernel
carries, both exact factor cuts, and the additional outside-D divisibility
condition for degree refinement are retained. The all-degree shifted-family
frequency/actual-height identity is already supplied by V121. The displayed
Boolean regrouping is paper unpacking, not a new Lean theorem. It does not
identify those coefficients with the shell amplitude, Mangoldt weight or
collision normalization of `ActualGate.actualReturnGate`.

The integration prose keeps the crucial boundaries: multiple outputs belong
to multiple points of a quarter-data class; a fully specified vector has its
single J. Cubic orientation, opposite-family character signs, ordered-history
signs, and original/inserted diagnostics are distinct. J is a scaled norm
integer, not an established original gate index. Equality of full field moduli
is weaker than equality of full endpoint operators, so the continuation result
preserves V124's exterior-context invariance. It excludes this modulus state
without proving phase sufficiency, necessity of full history, or minimal memory.
The complete signed-history state/action/calibration law, original-weight signed
inequality, uniform H−G transfer, and exact growing-height RH implication remain
open and distinct. The previously proved actual-height connection is preserved.
