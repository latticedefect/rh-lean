# V204 author checkpoint — ratio-five cross-shell family

Status: author build PASS; independent review and canonical promotion pending.
No mathematical supplier is left unproved in the selected unit. This checkpoint
is `lean_candidate`, not a declaration of independent verification or RH.

The frozen Lean sources are `CrossShellFamily.lean` and `CrossShellWitness.lean`,
namespace `DesertOctavian.V204`. They use the literal generic `star`, `fieldMul`,
`normSq`, `cm2`, `cm3`, `cm6`, `fieldNormPoly`, `leftRotate`, original
`clockRotation`/`sphereClock`, `latticeVec`, physical scale `k/12`, complete
`ShellIndex 18` and `ShellIndex 90`, and `V158.shellMap`.

## Exact scope

For every real s,t and every original eight-coordinate real input v,
X=(-3t,0,0,0,0,0,s,t), Y=(-3s,0,0,0,0,0,-5t,s) satisfy norm and CM transport
by (5,-5,5,-5); the field-norm polynomial transports by 625. Their norms are
N=3(s²+5t²), 5N. The explicit mechanism is
`star Y v = fieldMul ratioFiveMultiplier (flipSqrtTwo (star X v))`, with
multiplier sqrt(2)+i sqrt(3), norm 5 and all three CM coordinates zero.
This distinguishes the two products and uses no octavian reassociation.

For every nonzero parameter pair, the full normalized profiles agree on all
real vectors and under the original sphere rotations. The original sphere
clocks agree for every real external height and every sphere input, including
zeros of the field-norm profile. For s≠0 and t≠0, the profile at coordinateOne
is strictly below 1, so the common profile is nonidentity.

For every integer parameter pair, the stored coefficient vectors
(-6t,0,0,0,0,0,s+3t,t) and (-6s,0,0,0,0,0,3s-5t,s) map by the original lattice
basis to 12X and 12Y. The physical-vector identities and exact stored norms
are proved. The pair s=t=1 supplies literal members of the complete shell18
and shell90, with equality of their profiles on the whole sphere and clocks
at all heights. Both profiles at sphereOne are 49/81, and both fail the
identity-profile predicate. The rational norm ratio is 5; for every rational
r and d∈{1,2,3,6}, 5≠d*r², proved by ordinary kernel-checked arithmetic.

There is no distinct-prime or coprime-shell collision, whole-shell weighted
sum, energy-free converse, valuation-parity law, signed-height bound, or RH
implication in this unit. No external table, matrix computation, finite scan
or paper claim enters a Lean premise.

## Reproduction and evidence

From /Volumes/data/Projects/motu, before each write/build/recovery:

    python3 plugins/desert-rh-claude/scripts/driver.py check --host codex

Then from .rh-worktrees/lattice-collab, with a fresh output directory:

    python3 research/candidates/v204-cross-shell-laws/check.py --output .build/v204-author-iter06 --upstream .build/source-rebuild-final-2026-10-31 --docker

The saved command used fresh iter06; use a new `.build/v204-*` output to replay.
The offline pinned image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`.
Lean 4.28.0, default recursion/heartbeat limits, no native shortcuts, admissions
or custom axioms. `shell` is locally irreducible as in existing project proofs;
`mem_shell` proves the actual memberships without unfolding finite enumeration.

`../../..` references are unnecessary for replay: repository-relative evidence
is `.build/v204-author-iter06/BUILD_RESULT.json`, both module logs and `Audit.log`.
All three fresh targets pass; 251 upstream source/object/log identities and
12 immutable input pins match. Both proof-module logs are empty. The exhaustive
defining-module audit covers 75 constants: 49 public definitions/theorems,
zero private declarations, and 26 generated constants. Its transitive axiom
union is exactly `propext`, `Classical.choice`, `Quot.sound`.

Failed source/log/result snapshots are retained in `.build/v204-formalizer/`:
`failed-iter01` (Fin-index elaboration), `failed-iter02` (finite-shell expansion
and nonreducing Rat-square decision), and `failed-iter04`/`failed-iter05`
(constant-vector simplification). `pass-iter03` preserves the completed scope
before the requested semilinear mechanism addition. None used raised limits;
failures were repaired with explicit Fin reduction, local shell opacity,
standard `norm_num` square proofs, and separated vector/arithmetic simplification.
The full final source/checker/input/log/result copies and hash manifest live
under `.build/v204-formalizer/final` and `AUTHOR_FREEZE.json`.

Root retains checker/Audit/INPUTS ownership, final combined replay, release and
independent review. All author build jobs have ended. Next: fresh nonauthor
intended-object review and axiom/type inspection of these frozen sources.
