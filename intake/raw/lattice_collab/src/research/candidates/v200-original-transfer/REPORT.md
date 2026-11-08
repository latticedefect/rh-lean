# V200 original H-G transfer candidate

All three actual endpoints compile in the fresh combined build, with complete
transitive axiom coverage. Evidence level remains `lean_candidate` until fresh
independent intended-object review. No jobs remain live.

## Exact conclusions

`DesertOctavian.V200.actualReturnGate_transfer_bound` proves one C>0 before
all real X>=2 and all real t with |t|>=1:

    |actualReturnGate X t - originalMangoldtGate X t|
      <= C * X^5 * (X^16 / |t|)^(1/7681:Real).

`actualReturnGate_uniform_polylog_transfer` proves that for every a,eta>0
one T>1 works for all t>=T and every 2<=X<=(log t)^a.
`actualReturnGate_uniform_abs_polylog_transfer` also proves the original
absolute-height obligation: one T>1 works for every real t with |t|>=T and
every 2<=X<=(log |t|)^a. In each case the same actual H-G absolute difference
is at most eta. The latter combines the reviewed scalar-window theorem for
F(X,t) and F(X,-t); it assumes no evenness of either actual gate.

## Intended-object bridge

`bI` is the actual `unitI12` member of ShellIndex1. `shellMap_bI` applies
`HistoryMaps.shellMap_physical`, physical division by12, `unitI_physical`,
`leftRotate_unitI`, `unweigh_unitISphere` and coordinate-equivalence
injectivity. This is not a definitional scaling identification. The resulting
`outerMap_bI` equals H=`unitISphere`; it is not asserted to be identity.
`preservingProfile_bI` uses the full all-sphere profile theorem.

For arbitrary profile-preserving b, `outerCorrelation_eq_pairOverlap`
first applies literal measure-preserving outer-map transport, then the
original `rotation_correlation_change`, obtaining exactly pairOverlap with
first index `shellConjEquiv n i` and second index j. The original sphere
probability measure, complete ordered maps and total clock including zeros
remain. Measure preservation is derived directly from V177's original sphere
rotations; there is no added V186 import and no octavian reassociation.

The exact V159 predicate iff, conjugation involution and collision symmetry
prove the nonmatch premise at `(conj i,j)`. V198 at the actual shell-one unit
then proves `actual_pairOverlap_uniform_decay`: one C>0 precedes every
positive n, every actual noncolliding ordered pair, and every real |t|>=1,
with bound C*((n:Real)^16/|t|)^(1/7681).

The frozen helper `original_transfer_bound_of_pair_decay` retains every
original prime power, Mangoldt/sqrt weight, taper, Icc2 floor(X) cutoff and
single inverse return cardinality. Original shell-amplitude pair summation,
quartic shell growth and V175's summable original weight/n majorant yield
K=((25^8*C)*(tsum V175.mangoldtMajorant+1))/2. The actual original discrepancy
factor1/2 remains. The main theorem discharges the helper premise with the
proved actual pair-decay theorem, and instantiates V199's scalar window helper
on the literal actualReturnGate-originalMangoldtGate difference.

## Build and audit

The exact reproduction command is in `evidence/COMMANDS.json`:

    python3 research/candidates/v200-original-transfer/check.py --output .build/v200-author-final --upstream .build/source-rebuild-final-2026-10-31 --docker

The completed fresh build has23 genuine suppliers,4 owned modules and Audit,
for28 targets. It uses pinned offline ARM64 Lean4.28.0 and locked Mathlib,
checks all251 baseline source/object/log identities and68 immutable input
pins. All69 packet pins, including historical navigation, match. Proof limits
are unchanged. All four new proof logs are empty. The full defining-module
audit covers every namespace and every private/generated name:27 constants,
14 source public constants,0 private,13 generated. The only transitive axioms
are `propext`, `Classical.choice`, `Quot.sound`. No admissions, custom unproved
axioms or native proof shortcuts occur.

The affected build first failed on an over-descending ext tactic and a kernel
deterministic timeout from implicit outer-map composition equality. Explicit
Homeomorph.ext and the literal function-composition equality resolve both
at default limits. The exact failed source snapshot is retained and matches
its saved source hash. The initial Docker sandbox denial occurred before
Lean; authorized escalation launched the isolated build. Both diagnostics
and the successful affected build are retained. All four final proof objects
and Audit are byte-identical between affected and fresh combined builds.

`evidence/HELPER_HANDOFF.json` pins the unchanged helper source and its own
251-baseline check, complete10-constant audit and fresh standalone build.
`FREEZE.json` hashes the author packet, essential source/evidence and retained
diagnostics. Independent review remains the next action.

## Scope boundary

This candidate establishes original H-G uniform transfer at its actual
objects, subject to independent review. It does not determine baseline sign,
supply an independent signed one-height/height estimate, or prove the exact
RH implication. The previously proved actual-height connection is preserved.
The old stronger pair exponents or alternate paper routes are not promoted.
