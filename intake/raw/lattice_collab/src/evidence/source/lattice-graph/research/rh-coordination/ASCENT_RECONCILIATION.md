# Today's subdimension ascent: source reconciliation

Checked 29 October 2026, America/Los_Angeles, after the owner's reminder
to inspect the obligations, handoff and `discovery-msm` folder before
continuing. This is a source/scope reconciliation, not new mathematics.

## The remembered work exists

The folder is `research/discovery-msm-2026-10-24/`. Its directory date does
not date its contents. Today's creation/modification scan finds 163 research
artifacts in twelve subfolders, excluding `.DS_Store`. Many are Python,
PARI, results and figures; their formal counterparts live in
`lean-generations-2026-10-26/Generations/`.

The [Half-Dimension Atlas](../discovery-msm-2026-10-24/vision-V99-3d-slot/atlas.html)
is explicitly dated today and consolidates ledger entries 46–60.
[OBLIGATIONS](../OBLIGATIONS.md), entry **52**, explicitly records the
many-to-one projection and one-to-many lifting; entries **54–64** continue
through lattice depth, rotation/energy locks and the arithmetic octonions.
[HANDOFF](../HANDOFF.md) records both these discoveries and the later
V110–V116 return/height work.

The [later-directory index](DIRECTORY_INDEX.md) continues through V122.
In particular, V112's reviewed paper construction overcomes the fixed-degree
common-reader obstruction using a growing all-prime carrier, with its scalar
extraction cost explicit. V118–V119 subsequently prove actual uniform sphere
and finite-cost oscillation bounds in Lean. These positive advances remain
part of the map even where their full end-to-end conclusions are still open.

## Exact Lean results to reuse

| Existing result | Named source and exact scope |
| --- | --- |
| All root levels reconstruct the original exponent | `Generations/RootTower.lean`: `level_family_avg`, `level_zeta_avg`. Every positive degree d, including 2,4,8,16,24; the full finite family returns the sum of k^(-s) with k^d≤N. This is a finite identity, not an analytic continuation estimate. |
| Upward lifts retain their branches | `Generations/PartialFamily.lean`: `partial_fiber`, `partial_family_walsh`, `partial_family_opposite`. At degree 2 the lifts are q*m², with kernel signs and the exact shortened cut. V120 `RootFibers.lean`: `residueFiber_unique`, `partial_root_fiber` prove n=q_r*m^d and m^d≤N/q_r at every positive degree, with D a finite set of primes, prescribed exponent residues inside D and divisibility outside D. |
| Levels fit together exactly | V120 `ResidueAlgebra.lean`: `residueKernel_refinement` proves q_r=q_lower*(q_upper)^d for degree d*e. `RootFibers.lean`: `partial_root_family_scaled` restores the exponent s inside every branch, hence actual height t at s=1/2+it. Root level 1/d, branch real part 1/(2d), Euclidean dimension and cyclotomic conductor are different parameters. |
| Imaginary depth and real clock are one exact function | `Generations/TwentyFour.lean`: `clockPair_complex`, `lattice_depth`, `depth_quaternion`, `depth_octonion`. The cosh/cos identity and factors p+1,p³+1 are proved. They do not assert that imaginary-height positivity becomes a signed real-height inequality. |
| Rotation and energy are coupled across the field construction | `Generations/Diagonal.lean`: `diagonal_clock`, `diagonal_clockless`, `zeta8_lock`, with explicit unit-triviality hypotheses and a nonvacuous witness. `Lock24.lean`: `sqrt_eps3_sq`, `sqrt_eps6_sq`, `fusion`, `cm_half_lock_sign`, `lock24_onto`. The last theorem supplies eight explicit admissible parity representatives; it is not by itself an entire Hecke-character classification. |
| Quarter-level data can lose a sign needed at the eighth level | V110 `dimensions/RootJunction.lean`: `junction_identity`, `orientation_flip`, `paired_witness`; `TransportCertificates.lean`: `paired_membership`, `paired_field_values`. The signed term is 48nbcd, and two actual norm-3 witnesses have equal quarter data but field norms 241/9 and 457/9. `SubdimensionBounds.lean` proves scalar quarter-norm inequalities; its logarithmic gap retains its explicit norm-bound premise. |
| The actual octavian return reaches the original height | V115 `NaturalReturn.lean`: `fullNormRatioReturn_eq`, for every n≥1 and real t, using complete physical shells and the original multiplication. `ActualGate.lean`: `actualReturnGate_eq` preserves the taper and all prime powers. This connection is already proved; uniform error control is a different obligation. |

The older component bodies and named audits are covered by the saved merged
build and the [all-today audit](../all-lean-rh-map-audit-2026-10-29/REPORT.md).
The newer root/return results use their frozen validations. An incremental
comparison in this review confirms all **7,197 prior Lean files plus 10
V122 files are unchanged**, with no additional Lean files. Reviewers
independently checked statements and saved build/axiom evidence. No fresh
compilation, new proof or experimental run is claimed.

## What the historical prose does not establish in Lean

The Atlas's W1 (all higher-lattice lifts) and W2 (positivity carried from
imaginary to real height) are specifications of the wanted identity. W2 is
not an already-completed positivity transfer theorem. The Atlas's unqualified
“gate is equivalent to RH” also predates the exact-hypothesis endpoint audit;
use the current map for that unproved implication.

V110–V114 contain a substantive candidate route through the signed cubic
junction, rotated subspace source and growing angular degree. Their reports
distinguish full paper arguments/external enumerations from scoped Lean
algebra. In particular, the full degree-32 source/projection theorem is not
proved by `SourceJacobi.lean`'s rational checks. The paper's statement that
the first source lies outside the invariant sector is useful guidance, but
must be formalized before being used as a completed premise.

V118 `CompanionMixture.lean` proves finite interpolation and transport of
signed sums. Its upper-bound theorem assumes the channel upper bounds;
actual-shell/growing-degree identification is separate. It cannot supply
those inputs merely by passing to a larger representation.

## Existing walls that constrain the next task

| Recorded route | Established limitation and evidence level |
| --- | --- |
| Mirror each shortened kernel separately | OBLIGATIONS **53**: paper argument that the functional equation acts for arbitrary kernel coefficients. It adds no constraint on those coefficients. |
| Choose roots or just reconstruct the whole clock | `HalfPowerRigidity.lean` and ledger **47,49–52**: scoped root rigidity and exact reconstruction. Returning the same quantity does not independently bound it. |
| Reweight clocks with lattice/energy angles | V99 `hyperbolic.py`, V100 diagonal tests and V104 `verify_hecke.py`: external/numerical evidence and paper analysis. These readings do not isolate a new constraint on the original clock vector. The cyclotomic 8/16/32 checks in `quartic/tower.gp` are not a universal Lean tower theorem. |
| Control individual logarithmic linear forms | Ledger **68** expressly retracts **67**'s proposed independence-measure target: the gate concerns aggregate weak bias, not just near-perfect alignment. This correction is a paper scope argument. |
| Downward smoothing or prime-power height ladders | V106 `REPORT.md`: the former assumes the stronger large-cut bound, while the latter changes the weights. Its numerical/typicality evidence does not prove the actual-orbit gate. |
| Use positive covariance or invariant compression as a signed bound | V114 paper covariance retains G²; the canonical growing reader has an extraction cost. V119 `SignedCompressionGate.lean` proves the stated conditional-channel signed-order obstruction. These are different scopes, not a universal no-go for every noncentral construction. |
| Treat the latest P=G+bounded correction as the mechanism | V122 proves the comparison in Lean. It supplies no independent upper bound on P and therefore no reason, by itself, that P is easier to control. |

These limitations do not erase the later actual noncentral return or rule
out all possible signed-source mechanisms. Conversely, a paper diagnosis
marked “KILL” is not automatically a universal Lean impossibility theorem.

## Corrected continuation

Do not privilege the rectangular P route merely because its correction is
controlled. Reuse the exact lifting/refinement and signed norm identities,
and the already-proved actual return. Before another research or proof task,
name the extra input the candidate would provide and check it against the
specific limitations above.

One existing candidate to screen is a height-dependent extraction from the
signed source in nontrivial symmetry sectors, retaining growing angular
degree, original weights and order. The saved paper/external claims about
that source and its sector require intended-object Lean proofs; fixed-mode
nonvanishing and positive covariance do not settle the extraction bound.
This review does not claim that candidate succeeds or begin its proof.

The uniform octavian transfer, independent signed bound and exact RH
implication remain separate open targets. No new research jobs were started.
