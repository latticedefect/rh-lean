# V317: tie-defect transport on the original octavians

**Status.** Author build PASS (Claude formalizer). Independent review PASS by Codex, with a fresh rebuild whose 17 objects and logs match the freeze (review/REVIEW_PUBLIC.md). Structural only: V305 is not proved and remains open. No RH advance is asserted.

All statements are in namespace DesertOctavian.V317. They are over the committed objects:
- `DesertOctavian.star`, `normSq`, `octConj` (formal/modern/ClockAlgebra.lean);
- the committed associator `V231.assoc` (TauThreeDigits.lean:58);
- the native lattice product `latticeProduct`, `latticeN`, `latticeVec` and `conjCoefficients`, through the accepted bridges `physical_latticeProduct` and `V228.octConj_phys`.

The record transport is `transport v (q, c) = (star q (octConj v), star v c)`, i.e. (q, c) ↦ (q·v̄, v·c).

## Statements over every CommRing (V317Ring.lean, V317Involution.lean)
- **S1, identity M** (`assoc_star_right_eq`, V317Ring.lean:101): [x, y, y·z] = [x, y, z]·y.
- **S2, tie-defect law TD** (`tieDefect_eq`, :156): (q·v̄)(v·c) − N(v)·(q·c) = [v, q, c]·v.
- **S3, trace** (`assoc_star_trace` :163, `transport_trace` :168, polar forms :175, :180):
  - Re([v,q,c]·v) = 0;
  - Re((q·v̄)(v·c)) = N(v)·Re(q·c).
  - Coordinate 0 is the real part (V228.polar_e0, V231.octConj_eq).
- **S4, involution, first slot** (`assoc_octConj_transport`, V317Involution.lean:145): [v̄, q·v̄, v·c] = −[v, q, c]·v².
  - Proved by TD on the transported record, then cancellation of N(v) in the integral domain MvPolynomial (Fin 3 × Fin 8) ℤ, then transfer by evaluation homomorphisms.
- **S5, flexibility, second slot** (`flexible_comm_eq`, V317Ring.lean:229): v(Av) − (Av)v = (vA − Av)v.
- **S7, involution** (`transport_octConj_transport` :240, `transport_transport_octConj` :247, unit forms :252, :256):
  - transporting by v and then by v̄ multiplies the record by N(v);
  - for N(v) = 1 it is the identity.

## Native corollary on lattice coefficients (V317Native.lean)
- `phys_transport` (:34): the native transported source is the physical transport.
- `latticeN_transport` (:43): latticeN of the transported source = latticeN(v)²·latticeN(q·c). The unit form is at :50.
- `phys_transport_coord0` (:57) and `latticeVec_transport_coord0` (:71): the real coordinate scales by latticeN(v). The unit forms are at :64 and :84.
- `transport_inverse_left` (:92) and `transport_inverse_right` (:101): the native inverse for latticeN v = 1.

## Limits
- No weight coupling, history map, sign, bound or RH implication. The R16-H typed remainder T1–T6 is unchanged.
- The ambient pair law of the J involution (lead check v1hj) and the contracted values are not statements of this unit.

## Evidence
- Build: native pinned Lean 4.28.0 checker (check.py; the same route as V310/V311/V316) inside the official rh_collab runner.
  - All 13 supplier modules and the 4 owned modules were compiled fresh from hash-pinned sources.
  - Deviation, recorded in freeze_notes.json: this is not tools/build_proofs.py --docker.
- Axioms: 74 owned constants. The union of their transitive axioms is exactly propext, Classical.choice and Quot.sound (evidence/AXIOM_AUDIT.json).
- Freeze: FREEZE.json pins 29 files. The lead re-hashed them with 0 mismatches.
- Independent rebuild (Codex): all 17 objects and logs are byte-identical to the author's. Validation SHA-256 f46ae3d9.
- Run receipts, PROGRESS.json and development files (dev/, dev_compile.py) are kept local.
- The frozen checker check.py (SHA-256 bf80e2de9f241c96f17f6965dae20ab7a27e199160b859adb191bdaf06d7a1cf, pinned in FREEZE.json) is also kept local.
  - It hard-codes its supplier source pins as SHA-256 digests, which the repository's secret scanner (generic-api-key) reports in Python files.
  - The frozen bytes are not edited to avoid this, and the scanner configuration is not changed in this commit.
