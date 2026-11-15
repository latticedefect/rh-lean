# V318: left-Moufang lattice identities on the original octavians

**Status.** Author build PASS (Claude formalizer). Independent review PASS by Codex: a source and statement review, then a fresh rebuild whose 16 objects and logs equal the author's bytes (review/REVIEW_PUBLIC.md). Structural only: V305 is not proved and remains open. No RH advance is asserted.

All statements are in namespace DesertOctavian.V318. They are over the committed objects:
- `DesertOctavian.star`, `normSq`, `octConj` (formal/modern/ClockAlgebra.lean);
- the committed associator `V231.assoc` (TauThreeDigits.lean:58);
- the native lattice product `latticeProduct`, `latticeN` and `conjCoefficients`, through the accepted bridges `physical_latticeProduct`, `V228.octConj_phys` and `V228.phys_injective`.

V317 is not imported. The two namespace-local helpers `ext8` and `star_octConj_star_right` duplicate V317 helper functionality; they carry no new claim.

## Statements over every CommRing (V318Ring.lean)
- **S1, left Moufang** (`left_moufang`, :68): z(x(zy)) = ((zx)z)y.
- **S2, Λ-formula** (`lambda_formula`, :77): N(v)·v̄(qc) = ((v̄q)v̄)(vc).
- **Left-inclusion law** (`moufang_left_incl`, :84): N(v)·x(vc) = v̄(((vx)v)c).
- **S3, defect split D5** (`defect_split`, :139): v̄(qc) − (v̄q)c = [v, q, c] (V231.assoc).
- **S5, D-law in record form** (`dLaw_record`, :154): (((v̄q)v̄)v)c = N(v)·((v̄q)c).

## Native lattice statements (V318Native.lean), for latticeN v = 1
- **Explicit witnesses:**
  - `left_incl_witness` (:37): x(vc) = v̄(((vx)v)c);
  - `right_incl_witness` (:46): v̄(yc) = ((v̄y)v̄)(vc).
- **Inclusions:**
  - `left_lattice_incl_a` (:59): L_{vc} ⊆ v̄·L_c;
  - `left_lattice_incl_b` (:66): v̄·L_c ⊆ L_{vc}.
- **Range equality** (`left_lattice_range_eq`, :73): the set of x(vc) equals the set of v̄(yc). That is L_{vc} = v̄·L_c for native left multiples L_c = {y·c}.

## Limits
- This is the structural identity behind the R16-L copy transport. It does not certify the R16-L existence, isometry, tie or record-family claims, a canonical transport, or any multiplicity.
- No history map, weight coupling, sign, bound, V305 step or RH implication.

## Evidence
- **Build.** The native pinned Lean 4.28.0 checker (check.py; the same route as V317) ran inside the official rh_collab runner.
  - All 13 supplier modules and the 3 owned modules were compiled fresh from hash-pinned sources.
  - Deviation, recorded in freeze_notes.json: this is not tools/build_proofs.py --docker.
- **Checker pins.** The checker reads its supplier pins from CHECK_PINS.json and requires that file's SHA-256 on the command line. HANDOFF.md gives the rebuild command.
- **Axioms.** 26 owned constants: 22 explicit theorems and 4 generated simp constants. The union of their transitive axioms is exactly propext, Classical.choice and Quot.sound (evidence/AXIOM_AUDIT.json).
- **Freeze.** FREEZE.json pins 25 files, and the lead re-hashed them with 0 mismatches. Three pinned files are kept local:
  - PROGRESS.json and evidence/RH_COLLAB_RECEIPTS.json, which carry run tokens that the repository's secret scanner reports;
  - dev_compile.py, a development helper.
- **Independent rebuild (Codex).** All 16 compiler returns were 0. All 16 fresh objects and logs are byte-identical to the author's. 252 distinct direct suppliers. Validation SHA-256 aee30c0e.
