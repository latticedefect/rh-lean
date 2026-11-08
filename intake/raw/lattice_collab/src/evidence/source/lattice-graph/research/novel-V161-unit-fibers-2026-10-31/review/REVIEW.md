# Independent V161 review

**PASS at the actual all-real four-place reconstruction/unit equivalence and uniform finite-fiber scope, including literal actual admission.** Reviewer `/root/v161_review` did not author or edit the mathematical sources. The inspected author freeze is SHA256 `1949a4e016b2f69b6acc72bb2a2eec75855affe19df8e49e104ad100926c0814`.

`PlaceCoordinates.lean` proves synthesis and reconstruction for arbitrary `VecR = Fin 8 → ℝ`, using the actual V149 place maps and lifts. Consequently equality of all four real/imaginary place pairs is equality of vectors. `fieldUnit_iff_place_norm` is the full V138 equation `fieldMul a (fieldConj a) = [1,0,…,0]` iff all four place norms are one. Its reverse direction uses all-real reconstruction and V150 multiplication/conjugation identities; it does not substitute V150's rational-only one-place injection. V154's forward modulus supplier has no outer/support premise.

`CircleFiber.lean` proves containment of a line-circle intersection in a basepoint and its explicitly specified reflection. The denominator is positive whenever either line coefficient is nonzero; the proof never divides by an individually nonzero coefficient. The cardinal argument separately handles emptiness and permits the two candidate points to coincide. Thus `encard ≤ 2` includes finite, empty and tangent cases, and either coefficient may vanish.

`UnitFibers.lean` expands every real linear functional in the four place planes. Nonzeroness yields a nonzero coefficient pair at one place. Fixing the other three place pairs turns the affine equation into one line equation; projection to the selected pair is injective on the intended fiber by reconstruction. The fresh elaborated type is exactly

```text
∀ ℓ : VecR →ₗ[ℝ] ℝ, ℓ ≠ 0 →
  ∃ p, ∀ c r i, (unitLinearFiber ℓ c p r i).encard ≤ 2.
```

All 30 public types were queried with explicit `@` against the fresh objects. There is no accidental implicit place binder. The arbitrary functions `r,i : Place → ℝ` prescribe only places `q ≠ p`; their values at `p` are ignored as intended. No compatibility assumption conceals the result: incompatible data simply yield an empty fiber.

The proper-submodule corollary uses Mathlib's nonzero separating functional. Its quotient-projectivity instance is discharged over ℝ, not exposed as a missing hypothesis. The admission fiber is definitionally stated with the literal V151 inverse-outer `admissionOperator` and V138 weighted scalar-symmetry predicate. V160 supplies its exact equality with the admission submodule and properness for every nonzero real outer. The final type is `∀ b ≠ 0, ∀ e d k : Bool, ∃ p, ∀ r i, … ≤ 2`: the place may depend on the outer and label triple, but is uniform over all other-place data. All eight coordinates, all eight label triples and every outer zero-coordinate stratum are retained.

Fresh offline Lean 4.28.0 compilation of `PlaceCoordinates`, `CircleFiber`, `UnitFibers`, `Inventory` and `Audit` succeeded under default limits in `build-fresh.yucn2zxe`. All five objects and the entire clean log are byte-identical to the author build. The actual environment contains 38 mathematical constants: 30 public, no private, and eight generated. All are covered by named transitive audits; 20 additional suppliers give 58 distinct audits, 88 raw outputs, using only `propext`, `Classical.choice`, and `Quot.sound`. The exact recursive import closure has 44 preserved source/object pairs. Their validation hashes and actual first-path resolution through `/out`, `/dep0` … `/dep13` were checked. Source/freeze hashes remained unchanged. The initial Docker socket sandbox denial is archived separately and was followed by the successful authorized offline build.

`REPORT.md` and `NEXT_TARGET.md` preserve the correct boundary. This proves no semialgebraic dimension, original-coordinate lattice count, dilation-stable integer projection, shell estimate, residual decay, baseline value/sign, independent signed bound, uniform actual-height transfer, or RH implication. The existing actual-height connection is preserved. The next shell/sphere-to-PB rational-admission wrapper remains future work; no successor was launched.

`REVIEW_VALIDATION.json` freezes the complete inspected input and review-artifact hashes. Supporting records include `EVIDENCE_CHECK.json`, `NAMED_AXIOMS.json`, `IMPORT_CLOSURE_CHECK.json`, `IMPORT_RESOLUTION_CHECK.json`, `BUILD_RESULT.json`, and `elaborated-quantifiers.log`. No mathematical correction is requested. No live review jobs remain. Root owns release recording; only the canonical state may promote the reviewed scope to `lean_verified`.
