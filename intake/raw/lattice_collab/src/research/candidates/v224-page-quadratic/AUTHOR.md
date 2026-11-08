# V224 page quadratic (author record)

Evidence level: `lean_candidate`. Independent nonauthor review is pending; this
author record is not acceptance. Structural only: moves no RH node, supplies no
signed bound, growing-height statement or RH implication.

Author build `.build/v224-author-01/BUILD_RESULT.json` (PASS, sha256
`85b34aad...`): 10 fresh targets (the 8-module formal/modern import closure
OriginalOctavians24, OctavianTypes, ClockAlgebra, MetricCoordinates,
ClockGeometry, OctavianLattice, PhysicalLifts, LatticeIntegral, then
PageQuadratic, Audit) in the offline image `sha256:615d1fbc...`, network none,
default limits, against the 251 hash-verified modules of
`.build/source-rebuild-final-2026-10-31`. The 8 rebuilt closure objects and logs
are byte-identical to that upstream build. All 9 INPUTS.json pins match.
PageQuadratic.log is empty. The defining-module audit covers all 31 constants of
module PageQuadratic (22 literal declarations, 9 generated `eq_1`/`_proof_*`);
each depends only on a subset of propext, Classical.choice, Quot.sound.
Audit.log records `#print` of the defs and `#check` of every theorem.

## Owned definitions (namespace DesertOctavian.V224)

`e0 : Fin 8 → R := Pi.single 0 1`; `imPart u := Function.update u 0 0`;
`unitCoeff : VecZ := ![2,0,0,0,0,0,-1,0]` (coordinates of the octavian `1`).

## Statements

- (1) `star_quadratic` (every CommRing R): `star u u = (2 * u 0) • u - normSq u • e0`.
- (2) `normSq_re_im`: `normSq u = u 0 ^ 2 + normSq (imPart u)`.
- (3) `actual_octavian_page_quadratic c` with `u = physicalVec (latticeVec c)`:
  (a) `2 * u 0 = (c 0 : ℝ)`; (b) `star u u = (c 0 : ℝ) • u - (latticeN c : ℝ) • e0`;
  (c) `4 * normSq (imPart u) = ((4 * latticeN c - c 0 ^ 2 : ℤ) : ℝ)`;
  (d) `c 0 ^ 2 ≤ 4 * latticeN c`, and `c 0 ^ 2 = 4 * latticeN c` iff
  `imPart u = 0` iff `∃ a : ℤ, latticeVec c = a • e0` iff `∃ m : ℤ, c = m • unitCoeff`.
  Each clause is also a separate named theorem.
- `octB_col_zero`: `Generations.octB i 0 = if i = 0 then 6 else 0` (by `rfl` per case).

## Deviation from the coordinator's equality form

The coordinator's requested form `c 0 ^ 2 = 4 * latticeN c ↔ c = c 0 • Pi.single 0 1`
is false both ways, and is proved false in Lean
(`trace_sq_eq_coeff_single_counterexamples`). `c = e0` gives `octB 0 = (6,0,0,0,0,0,6,0)`,
the sixth root of unity `(1+√-3)/2` with `T = 1`, `n = 1`. `c = unitCoeff` gives
`T² = 4n = 4` with `unitCoeff ≠ unitCoeff 0 • e0`. The correct coefficient form is
`∃ m : ℤ, c = m • unitCoeff`. It is proved from the triangular `octB` columns 1-7 (omega)
and from `latticeVec_unitCoeff : latticeVec unitCoeff = 12 • e0`.

## Reuse

These results from ClockAlgebra and LatticeIntegral are reused unchanged:
`latticeN_eval`, `normSq_nonneg`, `normSq_eq_zero_iff`, `latticeVec_apply`.
No existing equivalent of (1)-(3) was found in formal/modern or research/candidates.
