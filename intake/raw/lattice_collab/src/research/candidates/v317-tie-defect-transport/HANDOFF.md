# V317 handoff

**Status.** Author-frozen (FREEZE.json); evidence level `lean_candidate`. Author: Claude formalizer subagent, session a3ae392c.

**Independent review.** PENDING. Per the lead relay, it is a Codex independent Lean review, as for V316. The author does not review its own proof.

**Proved.** Every statement below is unconditional over the actual objects: `DesertOctavian.star`/`normSq`/`octConj`, the committed `V231.assoc`, `latticeProduct`/`physical_latticeProduct` and the committed V228 bridges.

Over every `CommRing`:
- (S1) `assoc_star_right_eq`
- (S2) TD: `tieDefect_eq`
- (S3) trace:
  - `assoc_star_trace`
  - `transport_trace`
  - trace forms `polar_assoc_star_e0` and `polar_transport_e0`
- (S4) `assoc_octConj_transport`. Route: TD twice, then cancel `N(v)` in `MvPolynomial (Fin 3 × Fin 8) ℤ`, then evaluate.
- (S5) `flexible_comm_eq`
- (S7) `transport_octConj_transport`, `transport_transport_octConj` and their unit forms.

Native (`VecZ`):
- (S6):
  - `latticeN_transport` and its `_unit` form
  - `phys_transport`
  - `phys_transport_coord0` and its `_unit` form
  - `latticeVec_transport_coord0` and its `_unit` form
- (S7) `transport_inverse_left` and `transport_inverse_right`

**Rebuild.** Run inside the official rh_collab runner (24 GB, 4 threads, no GPU) with a fresh granted directory under `.build/v317-tie-defect-transport/`:

```
python3 -B research/candidates/v317-tie-defect-transport/check.py --output <fresh-dir> --write-host <host> --write-session <session>
```

The runner compiles 13 hash-pinned suppliers fresh: 10 `formal/modern` modules plus V224, V228 and V231. ProductBlindness peaks at about 14 GB.

**Open.** None of these move:
- V305 `OneSidedProjectedTwoWidthBound`
- D8/T1–T6 record-indexed coupling
- weight coupling, history map, sign or bound
- RH
