# V318 handoff

**Status.** Author-frozen (FREEZE.json); evidence level `lean_candidate`. Author: Claude formalizer subagent, session a3ae392c.

**Independent review.** PENDING. It is a Codex independent Lean review, as for V316 and V317. The author does not review its own proof.

**Proved.** Every statement is exactly the scope statement (`V318_MOUFANG_LEFT_LATTICE_SCOPE_V1.md`), over the actual objects: `DesertOctavian.star`/`normSq`/`octConj`, the committed `V231.assoc`, `latticeProduct`/`physical_latticeProduct`, `conjCoefficients`, `latticeN`, and the committed V228 bridges `octConj_phys`/`phys_injective`. Nothing is re-defined.

Over every `CommRing` (`V318Ring.lean`):
- (S1) `left_moufang`. Derived from the committed V231 identities `assoc_mul_left_right`, `assoc_mul_first_mid'`, `assoc_swap12` and `assoc_cyclic`.
- (S2) `lambda_formula`. Follows from S1 and `star_octConj_left`.
- (S3) D5 `defect_split`. Proved one coordinate at a time with `ring`.
- (S5) `dLaw_record`. Uses the V228 right cancellation.
- Also `moufang_left_incl`: `N(v) x(vc) = v̄(((vx)v)c)`. This is the ring law behind S4(a).

Native `VecZ` (`V318Native.lean`), for `latticeN v = 1` and every `c`:
- (S4a) `left_lattice_incl_a`, with explicit witness `left_incl_witness`, `y = (v x) v`.
- (S4b) `left_lattice_incl_b`, with explicit witness `right_incl_witness`, `x = (v̄ y) v̄`.
- Extra corollary: `left_lattice_range_eq`, the `Set.range` equality `L_{vc} = v̄ L_c`.

**Evidence.**
- Release: `.build/v318-moufang-left-lattice/release02`, copied into `evidence/`.
- 26 owned constants each have one transitive axiom record. The union is `propext`, `Classical.choice`, `Quot.sound`.
- `release01` passed with identical Lean sources. It is superseded only because its checker embedded hash pins. All pins now live in `CHECK_PINS.json`, per the lead relay on gitleaks.

**Rebuild.** Run inside the official rh_collab runner (24 GB, 4 threads, no GPU) with a fresh granted directory under `.build/v318-moufang-left-lattice/`:

```
python3 -B research/candidates/v318-moufang-left-lattice/check.py --output <fresh-dir> --write-host <host> --write-session <session> --pins-sha256 <FREEZE.json check_pins_sha256>
```

The runner compiles 13 hash-pinned suppliers fresh: 10 `formal/modern` modules plus V224, V228 and V231. ProductBlindness peaks at about 14 GB. V317 is not imported.

**Open.** None of these move:
- V305 `OneSidedProjectedTwoWidthBound`
- T4 history reading product data
- weight coupling, history map, sign or bound
- RH
