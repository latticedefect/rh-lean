# V213 independent review: PASS at the stated scope (scoped WALL)

Reviewer `claude:aed9ab2364ca19c06` (a fresh rh:reviewer, packet `v213-review`) did not author
any V213 source and did not edit any. The author was `claude:ac346ff63a382bece`
(rh:formalizer). The reviewer wrote only to `review/` and `.build/v213-review-01*`.

## Verdict and scope

**PASS as a scoped wall lemma. This is not progress on the signed bound.**
`actual_mixedGate_window_equivalence` gives one `M ≥ 0` (the constant from
`V176.mixedGate_arithmetic_remainder_bound`), chosen before `a` and `η`. For every real
`a > 0` and `η > 0` there is a `T > 1` such that
`|V176.mixedGate X t − V159.c_id · originalMangoldtGate X t| ≤ M + η` for all `t ≥ T` and all
`2 ≤ X ≤ (Real.log t)^a`, where the power is the real power, as in V199.
`actual_mixedGate_window_two_way` restates that bound with the same `M` and, under a single
`∃ T`, the same `T`. It adds two transfers:
- (a) `−L t ≤ mixedGate` gives `G ≤ (L t + M + η)/(−c_id)`;
- (b) `G ≤ U t` gives `c_id·U t − (M + η) ≤ mixedGate`.

Both directions are correct. They use `V201.actual_c_id_neg : c_id < 0` through
`le_div_iff₀` and `mul_le_mul_of_nonpos_left`. The theorem covers positive heights only, with
no `|t|` endpoint, and it supplies neither bound. The signed G/H bound (equivalently a window
lower bound on mixedGate), the growing-height statement and the exact RH implication remain
open.

## Objects and suppliers

- **Names resolve to the original objects.** Audit.log `#check` shows the fully qualified
  `DesertOctavian.V176.mixedGate`, `DesertOctavian.V159.c_id` (ProfileBaseline.lean:74, no
  value imposed) and `DesertOctavian.originalMangoldtGate` (ActualGate.lean:28). WindowWall
  defines only 5 constants, so nothing is shadowed.
- **MixedGate.lean** is byte-identical to the `lean_verified` V176 copy.
- **V199 and V201 sources** (3 and 9 `.lean` files) are byte-identical to
  `lattice-graph/research/novel-V199-*` and `novel-V201-*`.
- **All three supplier claims** are `lean_verified` in the canonical STATE:
  `full_mixed_reader_coefficient_decomposition`,
  `actual_offProfileGate_uniform_polylog_decay` and
  `actual_preserving_baseline_orientation`.
- **No open supplier** or hidden premise remains at this scope.
- **Docstrings and AUTHOR.md** do not overclaim.

## Evidence

- **Driver gate:** exit 0. `resume.py --check-only` passed (99 manifests, 8309 files).
- **FREEZE:** `027df28d…` matches. All 121 frozen file and object hashes match, and all 50
  INPUTS pins match, including NEXT_TASK.md.
- **Fresh offline Docker build** (`.build/v213-review-01`, image `615d1fbc…`, network none,
  Lean 4.28.0 `7e01a1bf`): **PASS, exit 0, 37/37 targets.** For every target, the source,
  object and log hashes are identical to the author's. The 251 upstream identities and the
  dependency HEADs are also identical to the author's.
- **Audit:** 5 constants (5 public, 0 private, 0 generated). Each depends only on
  `propext`, `Classical.choice` and `Quot.sound`. Declarations and axiom records equal the
  author's, in the same lists and order.
- **Logs:** no warnings. All 36 non-Audit logs are empty.
- **Limits and forbidden content:** none of the 37 sources contains `set_option`, a raised
  limit, `sorry`, `admit`, `native_decide`, `axiom`, `implemented_by` or `extern`.
- **check.py compared with V200:** only renames, the pin count (49), a pinned-by-construction
  list of 35 supplier modules and an extra forbidden-token scan. **No check is weakened.**
- **Verifier compatibility:** the verifier logic of `tools/verify_current_proofs.py` (lines
  38–81) was emulated against a mock release and **PASSES**.
- **Note for root:** the release `files` must pin all 37 target sources. The 35 supplier
  sources appear in FREEZE `objects[].source` and INPUTS, not in `FREEZE.files`.

**Corrections: none. Live jobs: none.** Details are in [VALIDATION.json](VALIDATION.json),
[SEMANTICS.json](SEMANTICS.json) and the retained copies of `BUILD_RESULT.json` and the 37
logs.

## Reviewed SHA-256 values

- `WindowWall.lean`: `ee645a4f6b947ceff323f3cb7f1fd14c074c8a81747cdd6356a3674f6a036a9f`
- `Audit.lean`: `674902938f44b024684229ac07ffc0588e47c5eedb96997fa5c2ee9c23d4ba3d`
- `check.py`: `fffedb40ac0db44b83dcd19f2909f1f1895734dca835afb4e1548c010e8e2a07`
- `FREEZE.json`: `027df28dc570fbf4847a40ec809ca9d69a5c9d968f79fdaaeea886d6421ad0fa`
- `INPUTS.json`: `78c8eee8e1362d1c7a652ce493f42fdbca8dfcc8d25a664f8f07eaa17704e58e`
- `MixedGate.lean`: `a0fdf48353dced9c189a7085b7a8d32364b16f09a0955c0f114e09838a7a5b29`
- `OffProfileGateDecay.lean`: `81e0fb42d4ebc43033fc205b444af1b863a140c0e5c902aeca3ecf3c37da4878`
- `OriginalBaseline.lean`: `2c5971d029a81723557c35d6b7146a1e98ccc8fbc193bc8b9e9a635062615640`
- `review/BUILD_RESULT.json`: `3441239aa03ea58d6dc851b18cc479baaae28c371e7cc8a660185a59936ebe95`
- `review/Audit.log`: `73efccb40163ee4e767b2211e212d67a65b10a8c8f695017d4a673c0ef45d0e8`
