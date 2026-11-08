# V235 CuspAdmissibility: independent review

Reviewer: Claude `rh:reviewer`, an independent non-author. I did not write V235 and changed none of its files.
Driver at review time: claude session a3ae392c (revision 3). Date: 2026-11-02/03 UTC.

## Verdict

**PASS at the stated structural scope.** There is one minor, non-blocking scope note (N1 below) about `w42_lexmax_image`.
Recommended level: `lean_verified` for the stated statements. Root records any promotion.
V235 moves no RH node and supplies no signed bound.

## Reviewed hashes (all match the packet)

| file | sha256 |
| --- | --- |
| FREEZE.json | eed6c22ba8ac5b5e17dd68578a1c0a5a9c20ffe037b057e695465e21b585343b |
| CuspAdmissibility.lean | bd989771de49ae5214204d1857544b571e9bb1a8a4aaddd4f417741e991fe127 |
| Audit.lean | 20aa9b18c1cc20eca0ae96f9c433df5c1bf856d75bb3b3a42934223fbf0a4a96 |
| TASK.json | fdc41648af1cc3d6aa9e1c2509808e8f7312a7af9e6b2a10db9e484762e94320 (= INPUTS pin) |

The external spec sources match the hashes recorded in FREEZE: l3core.py 62ec09a8…, rcore.py 7d320169…, V233 FINDINGS.json 2cc23465… and V230 s8 7182670e….

## Build and audit (fresh rerun, not reused)

- Command: `review/check_review.py --output .build/v235-review-01 --upstream .build/source-rebuild-final-2026-10-31 --docker`.
  - This is a reviewer copy of the frozen `check.py`. Only five things differ:
    - the `v235-review-` output prefix;
    - `--memory 16g`;
    - the four suppliers are **recompiled** rather than copied;
    - a 16 GB gate;
    - one non-fatal inspection target, `review/Inspect.lean`.
  - Proof limits are the defaults. The run uses `--network none`, the image `sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea` and Lean 4.28.0 (7e01a1bf).
- Result: **PASS**, exit code 0.
  - There were 16 fresh targets, all with exit code 0. The `CuspAdmissibility` log is empty: no warnings, no errors.
  - All 251 upstream modules were verified.
  - Peak RSS was 14.34 GB, reached by ProductBlindness. CuspAdmissibility peaked at 9.44 GB.
  - One container ran at a time, and none remained afterwards.
- Every fresh object is **byte-identical** to the author build `.build/v235-author-01`. That includes `CuspAdmissibility.olean` (9eb3fae0…).
- Suppliers: I recompiled V224 PageQuadratic, V228 ProductBlindness, V231 TauThreeDigits and V232 CarryBound from their pinned sources. Each fresh object equals the object recorded in the committed FREEZE and in the PASS review `BUILD_RESULT.json` (`fresh_equals_recorded = true` for all four).
- Transitive axiom audit, run over every constant whose defining module is `CuspAdmissibility`:
  - There are 374 constants, 4 of them private. The declaration list and the per-constant axiom sets are identical to the author's.
  - Axiom-set counts: {propext, Classical.choice, Quot.sound} 178; {propext, Quot.sound} 45; {propext} 119; none 32.
  - No other axiom appears.
- Source scan: no `sorry`/`admit`/`native_decide`/`axiom`/`set_option`/`instance`/`attribute`/`macro`/`opaque`. Kernel computations use `decide +kernel`.

## Check items

1. **True nearest set vs greedy rounding: PASS.**
   - `nearest x = {c | ∀ d : VecZ, N(x − phys c) ≤ N(x − phys d)}` (l.94). This is a minimum over the whole lattice `phys '' ℤ⁸`, not a descent.
   - `Q` is total. It is defined as `choose` of `exists_isRound` (l.358–366), which rests on `nearest_finite` and `nearest_nonempty` (a finite-ball argument through `latticeN_expand`) and on `exists_lexExtreme`.
   - `Q_eq_iff` and `isRound_unique` hold. `IsRound` with sign 1 picks the lex-min element, and sign −1 the lex-max.
   - `lexsignList` is verbatim `l3core.lexsign`, applied to coordinates 0..7 of the octB coefficient vector. These are the same lattice coordinates rcore and l3core use.
   - Agreement with rcore is only a docstring remark (l.48), not a Lean theorem. I checked it myself as an exact-external calculation (`review/rcore_examples.py`, `.json`, `.log`).
     - The unchanged `rcore.euclid_cf` reproduces the Lean digits for w114 (both rules), w42 and w64 (lexmin) and w42n (lexmax).
     - It does **not** reproduce them for w42 and w64 (lexmax) or for w42n (lexmin). That matches `w42_not_lexmax`.
   - Nothing states or implies the unrestricted Voronoi lemma. Every shell result carries the hypothesis `N(x) < 1/2` or `N(x) ≤ 1/2`.
2. **Shell reduction: PASS.**
   - Two ingredients:
     - the parallelogram identity (l.389);
     - `shell_cases`, which relies on the integrality `latticeN_eval` and on `N = 1 ↔ unitList` (V228).
   - Results:
     - `shell_far`: N(x) < 1/2 and N(λ) ≥ 2 give a strict inequality.
     - `shell_far_le`: N(x) ≤ 1/2 and N(λ) ≥ 3 give a strict inequality.
     - `shell_two`: N(x) ≤ 1/2 and N(λ) = 2 give a tie iff phys λ = 2x.
     - The strict, closed and boundary characterisations (`nearest_eq_zero_of_strict`, `nearest_eq_closed`, `mem_nearest_iff_of_le_half`, `isRound_zero_iff_of_le_half`) are correct, and they are applied with the right hypothesis at each node.
   - `nodes42_normSq` and `nodes64_normSq` prove N(x₃) = 1/2 at both boundary nodes. At those nodes:
     - `nearest_w42_3` / `nearest_w64_3` prove the **complete** nearest set: `0`, plus 14 tied units (an explicit list, equal to the `unitList` filter by kernel check), plus the norm-2 point `W₃ = 2x₃` (`latticeN W₃ = 2`).
     - `lexsign W₃ = 1` closes the lexmin rounding (`node_isRound_two`).
3. **Definitions: PASS.**
   - `Admissible r x₀ ds` requires that the chain ends at `0` and that `IsRound r y 0` holds at every node, x₀ and the final 0 included.
   - `TieFree` asks for `nearest y = {0}` at every node. This is equivalent to the TASK's "nonzero nodes" wording, by `nearest_zero`.
   - `cfChain` is V232 `gaussChain`: `x_k = octInv x_{k−1} − a_k`, with a₁ the outermost digit, as in l3core.
   - `admissible_iff_QDigits` (chain ends at 0, `Q x₀ = 0`, `Q(x_{k−1}⁻¹) = a_k`) is stated and proved correctly through `Q_translate`.
4. **Examples: PASS.**
   - `w114_cusp`: tie-free, admissible under both rules, with x₀ = node lam114 114 = γα⁻¹, α ≠ 0, N(α) = 114 and τ = −1.
   - `w42_cusp` and `w64_cusp`: lexmin with ties, with x₀ = γα⁻¹, α ≠ 0, N(α) = 42 / 64 and τ = −1.
     - The new τ evaluation for w42 is checked by kernel.
     - The words and λ match the V233 `witness_lexmin_a42` / `e3_independent_check` records and the V230 s8 `lexmin` record.
     - The words act on the intended V232 `PR` and `tau` (`PR_map`, `tau_octavian`).
   - `w42_not_tieFree`, `w42_not_lexmax` and `w64_not_tieFree` are proved.
   - Docstrings keep the tied/tie-free distinction intact.
   - **N1 (minor scope note):** `w42_lexmax_image` (l.1189–1194) bundles Admissible lexmax for `node (−lam42) 42`, together with α ≠ 0, N(α) = 42 and τ = −1 for `PR w42n`. It does **not** include `node (−lam42) 42 = γ'α'⁻¹` for `PR w42n`.
     - The identity is true: my Inspect probe checks `ga42n = −ga42` and `be42n = −be42` by kernel, and α and δ are unchanged.
     - It is not proved in the candidate, and the docstring does not claim it.
     - TASK.json lists the lexmax image only as "if cheap", so this is not an overclaim.
     - Root should either record the endpoint at its literal scope, or have the author add the conjunct, which would need a new freeze and review of that change.
5. **Scope: PASS.**
   - The module is structural only: no minimality claim for 42 or 114, no RH node, no signed bound.
   - Docstrings (l.1–49, 1095, 1187, 1332) match the statements.

## Imported premises

No hypothesis remains open. The suppliers are V228 (unitList, `mem_unitList_iff`, polar/polarC, `phys_injective`), V231 and V232 (`PR`, `tau`, `gaussChain`, `octInv`, `node`, `chain_step`, `node_strict`, w114/w64 objects). All four are reviewed, PASS and hash-identical. No open supplier remains.

Still open, as before: the unrestricted E8 Voronoi lemma, minimality, the link to the signed reader, the signed G/H bound and node I.

## Evidence

The full build directory is `.build/v235-review-01/` (`BUILD_RESULT.json`), with the host log at `.build/v235-review-01.host.log`.

Review files: `review/check_review.py`, `review/Inspect.lean`, `review/Inspect.log`, `review/Audit.log`, `review/rcore_examples.{py,json,log}` and `review/VALIDATION.json` (the declarations, `complete_constant_axioms`, all hashes and the image digest).
