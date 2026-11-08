# V281 independent review 01 (2026-11-05)

Reviewer: independent rh:reviewer subagent (Claude), not the author of V281, spawned by the driving
Claude session a3ae392c. Brief: lattice-graph/research/novel-V281-cover-infeasibility-lean-2026-11-05/BRIEF_REVIEW.md
(sha256 0a352d7b10eb09a749f986ee79ee2ff1f615440ff19192f87bf3923bf4d5f078). No git operations; no source edited.

**Overall verdict: PASS** at the stated scope. That scope is the combinatorial core of V279, unconditional over the
packet's object `CoverFeasible`, Mathlib only. It is off the RH critical path: no P_I bound, no S/I edge,
TwoWidthBound OPEN, and the Lemma Z / window-LP link is left to V282/V281C. No corrections are needed.

## Hashes read (all verified before reading)

| File | sha256 |
| --- | --- |
| PACKET.json | 3a9f32a2e865036c8d72fbf32fb2c371c2bd1703a6bd009cf45a15d6b7841ef4 |
| AMENDMENT_1.md | 9b6cbfdc610d0856cbb3625afa0dc62022fc8cf6a8dd5a740094e867377ff8e5 |
| V279 PACKET.md | 9b97153b4cf985aac4e6a1e69aaff9089c2de3221d4559d6141fd0bc3904560f |
| V279 RESULT.md | c181789cba0e0dd557ad1a04053cc024c67b8755b30018cafee4b188f0047387 |
| V279 REVIEW_C2.md | b1e49315655cfc11537d46be955d55f8db41e7c448421dfbe0c584937dbda4e3 |
| V279 REVIEW_AR.md | 6ca2b94a197ccf75ef5183ebf2604db8b2cbc02892533ee6adc5855ba2d41999 |
| v279_c2_run1.jsonl | 8a6268e67f46d04f120bfea0a0bf8fd908d6ee0470f2368596088188be809251 |
| v281_precheck_run1.py / .jsonl / .out | 07d44733… / 2a5515f9… / 47e449a8… (full hashes match AMENDMENT_1) |
| CoverInfeasibility.lean | b0e019fd55f491939c27d7b1effb7329947ff116581ae77afb18af0988113754 |
| CoverData.lean | fc117740e11727f0a054eea2c5741a18b16bce64bd9512819fa4414bd200b731 |
| gen_data.py | b9ad3f52f1b7700b8ad26e8c2f414029d72d4055459f1221a8490732ffd86f5d |
| FREEZE.json | 720232671d7a0369602cfe60f316bc9686d3eeacb8165814ea55527b8ee00737 |
| .build/v281-author-01/BUILD_RESULT.json | 8861f719f53b6dba238aef941934d8fb2c47caf1db370abc59bca479ca68c70a |

All 16 files listed in FREEZE.json match their recorded sha256. These include Audit.lean 1610d42a…,
PrintAxioms.lean 8e19a3e5…, check.py 69fbdf66…, INPUTS.json 3d975d37…, TASK.json 97ddb18f… and the evidence/
files. `rh check` passed: 106 manifests, 8460 unchanged files.

## Item 1. CoverFeasible: PASS
CoverInfeasibility.lean:29 is the packet definition verbatim: c : ℕ → ℝ, nonnegative on 2 ≤ i ≤ b, with row sums
over `(Nat.divisors j).filter (2 ≤ ·)` equal to 1 for every a ≤ j ≤ b. check.py also compares it against
PACKET.json byte for byte, after whitespace normalization. This is the V279 §0 object S(a, b). There is no surrogate.

## Item 2. Statements against Lean: PASS
I compared each `#check` in my fresh PrintAxioms.log with the packet and amendment.
- cover_infeasible, cover_mono, three_smooth_gap and small_patterns are verbatim from the packet.
  cover_feasible_short is verbatim from AMENDMENT V281-1 (2 ≤ a). The packet's 1 ≤ a form is false at a = 1, so
  the amendment corrects a false statement and does not weaken a true one.
- Nat subtraction: `4*a-4` and `2*a-1` truncate only at a = 0. Every theorem with these terms assumes a ≥ 2, 7
  or 10, so truncation never occurs. The ℝ cast in three_smooth_gap is explicit (`(2:ℝ)^α * 3^β`). The bound
  `32 * X / 27` is real division.
- pair_certificate (:106) quantifies over an arbitrary `W : List (ℕ × ℕ)`, with w = (d, p).
  - Its hypotheses are exactly those of V281-2: `w.2.Prime ∧ a ≤ w.1 ∧ w.2 * w.1 ≤ b`.
  - Coverage reads: every i ∈ divisors j0 with 2 ≤ i has some w ∈ W with i ∣ p d and ¬ i ∣ d.
  - With a ≤ j0 ≤ b, this is §5 Lemma P exactly. It is not specialised to the data or to p ∈ {2, 3}.
  - Degenerate case: a = j0 = 0 makes coverage vacuous. The conclusion ¬CoverFeasible 0 b is still true, because
    row 0 has an empty sum. Since this is a proved theorem, nothing false can follow.
  - The proof is direct zero forcing (zero_of_pair). It is mathematically the paper's Farkas vector
    −e_{j0} + Σ(e_{pd} − e_d), and no statement changes.
- lemma_C (:327) takes the packet hypotheses literally: 7 ≤ a, j0 = 2^α 3^β, 2 ≤ α, 1 ≤ β, 3a ≤ j0 ≤ 4a − 4.
  - Its conclusion is ¬CoverFeasible a (4a − 4).
  - The supporting lemma_C_cover (:232) proves §7 coverage for every divisor i ≥ 2. Its five branches match the
    consolidated §7 statement:
    - k ∈ {1, 2} → (j0/3, 3);
    - k = 3 → (j0/2, 2);
    - even i < a → (d, 2) with d ≡ i/2 mod i;
    - 3^β → (j0/3, 3);
    - 3^t with t < β → two consecutive multiples of 3^{t−1}.

## Item 3. Coverage of cover_infeasible: PASS
cover_infeasible (:404) first applies cover_mono, reducing to b = 4a − 4. That covers every b ≥ 4a − 4. It then
splits on a:
- **a ≥ 192:** Lemma S at X = a/4 ≥ 48 gives m = 2^α 3^β with a < 4m and 27m ≤ 8a. Take j0 = 12m = 2^{α+2} 3^{β+1}.
  - Then 3a ≤ 12m holds.
  - 12m ≤ 4a − 4 follows from 108m ≤ 32a ≤ 36a − 36, which holds for a ≥ 9 (checked by omega).
  - lemma_C then applies, with its 7 ≤ a satisfied.
- **10 ≤ a ≤ 191:** finite_range.

The boundary falls between 191 and 192, with no gap or overlap. Every a ≥ 10 lands in exactly one branch.

## Item 4. Finite parts: PASS
- **What the kernel checks:** `checkPair` (:338) tests:
  - a ≤ j0 ≤ b;
  - every pair has p ∈ {2, 3} (hence prime), a ≤ d and p d ≤ b;
  - every i < j0 + 1 with 2 ≤ i ∣ j0 has a pair with i ∣ p d and ¬ i ∣ d.
- **Soundness:** `checkPair_sound` (:344) derives ¬CoverFeasible from a true checkPair through the general
  pair_certificate.
- **Ranges:** `finiteCheck` (:374) evaluates `checkPair a (4a−4) j0 W` for every 10 ≤ a ≤ 191. A missing entry
  evaluates to `false`. The check runs at b = 4a − 4 itself, not at bP.
- **Kernel proof:** `finiteCheck_eq` is proved by `decide +kernel`, and `finite_range` unpacks it.
- **Data:** CoverData.lean has no imports and defines only three data lists.
  - My build reran `gen_data.py --check` on the host and got PASS. CoverData.lean is byte-identical to the
    regeneration from the two pinned jsonl files (hash-checked inside the generator).
  - gen_data rejects any row unless bP ≤ 4a − 4 and exact.
- **A wrong data entry cannot yield a false theorem.** Any bad entry makes the Bool false. `decide +kernel` then
  fails and the build fails. The data only selects witnesses, and every inference goes through proved soundness
  lemmas.
- **C1 vs C2:** the paper's hand-off (§6, last bullet) cites the C1 Farkas certificates as `exact_external`. Lean
  uses the C2 Lemma P certificates instead, re-checked at 4a − 4.
  - The theorem is the same, so the claim is unchanged.
  - The evidence is strictly stronger: the C1 external-certificate step is replaced by kernel-checked
    certificates. Lean depends on neither C1 nor any external solver.
  - This is a provenance deviation, disclosed in FREEZE `deviations`. It is not a correction.

## Item 5. small_patterns: PASS
`smallCheck` (:541) enumerates a ∈ [2, 9] and b ∈ [4a − 4, 4a], 5 cells per a, so 40 cells in all.
- `cellCheck` (:529) requires a verified cover for each cell in `smallPatterns`.
  - `checkCover`: every row j ∈ [a, b] has `rowZ` = 1. `divisorSum_eq` ties `rowZ` to the Finset divisor sum.
  - The 0/1 values are rational and nonnegative.
- Every other cell requires a verified integer Farkas certificate.
  - `checkFarkas`: the total over [a, b] is < 0, and every column 2 ≤ i ≤ b is ≥ 0.
  - `iccSum_eq` and `colSum_eq` tie these sums to the Finset forms, and `farkas_certificate` is the general
    soundness lemma.
- `cellCheck_sound` gives both directions: listed implies feasible, and unlisted implies infeasible.
- The 13-element list is therefore pinned by the kernel and is not trusted from data.
- The precheck jsonl independently has 40 rows, and its feasible set equals the 13 listed patterns.
- The final theorem uses the literal list, which is definitionally equal to `smallPatterns`.

## Item 6. decide +kernel and trust: PASS
- Only two tactic calls use kernel decision: `decide +kernel` at :380 and :545.
- `decide +kernel` type-checks `of_decide_eq_true (Eq.refl true)` in the kernel through an auxiliary theorem.
- It does not use `Lean.ofReduceBool`, compiled code or `native_decide`.
- The audit confirms this:
  - `finiteCheck_eq._proof_1_1` has [propext], and `smallCheck_eq._proof_1_1` has [propext, Quot.sound].
  - No `Lean.ofReduceBool` or `Lean.trustCompiler` appears anywhere in Audit.log. Either would be listed, because
    each is an axiom.
- The only trust is the standard kernel, including its built-in Nat literal arithmetic.
- My grep found no `sorry`, `admit`, `native`, `axiom`, `set_option`, `maxHeartbeats`, `maxRecDepth`,
  `implemented_by`, `extern`, `unsafe`, `opaque`, attributes or instances in either owned module. The limits are
  Lean defaults.

## Item 7. Fresh build and transitive axiom audit: PASS (rerun)
- **Command:** `python3 -B research/candidates/v281-cover-infeasibility/check.py --output .build/v281-review-01
  --docker`. It ran in the background, with no other build running.
- **Toolchain:** image sha256:615d1fbc…, `--network none`, `--memory 10g`, Lean 4.28.0 (commit 7e01a1bf),
  mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. The exit code was 0 and the status PASS.
- **Logs and outputs:** the logs of the owned modules are empty. Peak RSS was 7.6 GB.
- **Determinism:** all four .olean hashes are bit-identical to the author build. They are:
  - CoverData 7776b3fb…
  - CoverInfeasibility 2253e97f…
  - Audit 68656cb7…
  - PrintAxioms 9684317f…
- **Evidence:**
  - .build/v281-review-01/BUILD_RESULT.json sha256 95773abc2b350d59680cd168c28346086fe3c22b69ea40954c5f83530c56d9e1
  - .build/v281-review-01.host.log sha256 12477f607d0c0fd4672db078ff2726faa3ecf0617213a7918189f1dd163227c9
- **Audit (parsed independently):**
  - 124 distinct constants of CoverData and CoverInfeasibility, with 124 axiom records. This includes the
    generated `_proof_*` constants.
  - The union of their axioms is exactly {propext, Classical.choice, Quot.sound}.
  - The direct external dependencies come only from Init and Mathlib.
  - `#print axioms` for the seven main theorems gives [propext, Classical.choice, Quot.sound], consistent with the
    audit.

## Open premises
None inside the scope. No hypothesis keeps an open supplier: every theorem is unconditional over CoverFeasible.
Outside this unit, the link to the window LP and RH stays open (V282, V281C, TwoWidthBound OPEN).

Suggested label after canonical integration: lean_verified for the seven main theorems and their helpers, at the
scope above.
