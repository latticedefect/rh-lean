# V282 window-LP findings: independent review 01 (2026-11-05)

- Reviewer: a fresh rh:reviewer subagent, not the author of V282. It read the sources below, wrote only this file
  and the build output `.build/v282-review-01/` (with its host log `.build/v282-review-01.host.log`), ran no git
  operations and edited no frozen input.
- Brief: `lattice-graph/research/novel-V282-window-lp-findings-lean-2026-11-05/BRIEF_REVIEW.md`
  c5ab1cf8f9f370611a646bf5d994f7303449460519a95d43d876f200116f21e6.
- Driver at review time: claude, session a3ae392c-6f20-483a-90bf-fe50c31b6c1b (parent drives).

**Overall verdict: PASS at the stated scope.** No Lean correction is needed. The Lean statements match the packet and
AMENDMENT_1. `rigidity_of_infeasible` is `lean_conditional` on its explicit hypothesis `hS`. That hypothesis is the
open supplier, to be discharged by V281 `cover_infeasible` in V281C. Section 9 lists the parts of the paper
observations that this unit does not formalize. Integration must not attach `lean_verified` to those parts.

## 0. Hashes read (all verified with shasum before reading on)

| File | sha256 |
| --- | --- |
| PACKET.json (V282) | a98292d56112f487e2cf1735194720ee8fd09458207811b48912e2018ea6b603 |
| AMENDMENT_1.md (V282) | 78e60def9208bedbbfe3044a0034ff2cd725856ccce108933025e36f4b3ed774 |
| V279 PACKET.md | 9b97153b4cf985aac4e6a1e69aaff9089c2de3221d4559d6141fd0bc3904560f |
| V279 RESULT.md (hash only; matches packet) | c181789cba0e0dd557ad1a04053cc024c67b8755b30018cafee4b188f0047387 |
| V278 PACKET.md | c28989f4a84392cd84252d44bcd3de6d2ec7cc21e31170b6ffc040209ab0e382 |
| V278 REVIEW_O6.md | 17f32083cc34fc01c2750898a88566924c149eede45e19c3e54085a8c67bc192 |
| V265 DeterminantRHBridge.lean | d475087381f5425958ac51beb686be0eb5e7f3886c00f216c24f03a7359ef56c |
| V281 PACKET.json | 3a9f32a2e865036c8d72fbf32fb2c371c2bd1703a6bd009cf45a15d6b7841ef4 |
| WindowLPFindings.lean | 679ea1b519ea3da437b6f475283d216f16fd04e38b7ea7204fa0b537a2185c22 |
| FREEZE.json | 8cebda6b4501f40dba7811279e3884dbfc8c16d4c63ef5b41a4829647703880f |
| .build/v282-author-01/BUILD_RESULT.json | 72ca21d8107429600bbcaf391eb2ce82c8385d931af3585771ff33739110dbc7 |

Every file in FREEZE.json `files` matches its recorded hash: Audit.lean 4693c2b9…, INPUTS.json 3f12af35…,
PrintAxioms.lean f77e14d7…, check.py eaa1a97b…, and evidence/ Audit.log 71e96b30…, BUILD_RESULT.json 72ca21d8…,
COMMANDS.json eceba9db…, DECLARATIONS.json 14c67c13…, HOST.log d80d4762…, PrintAxioms.log e1d1633c… and
WindowLPFindings.log e3b0c442… (empty).

## 1. Definitions copied from sources: PASS
- `f`, `blk` and `detBlk` (WindowLPFindings.lean:33, 36, 39–41) equal V265 lines 27, 29 and 31–33 character for
  character. I compared them by reading both files.
- `CoverFeasible` (WindowLPFindings.lean:30) equals the V281 PACKET.json `definitions.CoverFeasible` string, and also
  V281 CoverInfeasibility.lean:29. Only the namespace differs (`DesertTargetAudit.V282`), as AMENDMENT_1 V282-3 says.
- `kW`, `deltaW` and `pB` (WindowLPFindings.lean:44, 47, 50) equal the packet `definitions` strings.
  - `kW` matches k_I = (h_I − √a·H_I)/a, with h_I = Σ n^{−1/2} and H_I = Σ 1/n. This is the form in REVIEW_O6 §1
    (v274.py kernel).
  - `pB` uses the same filter and weight as V275 `localization_bound` (LocalizationBound.lean:334–336), with
    `|g q.1 − g q.2|` in place of the Λ difference.
- `detBlk_eq_deltaW` confirms that kW is consistent with V265's determinant.

## 2. Exact statements and amended statements: PASS
- Source against packet:
  - lemma_Z (:122), pattern_bound (:222), rigidity_of_infeasible (:303), kW_sum_zero (:547) and detBlk_eq_deltaW
    (:553) equal the packet `exact_statements` token for token.
  - window_primes_pinned (:503) equals the packet head and tail, with the hP, hB and hW of AMENDMENT_1 V282-4.
  - check.py checks these texts as well; I also checked them by reading.
- Nat arithmetic:
  - `((N + 3) / 4 + q − 1) / q` is ⌈⌈N/4⌉/q⌉ for q > 0, and `N / q` is ⌊N/q⌋.
  - In pattern_bound, `4a − 4` is truncated subtraction. It matters only when a = 0, that is N = 0, where both sides
    are 0.
  - In lemma_Z, `2a − 1` is the true value because a ≥ 2.
- Scope of pattern_bound: it also proves the upper bound b ≤ 4a, which the paper does not state (V279 §5). It is
  true, since a ≥ y0/q ≥ N/(4q).
- AMENDMENT_1 V282-1 form: the perturbation is `t * (−[i = 1] + [2 ≤ i]·c i)`, used identically at :324–325,
  :431–432 and :439–440. c 1 never enters.
- (P) and (B) are on [1, N] in V271 form wherever they appear, as V282-4 requires.

## 3. Prose put into Lean form (each compared with the cited paper text)
- **anchor_reduction (E2-a, :180): PASS, slightly stronger than the paper.**
  - REVIEW_C2 item 2 (V279 §7): "(W) for g is equivalent to Σ_{i|j} ψ(i) = 0 for j ∈ [a, b] … needs no hypothesis on
    q". Lean takes an arbitrary y0 and needs no q < y0. Only q > 0 is used.
  - The j range `⌈y0/q⌉ ≤ j ≤ ⌊N/q⌋` is exactly the set of j with qj ∈ [y0, N]. "φ supported on qℕ ∩ [1, N]" is
    `hsupp`.
  - E2-a's second bullet (signs ψ(1) ≥ −log q, ψ(i) ≥ 0 off q-powers, and the upper bound) is not a separate
    theorem. It restates (P) and (B). Its i ≥ 2 sign part appears in `anchor_setup` (:264), and ψ(1) ≥ −log q is
    inside `anchor_perturbations`.
- **lemma_Z (:122): PASS.** It states (i), (ii) and (iii) of V279 §4 on ψ : ℕ → ℝ, with hypotheses only on [2, b] and
  rows [a, b]. (ii) is stated as `CoverFeasible a b`. `cover_witness` (:112) proves that the explicit c = ψ/(−ψ 1)
  works.
- **anchor_perturbations (E2-b, :420), perturbation_feasible (:317), perturbation_exists (:404): PASS.**
  - The iff combines E2-b (V278 §4, with the fractional covers of §5) and Lemma Z(ii). The forward direction takes
    t = Λ(q) − g(q). t ≤ log q comes from (P) at q.
  - The feasibility half proves (W), (P) and (B) for every g′ that equals Λ off qℕ on [1, N] and satisfies the
    identity on [1, N/q]. (B) comes from c i ≤ 1, a consequence of the cover rows and `exists_multiple`, together
    with t ≤ log q ≤ log(qi).
  - The paper's E2-b needs only a ≤ log(qt); Lean's derivation is sound and general.
  - perturbation_exists shows that the g′ in the second conjunct exists for every (t, c), so that conjunct is not
    vacuous.
- **anchors_disjoint (E2-c, :488): PASS for the first sentence of E2-c only.** Lean proves "no m ∈ [1, N] is
  divisible by both" over [1, N], which is stronger than over the window. E2-c's further claim, "single-anchor fakes
  add, with coordinatewise bounds", is not formalized. See §9.
- **window_primes_pinned (O6, :503): PASS.** It matches corrected O6 (V278 §6): (P) and (B) on [1, N] give g 1 = 0,
  and (W) at m = p gives g p = log p.
- **delta_split (O6, :517): PASS.**
  - `hy0x : y0 ≤ ⌈x⌉₊` is REVIEW_O6's binding condition (y0 ≤ ⌈x⌉, ρ ≥ 4).
  - `hwN : ⌈w x⌉₊ ≤ N + 1` puts the block inside [y0, N]. It holds for A (w = 2) and U (w = 4) with N = ⌈4x⌉ − 1.
  - The conclusion is Δ_I(g) = P_I + Σ_{a ∈ I, a not prime} k_I(a)·g(a), with P_I = Σ_{p ∈ I} k_I(p) log p.
- **prime_isolated (O2, :596): PASS.** Both halves of O2's first sentence are stated, for A = blk x 2 and for
  p ≥ 2x in U = blk x 4. O2's second half is window_primes_pinned.
- **pB_facts (O1, :627): PASS at packet scope, weaker than the paper.**
  - The triangle inequality matches O1.
  - The invariance is proved only for a global constant shift g + t. O1's claim is about a shift constant on one
    connected component of the noncoprime graph G_B, and that claim is not formalized. See §9.
- **noncoprime_partners (O4, :695): PASS at packet scope, different form from the paper.**
  - Lean bounds #{n ∈ B : gcd(a, n) > 1}, which includes n = a. So it implies the partner count.
  - It holds for every a ≥ 1, not only composite a.
  - The summand bound is (w − 1)x/p + 1, not O4's |B|/p + 1. |B| differs from (w − 1)x by less than 1, so this is a
    valid rigorous form, but it is not literally O4's expression.
  - O4's weight bound w(m, n) ≤ (√w − 1)x^{−3/2} and the gain-per-cost estimate are not formalized.
- **kW_sum_zero (O3, :547): PASS.** It proves Σ k_I = 0 for x > 0. The consequence about shifting the composites
  (−c·Σ_{prime powers} k_I) and the asymptotic remarks are not formalized. The packet puts the asymptotic remarks out
  of scope.

## 4. Hypotheses kept but not used: PASS (no effect on the intended objects)
- **hB in anchor_perturbations (:423, :444).**
  - The theorem would hold without (B), so as stated it is less general than what is provable.
  - Every window-LP-feasible g satisfies (B), so the intended objects lose nothing.
  - This agrees with REVIEW_C2 "(B) is not used". The (B) in the conclusion, for g′, is proved, not assumed.
- **hy0 in window_primes_pinned (:503, :505).** It restricts the theorem to y0 ≥ 1. The intended y0 = ⌈N/4⌉ is ≥ 1
  whenever N ≥ 1, and for N = 0 there is no prime ≤ N. No loss.
- **hx and hw in delta_split (:517, :525–526).** They restrict the theorem to x ≥ 1 and w > 1. The intended blocks A
  and U have w ∈ {2, 4} and large x. No loss.
- Each is held by `have _h := h` with no other effect. The hypotheses are satisfiable (see §6), so none of them
  makes a theorem vacuous.

## 5. rigidity_of_infeasible and hS (:303, :311): PASS, lean_conditional
- **Form.** `hS : ¬ CoverFeasible (((N + 3) / 4 + q − 1) / q) (N / q)` says that S(⌈y0/q⌉, ⌊N/q⌋) is infeasible at
  ρ = 4. This is exactly the anchor's own pattern, as in REVIEW_C2 item 2.
- **Role.** It is used once, to rule out the branch ψ(1) < 0 of Lemma Z(ii) (:311). Lemma Z(iii) excludes ψ(1) > 0,
  and Lemma Z(i) with `hsupp` gives g = Λ on [1, N].
- **2a − 1 ≤ b.** This comes from pattern_bound together with a ≥ 2 (`anchor_ab`). The paper derives it instead from
  "infeasible implies b ≥ 2a". Both are valid; Lean's route avoids depending on V281.
- **Scope.**
  - The theorem is only at ρ = 4. The paper consequence holds for general y0; the packet fixes ρ = 4.
  - "√N < q" is `N < q * q`, which is equivalent over ℕ.
  - (B) is not used, as in the paper.
- **Open supplier.**
  - hS is discharged only by V281 `cover_infeasible (ha : 10 ≤ a) (hb : 4a − 4 ≤ b)` (V281 PACKET), combined with
    pattern_bound, for anchors with ⌈y0/q⌉ ≥ 10.
  - For a ∈ {2, …, 9}, V281 small_patterns lists 13 feasible patterns, where hS is false. In those cases the
    theorem is correctly vacuous, and E2-b fakes exist there.
  - Until V281C proves the unconditional statement, this result is `lean_conditional` on hS. FREEZE.json labels it
    that way, correctly.

## 6. Hidden premises, vacuity, forbidden constructs: PASS
- **No hidden premise.** Every hypothesis is in the statement. There is no `variable`, instance or attribute
  injection, and the only import is `Mathlib`.
- **The hypotheses are jointly satisfiable.**
  - g = Λ satisfies hP, hB, hW and hsupp for every N and q, since Σ_{d|m} Λ(d) = log m.
  - hqN and hqy hold together, for example at N = 100, q = 11 (y0 = 25, a = 3, b = 9).
  - Adding hS, an example is N = 4000, q = 67: y0 = 1000, a = 15, b = 59 ≥ 56. hS holds there by V279 Theorem AR,
    proved in V281 (outside this unit).
  - The delta_split hypotheses hold at x = 1000, w = 2, N = 3999, y0 = 1000.
- **No forbidden constructs.** My scan of WindowLPFindings.lean finds no `sorry`, `admit`, `native_decide`, `decide`,
  `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option`, `macro`, `elab`, `notation`, `instance`,
  `attribute` or `private`. Proof limits are at their defaults.
- **Minor gap in check.py.** check.py's supplementary regex (check.py, the `forbidden` line) does not include
  `opaque` or `unsafe`, the same gap as noted in V275 REVIEW-01. It does not matter here: my own scan finds neither
  token, and the transitive audit is the authoritative check.

## 7. Fresh build and transitive axiom audit: PASS (rerun, not reused)
- **Command.** From the worktree root:
  `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v282-window-lp-findings/check.py --output .build/v282-review-01 --docker`.
  It ran in the background, one build at a time, and exited 0.
- **Environment.**
  - Image sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea, run offline (`--network none`,
    `--memory 10g`).
  - Lean 4.28.0, commit 7e01a1bf5c70fc6167d49c345d3bf80596e9a79b.
  - Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Every dependency HEAD matched lake-manifest and its tree was
    clean.
  - The host-side packet checks passed.
- **Evidence.**
  - `.build/v282-review-01/BUILD_RESULT.json`: 6ce68e4515daef2d72048126074e6148f2c98132e7bb1af79aed4c3660cd4ab8,
    status PASS.
  - `.build/v282-review-01.host.log`: ded0f4b53b94083aa1f369c70e20173987ba72f96865e17ec6748fbf7dab916a.
- **Comparison with the author build.**
  - The source hashes are identical.
  - All three objects (WindowLPFindings, Audit, PrintAxioms) are bit-identical to `.build/v282-author-01`.
  - The logs are identical: WindowLPFindings.log is empty (no warnings), Audit.log is 71e96b30… and
    PrintAxioms.log is e1d1633c….
- **Axiom audit.**
  - All 116 constants defined in module WindowLPFindings are audited with `Lean.collectAxioms`, including generated
    and auxiliary constants.
  - The set of declarations and the per-constant axiom records are identical to the author's.
  - The union of axioms is exactly {propext, Classical.choice, Quot.sound}.
  - `#print axioms` for the 15 main theorems agrees with the audit. pattern_bound uses only propext and Quot.sound.
  - The direct dependencies are all in Init, Batteries or Mathlib, and no project module is imported.

## 8. Endpoints audited
- Definitions: CoverFeasible, f, blk, detBlk, kW, deltaW, pB.
- Helpers: mem_blk, pos_of_mem_blk, sum_divisors_split, exists_multiple, row_filter, cover_witness,
  filter_dvd_divisors, row_residual, row_residual_mul, vonMangoldt_mul_eq_zero, anchor_ab, anchor_setup,
  eq_of_psi_one, rpow_neg_half, kW_eq, two_mul_le_of_gcd, pB_weight_nonneg, card_dvd_le.
- The 15 main theorems listed in FREEZE.json `main_theorems`.
- All are in namespace `DesertTargetAudit.V282`.

## 9. Scope notes for integration (not Lean corrections)
1. **What lean_verified covers.** It applies to the Lean statements above, not to the full paper text of O1, O3, O4
   or E2-c. These parts remain `paper_argument`:
   - O1: invariance under a shift that is constant on one connected component of G_B;
   - O3: the effect of a constant shift on the composites, and the asymptotics;
   - O4: the weight bound and the gain-per-cost estimate, and the literal |B|/p form;
   - E2-c: "single-anchor fakes add, with coordinatewise bounds";
   - O2: "(L) can only act on composites and prime powers" (an interpretation).
2. **rigidity_of_infeasible is lean_conditional on hS** until V281C. It is stated at ρ = 4 only.
3. **Bridge lemmas for downstream use.** V282 redefines `CoverFeasible`, `blk` and `detBlk` in its own namespace.
   Any downstream use that needs V265 `detBlk` or V275/V281 objects needs a bridge lemma, for example by `Iff.rfl`
   or `rfl` as in AMENDMENT_1 V282-3.
4. **What the unit does not do.** It bounds no P_I and adds no S/I edge, and TwoWidthBound stays OPEN, as FREEZE
   scope says.
