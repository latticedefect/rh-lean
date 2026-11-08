# V271 window rigidity: independent review 01

- Reviewer: fresh rh:reviewer subagent, launched by the claude driver session
  a3ae392c-6f20-483a-90bf-fe50c31b6c1b. Not the author: the author was the rh:formalizer
  agent ae1f3b104fb682ea9. I did not write or edit any candidate source.
- Date: 2026-11-04 (local) / 2026-11-05 UTC.
- Driver check: `rh driver check --host claude --session a3ae392c-...` returned rc=0
  (claude drives, revision 3).

## Verdict

**PASS at the stated scope.** `DesertTargetAudit.V271.window_rigidity` is an unconditional
Lean proof (Mathlib only) of Theorem R6 exactly as stated in PACKET.json `exact_statement`.
Its scope is set by FREEZE.json/TASK.json. It is a restatement-type result (C7): the ρ ≥ 6
certificate families determine Λ on [1, N]. It advances neither node S nor node I, and it is
not a signed control, transfer or RH implication. There are no open suppliers.

## Reviewed hashes (all re-verified against the files)

| File | sha256 |
| --- | --- |
| FREEZE.json | e6e54a5e50d6981e09591dee82cb4b80ecfa4682f9c477a527c96bfb48577119 |
| WindowRigidity.lean | 135760234caf2e5c1e618a1391b1c596273905d0a7c02ebfe3a323213599078f |
| Audit.lean | 3a10656adf001e1a3635db653e0abfffab8c6be9f00f53862cedbc20d5aa48c8 |
| PrintAxioms.lean | 64a159932ff439d1b70ea9ffb08046bc911670150bea8f80c3cb4a65e4108b94 |
| check.py | 924bab87abb0a594c330603d05c1afb5e148c0a3134196d82cb58b9597fddb4c |
| TASK.json | 94454ab85907e307ba4db01abc980aa1341b1e182ef62baeb7c410ae0f33ed4e |
| INPUTS.json | 9a9e77b49280c2ed9f849a91ff618763dfd88219590050872945eb82a2565c20 |
| PACKET.json (authority) | 837691f21e43021126609f1068c8f30a26c05a8da98c4131dddcb3dabee6d88f |
| PROOF_R6.md | d36919ff12822a799ca6fe97427ba44b563ca6055e12c9831d27d3931183c947 |
| REVIEW_R6.md | e0d462d96ce3c1ae22db663a2912199bcbc86993af53c45b848e577e31fb3ac9 |
| tools/axiom_records.py | 4d1ff02e9a18eb1b21fe8443577a24aaabac57140e5f08dde715ac8b8657a5b4 |

All 14 file entries in FREEZE.json `files` match their sha256 values on disk.

## 1. Statement against exact_statement (PACKET.json)

WindowRigidity.lean:200-204, compared word for word (the packet's ASCII `Nat`, `Real`, `<=`,
`forall`, `->` written in Unicode):

- `(N y0 : ℕ) (g : ℕ → ℝ)`: same binders in the same order.
- `hy0 : 1 ≤ y0`, `hN : 6 * y0 ≤ N`: identical.
- `hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n`: identical (P).
- `hB : ∀ n, 1 ≤ n → n ≤ N → g n ≤ Real.log n`: identical (B), with `Real.log ↑n`.
- `hW : ∀ m, y0 ≤ m → m ≤ N → Finset.sum (Nat.divisors m) g = Real.log m`: identical (W).
- Conclusion `∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n`: identical.
  The equality is in ℝ, using mathlib's real-valued `ArithmeticFunction.vonMangoldt`.

The elaborated type in the fresh `PrintAxioms.log` (`#check`) matches FREEZE.json
`main_theorem_check`. The direct-dependency audit resolves the objects to mathlib:
`ArithmeticFunction.vonMangoldt` (Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt),
`Nat.divisors` (Mathlib.NumberTheory.Divisors), `Real.log`
(Mathlib.Analysis.SpecialFunctions.Log.Basic), `Finset.sum`, and
`Nat.exists_prime_lt_and_le_two_mul` (Mathlib.NumberTheory.Bertrand).

- There is no surrogate definition. The only definition, `Rows` (line 29), is a helper
  abbreviation of (W) and does not appear in the main statement.
- There are no hidden premises, no typeclass assumptions and no extra hypotheses.

Against the paper (PROOF_R6.md, Statement):

- The paper takes g on {1, …, N}. Lean takes g : ℕ → ℝ with every hypothesis restricted to
  [1, N]. These are equivalent: each row Σ_{e|m} g(e) with 1 ≤ m ≤ N reads only g on [1, m].
  The value g(0) is never constrained or used.
- The paper's y0 ≤ N follows from 6·y0 ≤ N.
- The N ≥ 6(y0−1) strengthening is correctly excluded, as PACKET.json `hypotheses_fixed` requires.

## 2. Build reproduced (fresh, docker)

- Command, run from the worktree root:
  `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v271-window-rigidity/check.py --output .build/v271-review-01 --docker`
  This was one build, in the background. Exit 0.
- Image sha256:615d1fbc… (`--network none`, `--memory 10g`). Lean 4.28.0, commit 7e01a1bf…;
  mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365. Default limits: the source has no
  `set_option`.
- Result: `status PASS`, 42 constants, peak RSS 6,379,748 kB.
  `.build/v271-review-01/WindowRigidity.log` is empty (0 bytes: no warnings, no sorry).
- Evidence:
  - `.build/v271-review-01/BUILD_RESULT.json` sha256 d0498d85b64a85a787afedcf1b21a3b8719cdc2f1d4dbc80e72a00b3a6b08a26
  - `.build/v271-review-01.host.log` sha256 cccfc39e54ecb35b52012bef200e118f21fa1e1fb87d21ed167d755d1aed050f
  - `.build/v271-review-01/Audit.log` sha256 cff79837…3e40, byte-identical to the author's evidence/Audit.log
  - `.build/v271-review-01/PrintAxioms.log` sha256 36e0d4d5…849c, byte-identical to the author's
- The .olean hashes for WindowRigidity, Audit and PrintAxioms (d2a54119…, 9c3178d8…, a4ad5d21…)
  equal the FREEZE.json `objects` values, so the build is bit-for-bit reproducible.

## 3. Axioms

- `#print axioms DesertTargetAudit.V271.window_rigidity` prints
  [propext, Classical.choice, Quot.sound].
- The complete-constant audit (Audit.lean, `Lean.collectAxioms`, which is transitive through
  Mathlib) has 42 records, one per constant defined in module WindowRigidity. That covers all
  8 endpoints plus the generated `_proof_*`/`_simp_*` auxiliaries.
- The union of axioms over all 42 records is exactly {propext, Classical.choice, Quot.sound}.
- check.py enforces coverage equality: inventory = defining-module records = axiom records.
  All 90 direct-dependency modules are Mathlib or core.

## 4. Forbidden content

- WindowRigidity.lean has a single import, `import Mathlib` (line 1).
- It has no `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `set_option`,
  `implemented_by`, `extern`, `unsafe`, `partial` or attributes.
- It does not import legacy Generations, OriginalMellinRH or any project module.
- Audit and PrintAxioms import only WindowRigidity.
- These token checks are supplementary. Section 3 is the authoritative evidence.

## 5. Deviations (FREEZE.json/TASK.json). All are proof-detail only.

1. **Bertrand at k = ⌊y/c⌋ instead of ⌈L⌉** (`exists_odd_prime_window`, lines 48-65).
   - With k ≥ 3 and P ∈ (k, 2k]: cP ≥ c(k+1) > y and cP ≤ 2ck ≤ 2y ≤ 3y. P > 3 is odd.
   - The weaker conclusion y ≤ cP ≤ 3y is all that `pow_two_le_log_two` needs:
     2cP ≤ 6y ≤ N (line 76).
   - The lemma is not part of the statement. Sound.
2. **j = 1 via the prime row instead of (B).**
   - It is valid because 2^0 = 1 < y follows from `hj`.
   - It uses fewer hypotheses than the paper, and (B) is still used for g(1) = 0 (line 106).
   - Sound.
3. **Nat.find for minimal A, and the sum-of-nonnegatives split** (lines 96-119).
   - Same argument as the paper's row 2^A, and 2^A ≤ N is derived (lines 100-105).
   - Sound.
4. **Inclusion–exclusion as an inequality** (lines 136-169).
   - It uses D(2n) ∩ D(3n) = D(n) and D(2n) ∪ D(3n) ⊆ D(6n) with (P). It gives R(n) ≥ log n
     without naming the remainder term.
   - The upper bound comes from `le_rowDiff` at e = 2^(v₂(n)+1), plus Step 1.
   - This is equivalent in content to the paper. Sound.
5. **Iteration by strong induction on y ↦ (y+1)/2** (`rows_one`), with 6·⌈y/2⌉ ≤ 6y ≤ N kept.
   - The final Möbius step is strong induction on n using `vonMangoldt_sum` and
     `cons_self_properDivisors`.
   - It proves exactly g = Λ on [1, N]. Sound.
6. **Statement deviation.** None, as confirmed in section 1.
7. **Nothing copied from v265.** Confirmed: INPUTS.json has `files: []`, and the only import
   is Mathlib.

## Imported assumptions and open suppliers

None. The only external inputs are Mathlib lemmas, including Bertrand's postulate
`Nat.exists_prime_lt_and_le_two_mul`, which is proved in Mathlib.

## Non-blocking notes

- (B) is used only at n = 1. This matches the paper's hypothesis set, and the statement is
  correctly kept as specified.
- The hypotheses are satisfiable (g = Λ satisfies (P), (B) and (W)), so the theorem is not
  vacuous. This is noted for scope only and is not part of the claim.
