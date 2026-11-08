# V271 — window rigidity at ratio 6 (Theorem R6)

**Status:** lean_candidate, frozen, awaiting independent non-author review. Unconditional; Mathlib only.

`DesertTargetAudit.V271.window_rigidity` proves Theorem R6 of PROOF_R6.md (reviewed paper argument,
REVIEW_R6.md): for `N y0 : ℕ` and `g : ℕ → ℝ` with `1 ≤ y0`, `6 * y0 ≤ N`, (P) `0 ≤ g n` and (B)
`g n ≤ Real.log n` for `1 ≤ n ≤ N`, and (W) `Finset.sum (Nat.divisors m) g = Real.log m` for
`y0 ≤ m ≤ N`, it concludes `g n = ArithmeticFunction.vonMangoldt n` for every `1 ≤ n ≤ N`.

Scope (C7): a restatement-type rigidity result for the ρ ≥ 6 window families; it advances neither node
S nor node I and implies no map change.

Proof follows the paper: Step 1 (powers of 2; Bertrand `Nat.exists_prime_lt_and_le_two_mul`), Step 2
(one halving step by inclusion–exclusion at 2 and 3 and the 2-adic difference), Step 3 (strong downward
iteration, then strong induction against `ArithmeticFunction.vonMangoldt_sum`). Deviations of detail
are listed in TASK.json and FREEZE.json.

Audit: all 42 constants of WindowRigidity, transitive axioms ⊆ {propext, Classical.choice, Quot.sound};
`#print axioms window_rigidity` = [propext, Classical.choice, Quot.sound] (evidence/PrintAxioms.log).

Build: `python3 research/candidates/v271-window-rigidity/check.py --output .build/v271-author-01 --docker`
(3 targets, exit 0, 15 s wall).

[Source](WindowRigidity.lean) · [freeze](FREEZE.json) · [task](TASK.json)
