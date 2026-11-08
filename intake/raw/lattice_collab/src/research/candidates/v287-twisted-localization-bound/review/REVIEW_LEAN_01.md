# V287L independent Lean review 01

Reviewer: fresh rh:reviewer subagent (non-author; did not write any V287L source). Date 2026-11-06.
Verdict: **PASS at the stated scope** (structural unit, no RH node; closes none of S, I or the
transfer; TwoWidthBound stays OPEN). Target label: lean_verified (promotion is root/STATE's call).

## Reviewed inputs (all hashes re-computed)
- PACKET.json (lattice-graph/research/novel-V287L-twisted-localization-lean-2026-11-06/) 9e39ec13f733303fa6bdc5719e830ca5ec23f52c084aaa6e5d6c0cb57a122097
- FREEZE.json b797bbe654f93b9df2bf01b2603784483b723cba9fc537a008c4332e8674cef6; all 13 file hashes and sizes it records match
  (TwistedLocalizationBound.lean 1765cf64...80c6, Audit.lean a6145c4d...0e5, PrintAxioms.lean c5f049e2...678,
  check.py 2eb4b436...dd7, INPUTS.json 5e5e09a0...ea3cb, TASK.json 4aa876a7...82ae, evidence/* as recorded).
- V275 LocalizationBound.lean 24c65a9cd7bae93c333719b10e190caeede505df4899e0e42ee40188dbfe9d3e, identical to commit 95cd75a (no diff).
- V275 PACKET.json a6ebd6f96f4080b6dbeccf06961c32373df099e1cd3f477d5280b7cdb2b96ad2.

## 1. Intended objects
- `blk` (TwistedLocalizationBound.lean:33) is V275 line 30 byte for byte; only its docstring (line 32) differs.
- Λ = Mathlib `ArithmeticFunction.vonMangoldt` (ArithmeticFunction ℝ; audit direct dependency in
  Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt). No surrogate; `charge` (39-40) is a proof helper only
  and occurs in no main statement.
- Pair filter `q.1 < q.2 ∧ 1 < Nat.gcd q.1 q.2`, weight `(√q.2 − √q.1)/(q.1 q.2)` and right side are V275's.
- θ : ℕ → ℝ arbitrary, only hypothesis |θ n| ≤ 1; multiplicativity not used.

## 2. Statement and hypotheses
- Main theorem (338-344) equals PACKET exact_statement after whitespace normalization (checked
  independently, count = 1, followed by `:=`); hypotheses hθ, hx, hw only; conclusion not weakened.
  `#check` output in PrintAxioms.log confirms the elaborated type.
- `_two` (416), `_four` (426): literal instances w = 2, 4, θ and hθ still universal.
- `_one` (437): V275 exact_statement with only the name changed (independent normalized match). It is over
  V287.blk, a verbatim copy, not the constant V275.blk; definitionally the same object. Harmless.
- `dirichlet_abs_le_one` (447): proved from Mathlib `DirichletCharacter.norm_le_one` + `Real.norm_eq_abs`; not assumed.
- `_dirichlet` (454): all N : ℕ (including N = 0), all χ : DirichletCharacter ℝ N, θ n = χ (n : ZMod N).
  **Renaming q → N is harmless**: it is alpha-renaming of a universally bound implicit variable; with the
  packet's name, `ZMod q` inside the summand would refer to the sum binder q : ℕ × ℕ, so the rename is
  necessary, not just cosmetic. No quantifier or type change.
- Scope note (V287L-6): no claim that any Kronecker symbol (d/·) equals a particular Mathlib
  DirichletCharacter; not needed, since the main theorem covers every |θ| ≤ 1.

## 3. Hidden premises
No sorry/admit/axiom/opaque/implemented_by/extern/unsafe/partial/native_decide/set_option/local
instances/notation/attributes in the source (manual grep). Only `import Mathlib`. Casts are the standard
ℕ → ℝ and ℕ → ZMod N; `(vonMangoldt q.1 : ℝ)` is a type ascription (Λ is already ℝ-valued).

## 4. Fresh build (rerun, not reused)
Command (worktree root): `PYTHONDONTWRITEBYTECODE=1 python3 -B research/candidates/v287-twisted-localization-bound/check.py --output .build/v287-review-01 --docker`
Exit 0, status PASS. Image sha256:615d1fbc...bcea, offline, Lean 4.28.0 commit 7e01a1bf, mathlib
8f9d9cff6bd728b17a24e163c9402775d9e6a365, default limits, docker --memory 10g, peak RSS 6.39 GB.
Defining-module log empty. 41 constants. .olean hashes for all three targets are identical to the
author's build (bitwise reproducible); Audit.log and PrintAxioms.log hashes equal the frozen evidence.
- .build/v287-review-01/BUILD_RESULT.json cc81380c982aa34df3cc7de1a06168a0355c4f7d36182fa8284e669835b3f878
- .build/v287-review-01/Audit.log 0ad294de8e0c7a45495b2f015c8caf226baa125df14b993e7e33bb94f2c37418
- .build/v287-review-01/PrintAxioms.log 0fa80f0153f6d40d34efcdfe93db3ee0e877b492ab8b26a03a6b50f69d9cbae2
- .build/v287-review-01.host.log 9db3379fe00413d27a9768b70ac657fcd121e47d2ffc138275a7132e278f9b20

## 5. Transitive axioms
`#print axioms` for twisted_localization_bound, _two, _four, _one, dirichlet_abs_le_one, _dirichlet:
each `[propext, Classical.choice, Quot.sound]`. Complete-constant audit (collectAxioms over all 41
constants of the defining module): union of axioms = {propext, Classical.choice, Quot.sound}; all
direct dependencies in Mathlib/Init/Batteries.

## 6. Changes from V275
Programmatic per-declaration comparison: blk, mem_blk, charge, charge_nonneg, eq_minFac_of_prime_dvd,
minFac_dvd_of_gcd, vonMangoldt_eq_zero, weight_le, pair_sum_le, product_sum_eq, card_dvd_le,
card_blk_le, sum_vonMangoldt_le, sum_fiber_le, sum_div_minFac_le, final_algebra are textually identical
to V275. New: abs_twisted_le_charge (69), abs_twisted_sub_le_charge (84), twisted_term_le (130), and the
main theorem + corollaries. The main proof differs from V275 localization_bound only in the statement and
in line 384 (`twisted_term_le θ hθ hx0 hq` for `term_le hx0 hq`). Not copied: vonMangoldt_eq_of_gcd,
abs_sub_le_charge, term_le (replaced; not needed). Mathematics of the new lemmas checked: |θaΛa| ≤ Λa,
and Λa ≠ 0 forces a prime power whose minFac divides b when gcd > 1; triangle inequality gives the sum of
both charges. Correct.

## Findings
None requiring correction. Note only: `_one` matches V275's statement over this unit's copy of blk,
not V275's constant (as FREEZE deviations state). No open supplier; unconditional, Mathlib only.
