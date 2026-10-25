# Brief: the α right-hand-side test (written before the session that runs it)

Date: 2026-10-18. Written by the review session for a separate Opus session; kept here so the instructions are on the record and can be checked against what was done. Nothing in this brief has been computed yet; no family member's α has been evaluated by the author of this brief.

## 0. Rules that bind this session (verbatim from the repository's CLAUDE.md)

> **SEARCH SPHERE PACKING FIRST — the rebuild rule (binds EVERY agent dispatch).** The vendored Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has REDUCED what you are about to build. Before any build, derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be named, the search has not happened — stop and search. Absence claims require an exhaustive SHOWN search (terms listed). **Every agent prompt must include this rule verbatim and must cite the corpus files the agent is to stand on — agents do not inherit session memory.** **THE THIRD CORPUS (added 2026-08-31, after `RankOneInterlacing` was rebuilt-around):** our own sibling namespaces — `ClassicalRH/` (incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` — are corpora under the SAME rule. Every search sweeps them; every absence claim covers them; "both corpora" without the sibling trees is not an audit.

Corpus locations in this checkout (names from `git ls-tree`; the trees are in the sparse checkout only if you add them with `git sparse-checkout add`): `thesis_final/16_riemann_hypothesis/lean_rh_final/SpherePacking/`, `.../lean_rh_final/ClassicalRH/`, `.../lean_rh_final/PrimeNumberTheoremAnd/` (Mathlib beneath it), `.../lean_rh_final/RHClose/`, and `thesis_final/lean/Framework/`. This task builds no theorem, so the expected outcome of the search is a shown absence; it must still be run and listed (terms: integer relation, PSLQ, LLL, lattice reduction, continued fraction, Brandt module, Hecke operator, fine-structure, resolvent trace).

> **Read sources in full. Never build from a synthesis. Never compress findings.** Section-sampling is sampling. Sage-verifying is not reading.

> **Tier-mark every claim.** One of: Theorem-grade · Computation-grade · Identification-grade · Retracted.

> **No agents.** Do all reading, analysis, and writing yourself — never delegate to subagents.

> **Sage scripts are data, not prose.** No editorial commentary in scripts.

Also from CLAUDE.md's "rules learned": tables typed by hand get diffed by script. And from the owner: nothing is committed ("Don't commit yet"); you share the checkout with the review session, so touch only the files named in §6, commit nothing, switch no branch.

## 1. What is being tested, in one sentence

Whether the thesis's α⁻¹ is predicted by its own stated rule for the right-hand side of the digit system, or only calibrated to CODATA 2018.

## 2. What the chapter itself already says (read these in full before anything else)

- `thesis_final/06_alpha/chapter.md` §6.3–§6.4 whole, and §6.6.5. In particular §6.4.4: the fit target is CODATA 2018, α⁻¹ = 137.035999084(21); the model value 137.03599908399999785… is 4.43σ below CODATA 2022's 137.035999177(21); "matching digits extracted from the printed central value does not independently verify five base-240 coefficients".
- §6.4.5–§6.4.7 and the passage around line 1560–1613: the right-hand side of A·c = rhs is equivalent to seven margins and two moments of a 4×3 table: R = (−34, −96, 111, 51), C = (129, 28, −125), g′(±1) = (243, −625). Three margins are named framework constants (R₀ = −σ₃, C₁ = σ₁b, C₂ = −S³); R₁, R₂, R₃, C₀ and the two moments are "recorded as data".
- `thesis_final/THE_PICTURE_2026-09-06.md` lines 452–463: open item (i) is "the derivation of the α right-hand-side digits (Ch6 §6.4.7; 14 admissible alternatives, tau_alpha_rhs_family)". No file by that name exists in HEAD, and the chapter's link `review_checks_2026-10-02/alpha_single_rhs_family_audit.md` is not in HEAD either: record this as a dangling reference and do not guess its contents.
- `chapter6_evaluation.md` at the repo root (the review session's own evaluation) and `checks/ch6_checks.py`, which rebuilds B₂(167), the resolvent R₁₆₇(β) = Tr[B(βI − B)⁻¹], the matrix A (det −768) and the fixed point β* = 137 + R₁₆₇(β*) + δ.
- `thesis_final/review_checks_2026-10-18/null_model_harness/harness.py` and `findings.md`: the vocabulary dictionary (243 entries) is extracted there from `07_mass_spectrum/sage/13_rhs_reconstruction.sage` §7, and the harness's levels (exact vocab / atom / two-term / three-term) are the naming rule already used for masses.

## 3. Stage 1 — declare, then hash, before computing any α

Write `thesis_final/review_checks_2026-10-18/alpha_rhs_candidates.json` containing, and print its SHA-256 into the report before Stage 2:

1. **The fixed part.** The matrix A exactly as the chapter and `ch6_checks.py` define it; the three named margins fixed at their named values; the fixed-point equation with the base-240 digit map, exactly as implemented in `ch6_checks.py` (cite the function).
2. **The admissible family F.** Every right-hand side obtained by replacing each of the six unnamed entries (R₁, R₂, R₃, C₀, g′(1), g′(−1)) by a value nameable in the framework vocabulary at the harness's level ≤ 2 (exact vocabulary entry, atom, or two-term combination of atoms with +, −, ×, ÷), subject to the chapter's own constraints: integer rhs, |entry| ≤ 1000, and the digits c = A⁻¹·rhs integral and balanced in base 240 (|cₖ| ≤ 120). State the atom list and the vocabulary source by path and hash. If F exceeds 10⁷ members, declare a deterministic subsampling rule (seeded) and the seed, and say so.
3. **The comparison targets**, each verified from its primary source by reading the relevant page in full, with the σ as published: CODATA 2018 137.035999084(21); CODATA 2022 137.035999177(21); Parker et al., Science 360 (2018) 191, Cs recoil; Morel et al., Nature 588 (2020) 61, Rb recoil; Fan et al., Phys. Rev. Lett. 130 (2023) 071801, electron g−2 with the QED series. Quote each value and uncertainty with the sentence it comes from.
4. **The pass rule, fixed now.** Let K(t) be the number of members of F whose fixed point β* lies within ±2.1×10⁻⁸ (one 2018 σ) of target t.
   - "α is predicted by the rule" PASSES only if K(CODATA 2018) = 1 and that member is the thesis's own right-hand side.
   - Otherwise the result is "α⁻¹ is calibrated, not predicted under this rule", and the report gives K(t) for all five targets and the thesis member's pull against each.
   - Separately, and regardless of the above: the standing pulls of the thesis's fixed value 137.03599908399999785 against the five targets, as the live test that runs on its own as measurements improve.
5. **A negative control**, declared now: run the same count with the three named margins also freed to the vocabulary (family F′). If K′(t) is large for every t, the vocabulary rule has no discriminating power and the count must be reported as such.

## 4. Stage 2 — compute

Pure Python with `Decimal` or `Fraction` (independent of the author's Sage receipts), plus a Sage cross-check of B₂(167) and R₁₆₇ only. Use `research_tools/env.sh` for the environment; BootLoops' `lockpick`/`pslq_gate` is NOT the tool for this stage because the entries are integers (an integer relation among integers is vacuous); if you use `pslq_gate` at all, use it only on the real residual δ = β* − 137 − R₁₆₇(β*) against a declared transcendental basket, as a separate labelled experiment with its own declared pool, and report its verdict taxonomy verbatim.

Reproducibility: every number in the report comes from a script under `checks/` named `alpha_rhs_*`, with its output saved beside it; typed tables are diffed by script against the source files.

## 5. Report

`thesis_final/review_checks_2026-10-18/alpha_rhs_test.md`: the declaration hash; the family size; K(t) and K′(t) for the five targets; the PASS/FAIL under §3.4; the standing pulls table; the corpus search terms and outcome; the sources read, saying for each whether in full; tier marks on every claim; a "not done" section. Do not edit the chapter, the thread, or THE_PICTURE.

## 6. Files this session may create or change

`thesis_final/review_checks_2026-10-18/alpha_rhs_candidates.json`, `thesis_final/review_checks_2026-10-18/alpha_rhs_test.md`, `checks/alpha_rhs_*`. Nothing else. No commits.

## 7. Stop rule

When the report is written and its scripts reproduce every number, stop and report. Do not extend the test to other constants, do not re-tier the chapter, do not propose fixes.
