# α RHS test: hand-over (2026-10-18)

Verdict: FAIL under the brief's §3.4 rule. α⁻¹ is calibrated, not predicted under this rule.

- Report: thesis_final/review_checks_2026-10-18/alpha_rhs_test.md
- Declaration: thesis_final/review_checks_2026-10-18/alpha_rhs_candidates.json, SHA-256 f988a5332858b7418105e0f3e05417d5fadf4ff37e0ffb115c061642e37dd99e. Written 10:42:21 EDT, before any family member's δ or β* was computed.
- Scripts and outputs: checks/alpha_rhs_{corpus_search.py, declare.py, test.py, sage_crosscheck.sage, typed_diff.py}, with their _out files beside them. Stage 2 re-run reproduces identically; typed diffs 58 OK, 0 mismatches. Nothing committed.

Key numbers [C]:
- Family F (six unnamed entries in V = harness level ≤ 2 with |x| ≤ 1000, |c_k| ≤ 120): |F| ≈ 5.63×10¹⁰ (sampled). |V| = 886 of 2,001; V ⊇ [−176, 176].
- K(t), window ±2.1×10⁻⁸ (exact enumeration):
  - CODATA 2018: 4,203, thesis member among them
  - CODATA 2022: 7,466
  - Parker Cs: 3,229
  - Morel Rb: 1,209
  - Fan aₑ: 9,816
- K′ (named margins freed too): 4.8–5.1×10¹⁰ for every target.
- Nearest other member to the 2018 central value: the thesis vector with c₆ = 120, at 3.4×10⁻¹⁴.
- Pulls of β*_thesis, each target's own σ:
  - CODATA 2018: −1.0×10⁻⁷
  - CODATA 2022: −4.43
  - Parker: +1.41
  - Morel: −11.09
  - Fan: −5.47
- Corpus: 2,819 lean_rh_final blobs could not be read. The promisor remote returns "Repository not found", and sparse-checkout add fails at the same fetch; git rolled it back and the checkout is unchanged. The absence claim covers Framework (incl. Vendored/SpherePacking), 3 ClassicalRH files, and all file names.
