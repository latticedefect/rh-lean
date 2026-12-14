# tree_trapping — 2026-12-14

Tom, 2026-12-14: "Yes, build them" (the trapping threshold of a point defect on the `(q + 1)`-regular tree, put in the
tree on the rapidity of `RH.BoostRotation`).

The Lean is `Vendor/Whole/Dec14/TreeTrapping/TreeTrapping.lean` (`RH.TreeTrapping`). This run checks its statements
numerically against the truncated radial operator. Earlier runs of the idea, not receipts: two readers' scripts on
2026-12-14 (`fs/B/chk3.py`, top eigenvalue of the depth-400 radial Jacobi matrix at q = 2, 3, 5 for V = 0.9, 1.1 Vc,
2 sinh 2η, 3; `fs/C/check2.py`, depth 4000 at V/Vc = 0.9, 1.1, 1.5), and the thesis's receipts 057 and 59
(`ch13_engagements/59_tree_trapping_threshold_is_critical_line_at_q2.sage`, cited in thesis Ch 4 §4.6.3). Those compared
the threshold only; none compared the bound-state energy formula, the lower band or the Green function.

## Proposal (written before the run)
- QUESTION: On the radial sector of the `(q + 1)`-regular tree with a defect `V` at the root, truncated at depth `n`
  and written in the Jacobi form of `jacobi_eqs` (`V` at the root, `√(q + 1)` then `√q` off the diagonal), for
  q = 1, 2, 3, 5, 7 and V a range of multiples of the threshold `(q − 1)/√q`, does the top eigenvalue converge to the
  Lean energy `E(V) = 2√q cosh(arsinh(V/2) − η)` (`bound_state_energy`) when `V > (q − 1)/√q`, and to the band edge
  `2√q` when `V ≤ (q − 1)/√q` (`bound_state_iff`)? Below the band, does the bottom eigenvalue at `−V` follow
  `bound_state_energy_below`? Does the root value of the free resolvent `(E − J₀)⁻¹₀₀` equal `rootGreen = 1/(2 sinh(η + ξ))`
  (`green_unique`), tend to `√q/(q − 1)` at the band edge (`rootGreen_zero`), and give `V G(E) = 1` at the bound
  state (`bound_state_iff_green`)?
- HYPOTHESIS: yes to all: above threshold `|top − E(V)| < 1e−9` at n = 4000; at or below threshold `top − 2√q` is
  positive, below 1e−4 at n = 4000 and decreasing in n; the resolvent agrees with `rootGreen` to 1e−9.
- REFUTES: any above-threshold (q, V) with `|top − E(V)| > 1e−8` at n = 4000; any (q, V ≤ threshold) with
  `top − 2√q > 1e−3` at n = 4000, or not decreasing from n = 1000 to 2000 to 4000; any resolvent mismatch > 1e−8.
  Stop (a Lean statement contradicted): any of the closed forms (`threshold_eq`, `root_identity`, `root_value`,
  `energy_eq_exp`, `two_sinh_two_rapidity`, `rootGreen_zero`, the residuals of `RootEq`, `BulkEq`, `jacobi_eqs` on the
  Lean bound state) off by more than 1e−30 at 50 digits.
- NODES: (none)

## Run
- command: `sage -python compute/sage/tree_trapping/tree_trapping.py > compute/receipts/2026-12-14_tree_trapping/log.txt`
- python: Sage's Python 3.14.3 with mpmath 1.4.1, numpy 2.4.4, scipy 1.17.1
- machine: Darwin arm64
- repo commit: 71835e58f597a7168d4f9256bfff887d9d308e3c (script, Lean module and this file uncommitted at the run)
- parameters: closed forms in mpmath at 50 digits, q ∈ {1, 2, 3, 5, 7, 2.5}, ξ ∈ {0.01, 0.3, 1.7}, residuals for r < 60;
  spectra in double precision by `scipy.linalg.eigvalsh_tridiagonal` (top or bottom eigenvalue only) at depths
  n = 1000, 2000, 4000; V/Vc ∈ {0.5, 0.9, 1.0, 1.05, 1.2, 1.5, 2, 3}, the vacuum `V = (q² − 1)/q` and the old note's
  `1.5/√q`; at q = 1 (the line, Vc = 0) V ∈ {0.05, 0.1, 0.5, 1, 2}; the resolvent by `scipy.linalg.solve_banded` at
  n = 4000, ξ ∈ {1, 0.2, 0.05, 0.01}
- wall time: 0.1 s (1.4 s with Python start-up)
- log: log.txt. One run; nothing added after it.
