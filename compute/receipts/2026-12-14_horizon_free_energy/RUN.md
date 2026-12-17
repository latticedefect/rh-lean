# horizon_free_energy — 2026-12-14

Tom, 2026-12-14: "put it all in the tree" (the black hole's off-shell free energy, the thesis's horizon variable, the
Wilson fermion as the horizon equation, the AdS radii as the reciprocals of the Kerr/CFT Frobenius pair, and the
five-dimensional two-spin Myers–Perry hole as a Hecke-type quadratic).

The Lean is `Vendor/Whole/Dec14/HorizonFreeEnergy/HorizonFreeEnergy.lean` (`RH.HorizonFreeEnergy`). This run checks its
statements numerically (mpmath at 40 digits) and exactly (Sage over QQ), and checks the thesis's horizon-variable table
(Chapter 6 §6.1.3, lines 283–289) and the size-15 determinant identity of line 296 on the Brandt matrix `B_2(167)`.
Earlier runs: the readers' `intake/raw/plans_2026-12-14/thesis_dig/scratch/blackholes/checks.py` §2, §4 and `checks2.py` (symbolic, Sage), not receipts;
`2026-12-14_hecke_angle_law` (a different question).

## Proposal (written before the run)
- QUESTION: Do the statements of `RH.HorizonFreeEnergy` hold numerically on a grid of `d` (including non-integer `d`),
  `ρ`, `λ`, on random rational matrices, on Kerr holes `(λ/4, √q/2)` and on Myers–Perry parameters `(μ, a, b)`? Do the
  thesis's table rows for the photon, `α⁻¹`, muon, tau and the electron anchor (Ch 6 l.283–289) follow from the horizon
  equation `1 − xt + 2t² = 0`, and does `det(I − uB) = det(I − tB + 2t²)/(1 + 2t²)^15` (l.296) hold on Sage's Brandt
  matrix `B_2(167)`, with its Perron value `3 = q + 1` and critical hopping `κ_c = 1/3`?
- HYPOTHESIS: every identity holds to 1e−30 (mpmath) or exactly (QQ); the table entries agree with the horizon equation
  to the digits printed in the thesis; `B_2(167)` has size 15, row sums 3, and the determinant identity is exact.
- REFUTES: any identity off by more than 1e−30 (mpmath) or not exact (QQ); any table entry that disagrees in a printed
  digit; `B_2(167)` not of size 15 or Perron value not 3. Stop (a Lean statement contradicted): the same, for any check
  tagged with a Lean name.
- NODES: (none)

## Run
- command: `sage -python compute/sage/horizon_free_energy/horizon_free_energy.py > compute/receipts/2026-12-14_horizon_free_energy/log.txt`
- python: Sage's Python 3.14.3 with mpmath 1.4.1 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: 9502b157b25fc17d29e6eb58664601e20cdc609f (script, Lean module and this file uncommitted at the run)
- parameters: mpmath at 40 digits, tolerance 1e−30; `d ∈ {2.5, 3, 4, 5, 7.3, 10}`, `ρ ∈ {0.1, 0.5, 1/√q, 1, 2.7}`,
  `λ ∈ {0.3, 2√q, q + 1, 5.1}`; derivatives by `mp.diff`; monotonicity on the grid `ρ = k/50`, `k = 1..250`; exact
  checks over QQ at `d ∈ {4, 3, 6, 5/2}` on random integer matrices of size 3 and 5 (seed 20261214) and on Sage's
  `BrandtModule(167).hecke_matrix(2)`; Myers–Perry on 4000 random rational `(μ, a, b)` with `a, b ∈ ¼ℤ ∩ [−3, 3]` and
  `μ` within `±3/8` of `(|a| + |b|)²` (a third exactly at it), roots over `AA`
- wall time: 2.6 s (7.3 s with Sage start-up)
- log: log.txt. The script was run twice. In the first run section 4 skipped `λ = 2√q` whenever the float `λ² < 4q` by
  rounding (all `d` but 3), so the Ramanujan edge was tested on the Kerr side only at `d = 3`. The filter was loosened to
  `λ² < 4q(1 − 1e−30)` and the Kerr `D` clamped at 0 as `Real.sqrt` does (both marked in the script); the second run is
  the log here. Every other line is identical between the two runs; both had 0 failures.
