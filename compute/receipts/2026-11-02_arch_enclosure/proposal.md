# arch_enclosure — proposal (NOT registered before the run)

**Honest status.** The five scripts were run during intake on 2026-11-02 (the intake commit 63c5216e, 13:59 EST,
`intake/raw/plans_2026-11-02/arch_enclosure/`) by the agent that wrote `ArchEnclosure.lean`, before this receipt folder was
filed (unit 28, branch `node/unit28-band-enclosure`). No proposal block was written before the run, so no prediction was
registered; the questions are reconstructed from the scripts' docstrings. The Lean statements in `ArchEnclosure.lean`
(sealed as unit 28) are the authority; these numbers are the sanity check the author made on the way and the data behind
the `12`-decimal table that `Exact.table_check` verifies in the kernel.

## Object
`k(τ) = Re ψ(¼ + iτ/2) − log π`; `A_n = n + ¼`, `v = (τ/2)²`, `u = (45/2)²`; `k(45) − k(τ) = Σ_{n≥0} e_n`,
`e_n = A_n/(A_n²+v) − A_n/(A_n²+u) ≥ 0` on `0 ≤ τ ≤ 45`; the head `Σ_{n<N} e_n` is exact and the tail `Σ_{n≥N} e_n` is
enclosed by `[tailLo, tailHi]` (Gosper-telescoped comparison family `ρ_m`).

## Questions (reconstructed from the docstrings)
1. (`tail_check.py`) Does the closed-form tail enclosure contain a high-precision reference value of `k(45) − k(τ) − head_N`
   for `N = 100 … 2000`, and what is its width?
2. (`rho_poly.py`) Are the eight polynomial positivity statements behind `ρ₁−ρ₂ ≤ A⁻³ ≤ ρ₁−ρ₂+5ρ₃`, `ρ₂−5ρ₃ ≤ A⁻⁵ ≤ ρ₂`,
   `ρ₃−14ρ₄ ≤ A⁻⁷ ≤ ρ₃`, `A⁻⁹ ≤ ρ₄` all closed by non-negative shifted coefficients (`s = A − 5 ≥ 0`)?
3. (`node_table.py`) What are the exact rational values of `lowerK`, `upperK` (`N = 1000`) at `τ = 0, 1, …, 45`, and do they
   enclose the double-precision reference?
4. (`gen_table.py`) The 12-decimal floor/ceil table `loTab`, `hiTab` (Lean list literals, `Exact.table_check`).
5. (`piece_budget.py`) How many Taylor pieces would a polynomial minorant of `m − μ` need, for the tolerances `3.2×10⁻¹¹` and
   `5.0×10⁻¹⁰` (the `band_hM` targets), as a function of the degree?

## Not predicted (nothing was registered)
No hypothesis, refuting outcome or convergence criterion was written down before the run.
