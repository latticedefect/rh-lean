# odd_prime_two_cert — run

- QUESTION: is there a dual certificate G(τ) = τ²(k(τ) − √2 log 2 cos(τ log 2) − λ) + Σ (d_j + e_j τ²) cos(τ s_j) ≥ 0 (s_j > log(11/5)) proving that the prime 2 alone keeps the odd sector of the Weil form (without its pole term) positive at level 11/5, where the archimedean part alone is negative?
- NODES: none (context: sealed `RH.Thesis.LevyEnergy.autocorr_eq_spectral_real`, `RH.Hammer.WeilCohnElkies.spectral_cossum_far`, `RH.Thesis.CC.cosTransform_Q`; Lean target `intake/raw/plans_2026-11-12/odd_prime_two/`)

## Proposal
Registered in `proposal.md` (commit 53bb4d09) before any computation; script `compute/sage/odd_prime_two/odd_prime_two_cert.py` committed
before its run.

**Two runs.** Run 1 (kept in `data/run1/`): the LP grid found `λ = 0.01464 > 0` and the sparse rational certificate passed the fine grid,
but control C2 failed (Plancherel off by 104%, the reduction off by a factor 17): the control's `scipy.integrate.quad` calls used the
default absolute tolerance `1.5·10⁻⁸`, the size of the explicit window's values (`∫ g² ≈ 10⁻⁸`). Fixed in the control only (`epsabs = 0`,
`epsrel = 10⁻¹²…10⁻¹³`), committed before run 2; the LP part, hypotheses and thresholds are unchanged, and run 2 reproduces run 1's LP
results exactly.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1 HiGHS, mpmath 1.4.1; macOS-26.5.1-arm64). Single process.

## Commands (repository root; R = this folder)
    sage -python compute/sage/odd_prime_two/odd_prime_two_cert.py R

## Files
`data/search.json` (every LP of the grid), `data/certificate.json` (the sparse rational certificate: 29 frequencies `s_j = log(11/5) + 0.1 j`
rounded to 6 decimals, `d`, `e`, `λ`), `data/run.log`, `data/run1/` (run 1); `RESULTS.md`.

Wall clock (EST): run 1 Thu Nov 12 20:54 (18 s); run 2 Thu Nov 12 20:56 (21 s).
