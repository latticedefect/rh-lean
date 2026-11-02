# band_hM — proposal (NOT registered before the run)

**Honest status.** These two scripts were run during intake on 2026-11-02 (the intake commit 7231fb1f, 12:45 EST,
`intake/raw/plans_2026-11-02/band_hM/`) by the agent that wrote `BandHM.lean`, before this receipt folder was filed
(unit 28, branch `node/unit28-band-enclosure`, 2026-11-02 evening). No proposal block was written before the run, so no
prediction was registered and no verdict rule was fixed in advance; the questions below are reconstructed from the scripts'
own docstrings and from the closing section of `BandHM.lean`, and the numbers were then reproduced here (see RUN.md) with
the scripts unchanged. A reader should treat the verdict as a measurement, not as the outcome of a registered test.

## Object
The band base's third hypothesis `hM` (`BandKernel.stability_band_299`; `RH.BandHM.HM`): the 45×45 pencil
`lam · G ≤ M` at `(x₀, T₀, a₀) = (2.99, 45, log 2.99 / 2)`, `lam = 2437/10¹¹`, with
`M_jk = 2 M0_j M0_k + μ G_jk + (1/π) ∫₀^T ĉ_j ĉ_k (m − μ) dτ`, `m − μ = (k(τ) − k(45)) + 2S(1 − cos(τ log 2))`,
`S = log 2/√2`, `k(τ) = Re ψ(¼ + iτ/2) − log π`.

## Questions (reconstructed from the docstrings)
1. (`hM_margin.py`) How much slack does `lam` leave under `λ_min` of the normalised pencil (an independent reproduction of
   the 2026-10-30 `band_sweep` receipt, `λ_min(T=45, J=45) = 2.487e−8`)?
2. What accuracy must an enclosure of the entries / of a function-level minorant of `m − μ` have; how accurate must
   `a = log 2.99/2` be?
3. Does an exact rational `LDLᵀ` witness of `M̃ − lam·I` exist when the entries are rounded to `10⁻ᵈ`, and from which `d`?
4. (`monomial_gram.py`) How ill-conditioned is the monomial Gram matrix (the basis of `HM`), i.e. must the witness be built
   in an orthogonal basis?

## Not predicted (nothing was registered)
No hypothesis, refuting outcome or convergence criterion was written down before the run.
