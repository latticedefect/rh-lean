# band_hM — 2026-11-02

## Proposal
- QUESTION: unit 28 (Tom, 2026-11-02: "I think we should move to importing and sealing"): for the band base's `hM` (the 45×45 pencil `lam·G ≤ M` at `x₀ = 2.99`, `T₀ = 45`, `lam = 2437/10¹¹`, `RH.BandHM.HM`), how much slack does `lam` leave under `λ_min` of the normalised pencil, what entry / minorant accuracy and what `a = log 2.99/2` accuracy does that require, does a rational `LDLᵀ` witness exist and at which rounding, and why must it be built in an orthogonal basis?
- HYPOTHESIS: none registered. The runs were made during intake on 2026-11-02 (intake commit 7231fb1f, band_hM/, 12:45 EST) before this receipt was filed; see proposal.md.
- NODES: RH_BandHM_hM_of_minorant (the constant `lam` of its statement; context for the numbers in the closing section of BandHM.lean), RH_BandHM_ldl_psd (context: the witness step)

## Run
- commands (from this folder's `scripts/`, outputs in `data/`):
  `/usr/bin/python3 -I hM_margin.py > ../data/hM_margin.out` and `/usr/bin/python3 -I monomial_gram.py > ../data/monomial_gram.out`
- python: `/usr/bin/python3` 3.9.6 (macOS system python), standard library only (math, cmath, fractions); double precision for the pencil, exact `Fraction` for the `LDLᵀ` pivots.
- machine: Darwin 25.5.0, arm64.
- repo commit at the re-run: 33a9031b50d706edaa6231cf7131eff95dad4a0d (main) + the unit-28 branch node/unit28-band-enclosure (uncommitted at the time of the run).
- original runs: during intake, 2026-11-02 ~12:45 EST; their outputs are kept in `data/intake_outputs/` (`hM_margin.out` with the `time` line of the original shell). The re-run here differs from them only in the elapsed-time lines (`[total 9.5s]` against `9.3s`; the original also pasted a `time` line) — `diff` clean otherwise; `monomial_gram.out` is byte-identical.
- wall time of the re-run: `hM_margin.py` 9.5 s, `monomial_gram.py` under 1 s.
- scripts, sha256: `hM_margin.py` 0e645095daf47f20b0e6848ef0b37778a0ce6f14cf500072c6716adb7ed9b146, `monomial_gram.py` 18b376dfa069058b492f64bb1035b7fdad3f5b43a531317b0fef6e18ffd06e80 (copied verbatim from `intake/raw/plans_2026-11-02/band_hM/`).

## Files
- `proposal.md` (written after the run; says so), `RESULTS.md`, `scripts/`, `data/hM_margin.out`, `data/monomial_gram.out`, `data/intake_outputs/`.
- No `Certificates/` file is fed by this run.
