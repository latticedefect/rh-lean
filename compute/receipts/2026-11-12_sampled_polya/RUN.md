# sampled_polya — run

- QUESTION: is the sampled Pólya kernel Q(z) = Σ_k Φ(σ(k − N/2)) z^k (Φ = RH.Thesis.Polya.Phi, window L = σN/2) a Lee–Yang polynomial (all roots on the unit circle), at the windows where its centred approximant is close to Ξ/Ξ(0), and is it, where it is on the circle and N ≤ 14, the diagonal partition function of a ferromagnet (the inverse fit)?
- NODES: RH_ConnectRuelle_rh_of_leeYang_ising_diagonal, RH_ConnectRuelle_rh_of_xiIsLeeYangLimit (context only; no statement edited)

## Proposal
Registered in `proposal.md` (commit 81a20398) before any computation. Script `compute/sage/sampled_polya/sampled_polya.py` committed
in cc3e633b before its run. Smoke test after the registration and before that commit, off the registered grid only: `(L, N) = (0.4, 10)`
(on the circle; the inverse fit at `(0.4, 8)` solved), `(1.1, 70)` (54 of 70 roots found on the circle), `(0.9, 40)` (32 of 40), and the
controls stage (`.lake/sampled/`, not kept). Nothing in the proposal or the script changed after it except a type fix in the
controls stage (C1 passed strings to `phi_series`), made before the commit.

## Environment
`sage -python` (Python 3.14.3, numpy 2.4.4, scipy 1.17.1, mpmath 1.4.1; macOS-26.5.1-arm64). 4 worker processes,
`OPENBLAS_NUM_THREADS = OMP_NUM_THREADS = VECLIB_MAXIMUM_THREADS = 1`.

## Commands (repository root; R = this folder; S = the script)
    sage -python S controls R/data/controls.json
    sage -python S roots R/data/roots.jsonl
    sage -python S fit R/data/roots.jsonl R/data/fit.jsonl
    sage -python S analyze R/data/roots.jsonl R/data/fit.jsonl R/data/controls.json R

## Files
`data/roots.jsonl` (120 rows, one per `(L, N)`: `σ`, the necessary conditions, `n_c` (and `n_c` at `160N` points for `N > 64`), for
`N ≤ 64` every root of `R` with `|log|z||` and angle, the real zeros of `W` below `γ₅ + 10`, the zero error, `E`), `data/fit.jsonl` (6
rows: the inverse fits with the best `J`), `data/controls.json`, `data/analysis.json`, `data/run.log`; `RESULTS.md` written by the
analyze stage (the closing summary added by hand after it).

Wall clock (EST): Thu Nov 12 21:20:07 – 21:21:46 (the slowest grid point, `N = 256`, 21.5 s).
