# tensor_watch — 2026-12-14

Tom: "have we dug into that code and watched what happens"; "Yes, run it". Brief (from the session that started this one):
watch OpenAI's ERH tensor at work on a small case beside the one-integer LevelZ, and see where LevelZ's linear loss goes.
`SPEC.md` (this folder) says what their tensor is, with Lean names and paper lines, and what of it computes at small size.

Earlier runs of the idea (searched `compute/INDEX.md`, `LIVE_PROOF.md` §8, `dag/STATE.md`, `intake/raw/plans_2026-11-21/level_z/`,
`intake/raw/plans_2026-12-12/openai_erh/`): no receipt. Quick tests only, in `level_z/scratch/` (`vandermonde.py`,
`weighted_vandermonde.py`, `min_shape.py`, `gaussian_vandermonde.py`, `profile_lp*.py`): integer and Gaussian Vandermondes
reach linear excess (best `0.0083 x`, `0.047 x`). Lean: `RH.OpenAIERH.Tensor` `OneSitePrice`, `ManySitePrice`,
`ManySiteLevelZ` (`Vendor/Whole/Dec12/OpenaiErh/`); `openai_erh/NOTES.md` § "LevelZ inside the tensor geometry": "That it
removes LevelZ's linear loss is not established."

## Proposal (written before the run)
- QUESTION: At LevelZ's windows (x = 50 … 20000), where does the one-integer auxiliary's linear loss sit, and what in OpenAI's ERH comparison replaces it, measured on the pieces that compute exactly: (A) Tom's flat and sin-weighted Vandermonde `Z` with its excess split by the size of the modulus; (B) the same Vandermonde as their two-leg tensor (each prime's price `B_p` from the Smith form, the real-place size, the product-formula total); (C) at the band primes `p ∈ (x, 3x]`, the integer's column multiplicity `⌊j/p⌋` against the tag's Dwork valuation `≥ j(p−1)/p²`; (D) the digit gain (exact label ranks over ℚ and `𝔽_q`); (E) the per-output ledger `m·S` against `(m + A) log q` at real primes, beside the integer in the same band?
- HYPOTHESIS: (A) `E/(m x)` settles (≈ 0.077 flat, ≈ 0.009 sin) and more than half of the rounding part of `E` comes from moduli `q > x/4`; (B) the matrix product formula holds and is much weaker than the integer's: its total `Σ_p (H − B_p)` is of order `N/log N` against a real size of order `N log N`, so the same Vandermonde priced as one tensor does not remove the loss; (C) in the band the integer captures a fraction of `1/p` that falls to 0 at the top of the band (`⌊j/p⌋ = 0` for `j < p`), while Dwork's coefficients have valuation `≥ j(p−1)/p²` at every power (`= j/(p−1)` for `j < p`); (D) gain `A log q` per output when the auxiliary residue is `c = Y₁ − B`, 0 when `c = Y₁`; the interpolation matrix of the exact values has rank `#values` over ℚ and `#(values mod q)` over `𝔽_q`; (E) the integer in the band has count `≈ log q` per unit degree against height `≥ log(qx)`, a loss growing like `log x` (like `m log q` at height `q^{m+A}`), while the tensor's per-output loss `A log q − m(S − log q)` stays `O(√log m)` and the ratio loss/count falls like `√log m/m`.
- REFUTES: (A) `E/(m x)` not settling, or less than half of the rounding part at `q > x/4`; (B) a product-formula total above the real size at any `N` (would contradict their Theorem r:input on matrices: a stop), or a total at least the integer's count; (C) any Dwork valuation below `j(p−1)/p²` (would contradict `LocalData.dwork_integral`: a stop); (D) a gain other than `A log q` or 0; (E) a tensor per-output loss growing linearly in `m`, or an integer loss per unit count that does not grow.
- NODES: (none)

## Run
- command: `sage compute/sage/tensor_watch/tensor_watch.sage > compute/receipts/2026-12-14_tensor_watch/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `496c24996564a20d7e3bccaedb9e34f4da908d54`
- wall time 10.8 s (6.6 s in the script after Sage's start); peak resident memory 2.48 GB
- parameters: LevelZ windows `N = 50, 100, 200, 500, 1000, 2000, 5000, 10000, 20000` (flat), sin weights `K0 = 1000` at
  `N = 500, 1000, 2000, 4000`; digit prime `q = 3`, band `(X, 3X]`, `X` = the same list and `10⁵, 10⁶, 10⁷, 10⁸`;
  `m` the largest power of 3 with `m² ≤ X`, `A = ⌊√log m⌋`; Dwork at `p ≤ 13`, `k ≤ 6p`, and at the band primes 53, 503, 5003;
  digit gain at `q = 2, 3`, `m ∈ {1, q}`, `A = 1, 2, 3`
- log: `log.txt`; spec of their tensor: `SPEC.md`; verdict and tables: `RESULTS.md`
