# tensor_physics — 2026-12-14

Tom: "how does my physics work tie to this now"; "can you write this up and test it please". The reading is in
`intake/raw/plans_2026-12-14/tensor_physics/NOTES.md`. The identities are proved in Lean
(`Vendor/Whole/Dec14/TensorPhysics/TensorPhysics.lean`, `RH.TensorPhysics`, 15 theorems on the standard axioms). This run
tests the two ties that are statements about numbers.

Earlier runs of the idea: `2026-12-14_tensor_watch` (the per-output ledger; `(tensor loss/count)·√X` between 1.4 and 3.6
for `X = 50 … 10⁸` at one dilation `s = 1`). No earlier run on Dwork's root or on the band across dilations (searched
`compute/INDEX.md` for Dwork, cyclotomic, dilation, band, boost).

## Proposal (written before the run)
- QUESTION: (a) Does Dwork's root `π` (`π^{p−1} = −p`, OpenAI's `LocalData.pi`) lie in `ℚ_p(ζ_p)`, the field of the split torus `𝔽_p^×`, for every prime `p ≤ 31` (Hensel test: `u = −p/(ζ − 1)^{p−1}` is `≡ 1` mod `(1 − ζ)`), and is `ℚ(π)` isomorphic to `ℚ(ζ_p)` globally? (b) Across one whole period of the boost, dilations `s = 3^{j/200}`, `j = 0 … 199`, does the band `(X/s, 3X/s]` carry `log 3 = 2η` up to `(X/s)^{−1/2}` at the true primes, for `X = 10⁴ … 10⁷`?
- HYPOTHESIS: (a) `u ≡ 1 mod (1 − ζ)` for every `p ≤ 31`, so `π ∈ ℚ_p(ζ_p)`; globally `ℚ(π) ≅ ℚ(ζ_p)` only at `p = 2, 3`. (b) `√(X/s)·(S − log 3)` stays bounded over the whole period, of size `O(1)` to `O(log² X)`, with no growth from `X = 10⁴` to `10⁷`.
- REFUTES: (a) any `p ≤ 31` with `u ≢ 1` (Dwork's root would not be in the cyclotomic completion); (b) `max_s |√(X/s)(S − log 3)|` growing by more than a factor 3 per decade of `X` (a power excess of the band over its boost).
- NODES: (none)

## Run
- command: `sage compute/sage/tensor_physics/tensor_physics.sage > compute/receipts/2026-12-14_tensor_physics/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `ab50d534d82691821b9f700dfbe8b705d814ebb7`
- wall time 5.6 s; peak resident memory 0.45 GB
- parameters: primes `p ≤ 31` for (a); `X = 10⁴, 10⁵, 10⁶, 10⁷`, 200 dilations per period for (b)
- log: `log.txt`. Two column headers in the log are Sage's preparser rewriting text inside f-string braces:
  `v(u-_sage_const_1 )` reads `v(u-1)` and `log**_sage_const_2  X` reads `log² X`. The numbers are unaffected.
