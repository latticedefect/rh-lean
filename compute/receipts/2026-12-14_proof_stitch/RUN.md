# proof_stitch — 2026-12-14

Tom: "can you explore way to stitch the two togethr e.g. a stuhuka and links my new physics thesis". The two are OpenAI's
ERH proof (the port at `Ports/OpenaiErh`) and Alpöge's GRH proof (grh-compact, the port at `Ports/GrhCompact`), both whole
in the tree. The Lean stitch is `Vendor/Whole/Dec14/ProofStitch/ProofStitch.lean`. This run tests the p-adic side of one
meeting point. OpenAI's tags carry Dwork's root `π` (`π^{p−1} = −p`, their `LocalData.pi`, the splitting function
`θ(X) = exp(π(X − X^p))`). Alpöge's Weil representation carries Gauss sums of an additive character `ψ` (grh-compact
`Lib.Weil.GaussSum`, `Lib.Weil.Construction.GaussSumSign`). The Gross–Koblitz formula says the two are one object.

**The objects.**
- In `L = ℚ_p(π)`, `π^{p−1} = −p`, let `ζ = θ(1) = Σ_k λ_k`, where `λ_k = π^k e_k/k!` are OpenAI's Dwork coefficients.
  The `e_k` come from the recursion of `tag_pressure`: `e_{k+1} = e_k + k(k−1)⋯(k−p+2) e_{k−p+1}`.
- `ω` is the Teichmüller character of `F_p^×`.
- `G_a = Σ_{x ∈ F_p^×} ω(x)^{−a} ζ^x` is the Gauss sum of `ω^{−a}` with the additive character `x ↦ ζ^x`.
- `Γ_p` is Morita's p-adic gamma function.

Earlier runs of the idea: none. `compute/INDEX.md` and `LIVE_PROOF.md` were searched for Gauss sum, Gross–Koblitz,
Stickelberger, Weil index and Teichmüller. The only hits are `gross_waldspurger` (2026-10-26), which is a different Gross.
`tag_pressure` and `tensor_physics` (2026-12-14) computed the Dwork coefficients and `π ∈ ℚ_p(ζ_p)`, but not `θ(1)` and no
Gauss sum.

## Proposal (written before the run)
- QUESTION:
  - (1) For `p ∈ {3, 5, 7, 11, 13}`: is OpenAI's tag value `ζ = θ(1)` a primitive `p`-th root of unity with
    `ζ ≡ 1 + π mod π²`?
  - (2) Does every Gauss sum `G_a` (`1 ≤ a ≤ p − 2`) equal `−π^a Γ_p(a/(p−1))` (Gross–Koblitz with OpenAI's `π`)?
    Is its valuation `v_p(G_a) = a/(p−1)` (Stickelberger), so that the quadratic character `a = (p−1)/2` sits at `½`?
    Is `Γ_p(½)² = (−1)^{(p+1)/2}`?
  - (3) Archimedean side, `ψ(x) = e^{2πix/p}`, `p ≤ 1000`: is `g(Legendre)/√p` equal to `1` for `p ≡ 1 mod 4` and to `i`
    for `p ≡ 3 mod 4` (the sign grh-compact's `eq_one_of_orbits` fixes)? Is `|g(χ)|² = p` for every nontrivial `χ` mod
    `p`, `p ≤ 60`? The second is what `RH.ProofStitch.norm_gaussSum_sq` proves; the run checks it numerically.
- HYPOTHESIS:
  - (1) yes at every `p`.
  - (2) `G_a + π^a Γ_p(a/(p−1)) = 0` to the working precision at every `(p, a)`; `v_p(G_a) = a/(p−1)` exactly;
    `Γ_p(½)² = (−1)^{(p+1)/2}`. The meaning: the valuations of Alpöge's Gauss sums are the multiples `a/(p−1)` of OpenAI's
    tag unit `v(π) = 1/(p−1)`, and the quadratic Gauss sum (the Weil index's) has p-adic valuation `½` as well as absolute
    value `√p`.
  - (3) yes at every `p`, with residual below `1e−9`.
- REFUTES:
  - (1) `θ(1)^p ≠ 1`, or `θ(1) = 1`. Either breaks the tag's identification with an additive character, and stops the
    p-adic stitch.
  - (2) any `(p, a)` with a nonzero difference beyond precision, under both sign conventions (`ω^{−a}` and `ω^{a}`). The
    convention that fits is recorded.
  - (3) any sign or norm off.
- NODES: (none)

## Run
- command: `sage compute/sage/proof_stitch/proof_stitch.sage > compute/receipts/2026-12-14_proof_stitch/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `11c9985f7d19114d2c66aa2842defe3c366cda98`
- wall time 3.7 s; peak resident memory 0.29 GB
- parameters: (1)–(2) `p ∈ {3, 5, 7, 11, 13}`, `ℚ_p` precision `p^{32}`, `θ(1)` summed to `k ≤ ⌈24p²/(p−1)⌉ + p`;
  (3) `ψ(x) = e^{2πix/p}` in double precision, Legendre for `3 ≤ p ≤ 1000`, every nontrivial `χ` for `3 ≤ p ≤ 60`
- log: `log.txt`.
- Three runs, all with the same proposal and the same numbers:
  - Run 1's summary column `all GK differences at cap` compared each difference with the ring's precision cap. The right
    comparison is with the accuracy of the truncated `θ(1)`, which is `⌊(p−1)·(K+1)(p−1)/p²⌋` in `v_π` (the tail bound).
    The column was changed to that.
  - Run 2 stopped at `p = 3`, which has no non-quadratic `a`, on an empty `max`.
  - Run 3 is the log kept.
