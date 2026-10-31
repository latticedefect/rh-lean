# ground_state — RESULTS

VERDICT: POS — the band pencil's ground state carries the zeros of ζ. At `x₀ = 2.99` (`T = 45`, `J = 20, 30, 45`,
identical) the Fourier transform `ĝ` of the eigenvector for `λ_min = 2.487e−8` has real zeros
`14.134747, 21.024316, 25.032050, 30.737659, 33.914910, …` against `γ = 14.134725, 21.022040, 25.010858, 30.424876,
32.935062`: distances `2.2e−5, 2.3e−3, 2.1e−2, 0.31, 0.98`. The match to γ₁ improves `3.9 (x₀ = 1.5) → 0.17 (1.99) →
2.2e−5 (2.99)` (P1 POS). Control: the second eigenvector (`λ = 1.1e−3`) misses γ₁ by `0.011`, 500× worse (P2 POS).

## Reading
* Mechanism (the explicit formula): for an even window `g`, Weil's form is `W(g) = Σ_ρ ĝ(γ_ρ)²` summed over the zeros
  `ρ = 1/2 + iγ_ρ` (with the off-line zeros entering in conjugate pairs that need not be ≥ 0). Minimising `W` on the window
  space with `‖g‖ = 1` forces `ĝ ≈ 0` at the zeros the window can resolve, so the ground state's transform vanishes
  there, and `λ_min ≈ Σ ĝ(γ)²` is tiny. The pencil computed independently from `archKernel` and the comb (no zeros
  used) reproduces γ₁ to 5 digits: it is Weil's form exactly, and its near-null vector is the zeros' fingerprint.
* This is the Connes–Consani–Moscovici observation (prolate wave operators, the Weil form on `[λ^{−1}, λ]`), reproduced
  in the thesis's band machinery; the even-Legendre/spherical-Bessel basis is the prolate limit.
* What it does and does not give: a concrete operator family (the window forms, positive at every level checked) whose
  ground states locate the zeros — the object the sealed HSP door asks for, approached from below. It does not prove
  positivity at all levels: by the same formula, a zero off the line would appear as `λ_min(x) < 0` at a large enough
  window; RH ⟺ `λ_min(x) ≥ 0` for every `x`. The wall is the same; the new handle is that it is now a single
  eigenvalue per level, computed from ψ and the primes alone.
