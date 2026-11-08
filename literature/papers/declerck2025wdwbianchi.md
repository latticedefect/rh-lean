# declerck2025wdwbianchi — "Wheeler-DeWitt wavefunctions for 5d BKL dynamics, automorphic L-functions and complex primon gases" (De Clerck, Hartnoll, Yang, 2025)

PDF: `declerck2025wdwbianchi.pdf` (40 pages), arXiv:2507.08788v1 [hep-th], 11 Jul 2025 (JHEP 11 (2025) 160), sha256 `7d708769…eb24`,
fetched from `https://arxiv.org/pdf/2507.08788` on 2026-11-08 (Tom: "try looking at this", "I would take this paper a bit more
sersiouly"). Read in full, pp. 1–40. Nothing here is verified; the paper's claims are its own.

## What it claims
- The 5d (and 4d EMAD) BKL billiards are fundamental domains of the Bianchi groups `PSL(2, ℤ[ω])`, `PSL(2, ℤ[i])` (and index-2
  extensions) on `ℍ₃` (§§2–3); the Wheeler–DeWitt eigenfunctions are odd Maass cusp forms.
- Mellin in the dilatation direction and Fourier in the rotation angle give `L_n(1 + it)` on the critical axis, with
  `ξ_n(s) = (2/α)^s Γ(½(|n| + s − iε)) Γ(½(|n| + s + iε)) L_n(s)` and `ξ_{±n}(s) = ξ_{∓n}(2 − s)` (§4, (73)–(79), (91)).
- Hecke relations and the Euler product (93)/(97), local factor `1 − c_𝔭 e^{−in arg 𝔭}|𝔭|^{−s} + e^{−2in arg 𝔭}|𝔭|^{−2s}`, `c_𝔭 = 2cos θ_𝔭`
  (Ramanujan, numerically), written as a trace over charged oscillators per complex prime (101) (§5.2).
- §5.3: the "simplest complex primon gas" is the Dedekind ζ, `ζ_𝒪(s)/ζ(s/2) = n_u L(s/2, χ_𝒪)` (109), `χ_{ℤ[i]}(n) = sin(nπ/2)` (111).
- §5.5: averaging `log L_n` over the energy levels with the Kesten–McKay law (114) gives (115), a fermionic primon gas with
  degeneracy `(|𝔭|² − 1)/2`; (117)–(118) are heuristic.

## What was extracted and tested
- `intake/raw/plans_2026-11-08/dedekind_gaussian/` (`DedekindGaussian.lean`, 13 theorems, standard axioms): §5.3 as a second route beside
  `widen_core` (the `ℚ(i)` Weil form, the level-3 reduction, `k_χ − k = π sech(πτ) + log 4`, the zero-set door into RH). Receipts
  `compute/receipts/2026-11-08_dedekind_gaussian_ladder/` (the `ℚ(i)` ladder's minima, inconclusive by its rule) and
  `compute/receipts/2026-11-08_dedekind_transfer/` (`widen_budget`'s K3 holds at steps 2–4, fails from step 5; NEG, narrow).
- Checked in throwaway runs at the pin and not filed: (115) at `|u| = 1` against the thesis's `axiom km_log_potential_formula`
  (density dictionary, boundary value, series step); (111) with `ZMod.χ₄`; the Gaussian case of (105)–(111) from the sealed
  `RH.DLadder.Low.two_squares_count`; the Γ-pair of (79) from the sealed `mellin_besselKernel_eq_mul_Gamma_mul_Gamma`; (93) = (97);
  (84) gives Chebyshev `U_m(cos θ)`; the `n = 0` local factor is the sealed `heckePoly (c√N) N (s/2 + ½)` and is Lee–Yang by the sealed
  `siteProd_LY`.

## Bearing on this repository
The local factors are the sites of the sealed Lee–Yang doors (`riemannHypothesis_of_leeYang_stages`, `rh_of_siteProd_approximants`),
whose open hypothesis (convergence of the products on `Re s > ½`) the paper does not supply: its products converge for `Re s > 2`
(`Re s > 1` averaged). Nothing in it closes `widen_core`.

Cited at: `intake/raw/plans_2026-11-08/dedekind_gaussian/NOTES.md`, `LIVE_PROOF.md` §8 (2026-11-08, the ℚ(i) route).
