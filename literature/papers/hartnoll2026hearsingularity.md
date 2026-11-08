# hartnoll2026hearsingularity — "Can one hear the shape of a black hole singularity?" (Hartnoll, Zhiboedov, 2026-09-07)

PDF: `hartnoll2026hearsingularity.pdf` (45 pages), arXiv:2609.07514v1 [hep-th], CERN-TH-2026-217, fetched from
`https://arxiv.org/pdf/2609.07514` on 2026-11-08 at Tom's request ("read https://arxiv.org/pdf/2609.07514"); the bib entry is
from the title page. Read 2026-11-08: pp. 1–27 (abstract, §§1–5, acknowledgements) and appendices A–C in full; appendices
D–F (numerical method, first- and second-order monodromy integrals) skimmed. Nothing here is verified; the paper's claims are its
own.

## What it claims
Large-overtone quasinormal frequencies ωₙ of planar asymptotically AdS black holes whose interior ends in a Kasner
epoch encode the near-singularity Kasner exponents. Method: the monodromy (anti-Stokes line) WKB of Cardoso–Natário–Schiappa,
with a first-order correction from the subleading near-singularity potential.
- Leading order (3.8), p. 11: ωₙ ≈ (π/Z₊)(n + (ν−1)/2 + i log 2/(2π)), from the quantisation condition
  1 + 2e^{i(2ωZ₊ − πν)} = 0 (3.7). Z± = P∫₀^∞ dr/h ± i/(4T) (2.15), p. 9: the complex boundary time for a null ray to reach
  the singularity; its imaginary part is a quarter of the thermal circle.
- Main result (1.2)–(1.4), p. 4, derived as (3.16), p. 13: ∂ωₙ/∂k²|₀ = d(α)/n^α + O(1/n), α = 2(1 − pᵢ)/(1 − pₜ), with d(α)
  an explicit ratio of Γ-functions times Z₊, f₀, h₀. Schwarzschild-AdS₄ (pₜ = −1/3) gives α = 1/2. General Kasner (3.28), p. 18,
  needs pₜ + Σpᵢ = 1 and every exponent < 1; either sign of pₜ.
- Checks: Table 1 (p. 15) and Fig. 4 (p. 16), four backgrounds (Schwarzschild-AdS₄, a numerical Einstein–scalar solution, two
  exact solutions); the relative error of d(α) decreases with n.
- One Kasner transition (§§4.1–4.2): a 5D Einstein–Maxwell–dilaton black hole at small charge Q; the effective exponent moves
  from 2/3 to 10/11 across n ~ N_Q = |Z₊|(1 + Q)^{4/5}/(π Q^{3/2}) (Table 2 p. 19, Fig. 5 p. 21, endpoint corrections (4.11) p. 22).
- BKL (§4.3, heuristic, homogeneous only, assumes Z₊ finite): epoch m is heard near n₍ₘ₎ ~ |Z₊|/(π x₍ₘ₎) (4.20), p. 24, with
  log log n₍ₘ₎ ~ m/log m (4.22), p. 25: doubly exponentially large mode numbers.
- Stated assumptions: the anti-Stokes topology of Schwarzschild-AdS and no singularity of 1/h between that line and the real
  axis (§3.1, checked numerically, not proved); formulas derived for 0 < α < 1 continued analytically beyond.
- Appendix B: the thermal product formula of Dodelson–Iossa–Karlsson–Zhiboedov, ∂_ω log G₁₂ = −Σₙ 2ω/(ω² − ωₙ²) + (ωₙ ↔ ωₙ*),
  recovers the large-E two-sided correlator with its non-analytic correction (B.9).
- Acknowledgements, p. 27: the numerical code was written by OpenAI's ChatGPT and Codex agents.

## Bearing on this repository (an assessment, not a result)
Nothing here is importable and nothing bears on the live path: the paper has no positivity statement, no ζ, no primes and no
Weil form, so it supplies nothing toward `RH.Stitch.TransferStep.widen_core`. Points of contact, as readings only:
- The product formula (App. B) has the shape of the Hadamard product for ξ′/ξ, but the asymptotic mode spacing is constant
  (π/Z₊) while the zeros of ζ have density log t/(2π); the asymptotics do not transfer.
- Im Z₊ = 1/(4T) is a quarter thermal circle, the object of `kerr_complex_time`'s thermal circles (`rotation_periodic`). The
  paper's backgrounds are static with one horizon (no inner horizon, no κ₋), so nothing about the two fixed points or the sheet
  swap; §5 (p. 25) notes that scalar deformations typically remove Cauchy horizons, which bears on the reading that passes
  through the inner horizon.
- §5 (p. 25) names the 4D billiard as half the fundamental domain of SL(2, ℤ) with bounces controlled by the Gauss map, as an
  open question only; nothing is computed, so nothing new for `BKModular`.
- Formalisable pieces are algebra only (the roots of (3.7), the Kasner identity P(2 − 2pₜ − P) = (1 − pₜ)² when pₜ + P = 1,
  the trigonometric identity of App. E); none serves a hypothesis on any route.

Cited at: not cited in `LIVE_PROOF.md` or `dag/nodes.yaml`.
