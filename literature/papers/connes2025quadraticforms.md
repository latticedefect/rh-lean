# connes2025quadraticforms — "Quadratic forms, real zeros and echoes of the spectral action" (Connes, van Suijlekom, 2025-11-28)

PDF: `connes2025quadraticforms.pdf` (26 pages), arXiv:2511.23257v1 [math.OA], dedicated to H. Araki; fetched from
`https://alainconnes.org/wp-content/uploads/quadraticforms-1.pdf` on 2026-11-08 at Tom's request ("download pdf into refs, read
and see if any math we can lift and formalize to help us"); the PDF is the arXiv GenPDF build, the bib entry is from its title
page. Read 2026-11-08: §§1–7 and Appendix A in full; Appendix B (explicit checks for N = 1, 2) read in the extracted text, its
plots not viewed. Nothing here is verified by the reading; what is checked is in Lean (below).

## What it proves
- Cor. 1.1 = Prop. 2.2 (pp. 2, 4): a Hermitian positive semidefinite Toeplitz matrix of size n + 1 and rank n, ξ in its kernel:
  every zero of P(z) = Σ ξ_j z^j is on the unit circle (Carathéodory–Fejér); proof via the GNS representation of C[X, X⁻¹]/(P)
  (Prop. 2.1). Remark 2.3: false without simplicity; the right statement is about the common zeros of the kernel.
- Thm. 3.1 (p. 4): h even real continuous on [−L, L], K the convolution operator on L²([0, L]); if its eigenvalue of largest
  modulus is simple, the Fourier transform of the eigenvector has only real zeros (Toeplitz step approximations + Hurwitz).
- Prop. 4.1 (p. 7): for a real distribution D on [0, L], the form Q(f, g) = D̃(f* ∗ g) has matrix q_mn = (ψ(m) − ψ(n))/(m − n),
  q_nn = ψ′(n) in the basis U_n = L^{-1/2} e^{2πinx/L}, ψ(x) = (1/π)∫₀ᴸ sin(2πx(1 − y/L)) D(y) dy. Prop. 4.2 (p. 8): on
  {−N..N} these are exactly the matrices q_ii = a_i, q_ij = (b_i − b_j)/(i − j), a even, b odd. Remark 4.3: start from D on [0, L],
  not from an even distribution (δ₀′ gives a nonzero form whose symmetrisation is 0).
- Lemmas 5.1–5.3, Thm. 5.6 (pp. 9–11): such a Q ≥ 0 with one-dimensional even kernel ξ: the roots of
  P(s) = Σ_k ξ_k Π_{j≠k}(j − s) are real, so ξ̂ has only real zeros. Prop. 5.10 (p. 12): the same for any simple spectrum λ_j.
- Thm. 6.1 (p. 13): Q lower bounded, essentially selfadjoint on trigonometric polynomials, lowest spectral value simple and
  isolated with even eigenfunction ξ: every zero of ξ̂ is real (truncations + min-max + Hurwitz).
- §7 (pp. 14–15): f(D + tR) for the non-selfadjoint rank-one R = −|Dξ⟩⟨η| via Araki's expansionals; first two derivatives of
  tr f(D + tR) as divided differences; Prop. 7.5: both equal ⟨Dξ, Dξ⟩_Q.
- App. A (pp. 15–18): D = δ₀ + 2πb sin(2πx); every truncation has simple extremal eigenvalues, the limit (Fact A.4, numerical)
  has them double; Prop. A.3: the Schwartz kernel of the form is D(|x − y|) restricted to [0, L]².
- Thm. 6.1's proof (p. 13) has ‖β‖² ≤ ε/δ and then ‖η_ε − Pη_ε‖ ≤ √(ε/δ), ‖ξ − ξ_N‖ ≤ ε + √(ε/δ), as it should; the "ε/δ
  written for √(ε/δ)" typo recorded in the 2026-10-31 intake NOTES (§2, step 6) came from the HTML rendering, not the paper.

## Bearing on this repository (an assessment, not a result)
- On the live path itself it gives nothing directly: `RH.Stitch.TransferStep.widen_core` needs `weilForm ≥ 0`, and the paper only
  assumes the form is bounded below (subtracting the lowest eigenvalue makes any such form positive semidefinite), so it neither
  uses nor yields positivity.
- Through route 1 (intake `intake/raw/plans_2026-11-08/null_window/`, not in the DAG; updated 2026-11-08) its output is the next
  step after the failure analysis of `widen_core`: if `widen_core` fails at `n`, the Weil form has a null vector at a critical
  level in `[n, n + 1]` satisfying the weak Euler–Lagrange equation (`null_vector_of_failure`, standard axioms), and the sealed
  `RH.ConnesVS.theorem_6_1` would give real zeros of its transform once four bridges are built: the form as a `SpecialQ` matrix
  (Prop. 4.1 with `D` the Weil distribution), the photon constraint against H1, the gap of H2 (the thesis's pinning lemma), and
  H3 with the matching of the transforms (see that NOTES.md). Real zeros alone are no contradiction: route 1 still needs the
  failure to force an off-line zero into the null vector's transform.
- Its output is also input to the Hurwitz / Lee–Yang doors, where the remaining hypothesis is the convergence of those transforms
  to Ξ (Connes–Consani–Moscovici), which the paper does not touch.

Formalized: §§5–6 on 2026-10-31 from the HTML rendering (intake `intake/raw/plans_2026-10-31/connes_vansuijlekom/`, sealed as the
56 `RH.ConnesVS.*` statements, unit 42); Cor. 1.1, Prop. 4.1 with the archimedean part (the whole Weil form on windows as one
distribution on `[0, log x]`, its matrix a `SpecialQ`), H1 for the Weil matrix (`theorem_6_1_weil`) and the two gaps of
`theorem_6_1` on 2026-11-08 in intake `intake/raw/plans_2026-11-08/connes_quadratic/` (see its NOTES.md).

Cited at: the `RH.ConnesVS` nodes' sources (the 2026-10-31 intake); route 1's `intake/raw/plans_2026-11-08/null_window/NOTES.md`;
not cited in `LIVE_PROOF.md`.
