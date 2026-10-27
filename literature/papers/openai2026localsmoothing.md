# openai2026localsmoothing — "Local smoothing for the Euclidean wave equation" (OpenAI, 2026-10-25)

PDF: `openai2026localsmoothing.pdf` (59 pages). Shared by Tom 2026-10-26 with no comment. No arXiv id on the PDF: the bib
entry is from the title page only (VERIFY the venue/id). Read 2026-10-26: pp. 1–14 (abstract, contents, §1 introduction
incl. §1.3 the critical annular estimate and §1.4 the conserved current, §2 the conserved current for a superposition of
waves, §3 the determinant and integration by parts, §4.1 the fibers), pp. 24–27 (§7 passage to Euclidean space, §8 the two
obstructions, start of §9). Not read: §§5–6, §§9–12, the appendices. Nothing here is verified; the paper's claims are its own.

## What it claims
Theorem 1.1: Sogge's local smoothing conjecture for the Euclidean wave equation in every dimension n ≥ 2, with ε loss
(none at p = 2); Theorem 1.2 the critical annular estimate with a (log N)^{2/p_c} factor; corollaries: Bochner–Riesz,
Stein's square function, Fourier restriction for sphere / paraboloid / cone in the full conjectured interior range,
Schrödinger local smoothing, and the Kakeya and Nikodym maximal conjectures (every Euclidean Kakeya set has full Hausdorff
dimension). §8 gives the two obstructions (radial focusing; a weak spacetime obstruction) that fix the sharp Sobolev order
and the logarithmic power.

## The mechanism (as read)
1. A finite superposition of plane waves on a cap. An imaginary translation of spacetime along a light ray, X − iρ(1, ω),
   multiplies the mode of frequency ξ by exp(ρ(ξ·ω − |ξ|)) = exp(−ρ|ξ||ξ̂ − ω|²/2): a Gaussian weight in direction, width
   (ρN)^{−1/2}. The symmetric first-order wave system supplies the light rays as its quadratic fluxes (§2.1).
2. Modes are summed BEFORE taking the square, so their interference survives in the time component (§2, Prop. 2.2).
3. Two flows built from the analytically continued wave give a tensor B = Re Σ Z_ℓ ⊗ conj(Z_ℓ) that is symmetric, positive
   semidefinite (a Gram matrix of complex vector fields: four real squares) and whose real columns are divergence-free
   (Lemma 2.1). Positivity and conservation together, in a LIFTED space of real spacetime plus auxiliary imaginary
   coordinates, where the physical stress tensor need not be positive ("The usual stress tensor of a wave need not be
   positive in n ≥ 2 spatial dimensions", p. 5).
4. The time component of the current is the prescribed density of a quaternionic Monge–Ampère (Moore determinant)
   equation on each spatial fiber; the Hessian cofactor also has divergence-free columns (Lemma 3.3, after Alesker), so
   the determinant equation integrates by parts including the boundary; a determinant energy and a scalar differential
   inequality Δ_{T,τ}F ≤ C s^{−2} e^{−cs/h} F (§§4–5) compare the circle at observed times with initial time; each
   passage loses an inverse logarithm (§6), which is the source of the (log)^{2/p} power.
5. Related constructions named (p. 5): the bilinear flux of symmetric hyperbolic systems (Friedrichs [25]); analytic
   continuation in an imaginary spacetime direction for waves [42]; Kaiser [41, §4.5, eqs. (36)–(40)]: for positive-energy
   Klein–Gordon waves a vector conserved in physical spacetime at each fixed imaginary displacement, and integration over
   displacements gives a current with NONNEGATIVE time density; Serre's compensated integrability [69, 70] (a positive
   divergence-free tensor paired with the Hessian of a Monge–Ampère potential bounds a power of its determinant).

## Bearing on this repository (an assessment, not a result)
Nothing here is importable: the objects are Euclidean harmonic analysis, not automorphic forms or L-functions, and nothing
bears on zeros. What connects is the SHAPE of the positivity argument, against the obstruction recorded on 2026-10-26
(LIVE_PROOF §0.4 item 10, H85, `compute/receipts/2026-10-26_far_left_zeros/`):
- Our finite-level positivity (`RH_BrandtTower_pen_cusp_nonneg`, the Weil form on the window) is a Gram positivity too,
  and it fails to be uniform in p because in the PHYSICAL variable the window form is indefinite: the far-left zeros of
  Λ_S (the ideal-count series) enter with weights e^{|β−½|L/2}. That is the analogue of "the physical stress tensor need
  not be positive".
- The paper's move is to obtain positivity in a lifted space with imaginary auxiliary coordinates, after an imaginary
  displacement that attaches a Gaussian weight to each mode, with the modes summed before squaring, and to carry a
  conservation law (divergence-free columns) alongside the positivity. The two hints of the record this matches are
  "complex time" (H7, the bridge's CMShift s ↦ s + iT, the Wick strand H59) and the conserved index κ (C1/H15–H16,
  tested 2026-10-26: conservation automatic, no content) — neither was ever combined with the window positivity.
- Kaiser's construction is the closest template: a conserved vector at each fixed imaginary displacement, then an
  integral over displacements with nonnegative density. The question it poses for the level is whether the window form,
  integrated over imaginary shifts with the Gaussian weight that the continuation supplies, has nonnegative density
  while the far-left zeros' indefinite contribution is suppressed by that weight. Registered as LIVE_PROOF §0.4 item 11
  / H86, UNTESTED; a cheap test exists with the dual_remainder machinery (the single-zero weights are already computed).
- Also of note for the shape: the sharp result carries logarithmic losses from an explicit obstruction (§8, radial
  focusing), as our obstruction is explicit and arithmetic; and the proof is at a single critical exponent with the
  rest by interpolation (§7), a structure worth keeping in mind for any uniform-in-p statement.

Cited at: LIVE_PROOF §0.4 item 11; hints register H86. Not cited in dag/nodes.yaml.
