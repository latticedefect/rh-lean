# Perelman — The entropy formula for the Ricci flow (2002)

arXiv:math/0211159, math/0303109, math/0307245

## The W-entropy (Perelman's monotone functional)

W(g, f, τ) = ∫_M [τ(|∇f|² + R) + f - n] · (4πτ)^{-n/2} e^{-f} dV

where g = metric, f = function on M, τ = scale parameter, R = scalar curvature, n = dimension.

**Monotonicity:** dW/dt ≥ 0 along the Ricci flow ∂g/∂t = -2Ric, with equality iff (M,g) is a gradient shrinking Ricci soliton.

## The reduced volume

Ṽ(τ) = ∫_M (4πτ)^{-n/2} e^{-l(q,τ)} dV_τ(q)

where l(q,τ) = (1/2√τ) inf_γ ∫₀^τ √s [R(γ(s)) + |γ'(s)|²] ds (reduced distance / L-length).

**Monotonicity:** Ṽ(τ) is monotone NON-INCREASING in τ (backward time).

## The non-collapsing theorem

If |Rm| ≤ r⁻² on B(x,r), then vol(B(x,r)) ≥ κ·rⁿ (κ-non-collapsed).
Follows from the entropy lower bound: W bounded below → volume can't collapse.
This eliminates the cigar soliton (which is collapsed: volume shrinks to zero along the cigar).

## The canonical ensemble interpretation

Perelman: "The functional W is the entropy of a canonical ensemble at temperature τ."
The metric g plays the role of the microstate, τ the temperature, e^{-f} the Boltzmann weight.
W is the (negative) free energy: W = -F/T = -(E - TS)/T = S - E/T.

## Connection to eigenvalues

The infimum of W over f (with fixed τ and ∫(4πτ)^{-n/2}e^{-f}dV = 1) equals:
μ(g,τ) = inf_f W(g,f,τ)

This μ is related to the first eigenvalue of the operator -4Δ + R (the Schrödinger-type operator on M). The monotonicity of μ under Ricci flow means the eigenvalue INCREASES — "the note goes up."

## For the Poincaré conjecture

1. Start with any compact simply connected 3-manifold
2. Run Ricci flow: ∂g/∂t = -2Ric
3. W-entropy increases → manifold smooths → non-collapsing holds
4. Singularities form but are SIMPLE (neck pinches only, no cigars)
5. Surgery: cut at singularities, cap with hemispheres
6. Continue flow on pieces
7. Minimal surface area decreases → surgery terminates in finite time
8. Each piece rounds to constant curvature → only S³ pieces remain
9. Reassemble → original manifold was S³

## References
- arXiv:math/0211159 — The entropy formula
- arXiv:math/0303109 — Ricci flow with surgery on three-manifolds
- arXiv:math/0307245 — Finite extinction time for the solutions
