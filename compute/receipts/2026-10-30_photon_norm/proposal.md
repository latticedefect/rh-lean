# photon_norm — proposal (registered 2026-10-30, before any computation)

Tom: "take shots at the photon norm in lean with jitterbug". The photon door (`zeta_ne_zero_of_photon_double`) needs the
photon to pay for the single negative direction (receipt photon_index: `F = W − 2M₀M₀ᵀ` has index 1). Split as in the
finite-level sealed `pen_add_photon_nonneg`: (A) photon-free positivity — `F ≥ 0` on windows with `M₀(g) = 0`;
(B) payment — the least `c` with `F + c·M₀M₀ᵀ ⪰ 0`, `c_req`; the photon norm `ν = c_req / 2` (ν ≤ 1 ⟺ ζ's own photon,
coefficient 2, suffices). Lean side (in parallel): "photon-free positivity + Cauchy–Schwarz payment ⟹ the leaf".

## Method
Smooth-window harness (photon_index for ζ at x = 2.99 … 54.6; jb_core for the Epstein family `x² + t·xy + y²`,
t ∈ {0, 0.1, …, 1} at a ∈ {1.5, 2}). `m` = the M₀ coefficient vector; photon-free subspace = null space of `mᵀ` in
coefficients (pencil restricted with the Gram); `λ_free` = least eigenvalue there; `c_req` by bisection on c ∈ [0, 1e6]
(λ_min(F + c mmᵀ) ≥ −1e−9), ∞ if `λ_free < −1e−9`.
## Registered predictions
P1 (ζ): `λ_free ≥ −1e−9` and `ν ≤ 1 + 1e−6` at every level (ζ's photon suffices). Reported, not scored: whether ν is
saturated (≈ 1) or has slack (< 1).
P2 (jitterbug): at t = 0, 1 (arithmetic) the same as P1; at generic t where the window form is negative (jitterbug receipt),
the failure is classified as photon-free (`λ_free < 0`, no photon could help) or payment (`λ_free ≥ 0`, `ν > 1`).
POS if P1 and the arithmetic half of P2 hold; NEG if P1 fails. Cap 30 min.
