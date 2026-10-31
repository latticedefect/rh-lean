# icosian_e8 — RESULTS

VERDICT: POS (certificate) — the icosian ring with the golden-twisted norm is the E8 lattice, kernel-checked
(`Certificates/Cert_icosianE8.lean`, `decide` / `decide +kernel`, axioms `[propext, Classical.choice, Quot.sound]`).
The icosians: the ℤ-span of the 120 unit quaternions of `(−1,−1)` over `ℚ(√5)` (the 600-cell, H4; the Cayley–Dickson double
over the golden field). Checked: every unit is in the span of the basis (`C·Bz = Uz`) and every basis vector is in the span of
the units (`D·Uz = Bz`); every unit has twisted norm 1; the basis Gram matrix is the twisted norm form
(`2·G = Bz·Qf·Bzᵀ`, `N(Σ(a_t + b_t φ)e_t) = Σ (a_t + b_t)² + b_t²`); `Uᵀ G U` = the E8 Cartan matrix with `U·V = 1` over ℤ.
Sage (receipt data/summary.json): `det G = 1`, `G` positive definite.

## Reading
The classical Conway–Sloane identification (icosians → E8, the 120 units → H4 under the golden projection) as a Lean fact
in this repository. It ties the golden thread (ℤ[φ] traces, `phi_spiral`, the Lucas/Dickson traces of the golden companion)
to E8 through the Cayley–Dickson double over ℚ(√5) — the same algebra as the registered icosian-167 run. It is finite and
algebraic; it is not a statement about ζ's zeros.
