# Grassmann (fermionic prime) tower: window norms, 2026-10-22

Quantity: Gaussian-window mean of |V_P(σ+iy)|², weight e^{−y²}, y ∈ [−6,6] (≈ ‖v_P‖² of the Grassmann tower vector).

1. Raw ζ, σ = ½ (grassnorm.py): 0.47, 12, 2.5e4, 3e14, 1.2e43, 1e123 at P = 10..10⁶. Exponential blow-up from ζ's pole
   (PNT term P^{½−iy}/((½−iy)log P)); NOT an obstruction to RH, an artefact of the photon left in.
2. Photon-free L(χ₋₃) (grassnorm2.py), P = 10⁷ vs true ∫|1/L|²: σ=.75 2.90041/2.90040; σ=.6 3.28515/3.28356;
   σ=.55 3.44682/3.43433; σ=.5 3.714/3.599 (slowly decreasing). Bounded, converging.
3. ζ with the Ward (photon) counterterm exp(li(P^{1−s})) (grassnorm3.py), P = 10⁷ vs true ∫|1/ζ|²:
   σ=.75 0.59160/0.59160; σ=.6 0.84824/0.84811; σ=.55 0.96923/0.96800; σ=.5 1.12318/1.10957 (decreasing).
   Raw at σ=.55: 10¹⁶⁸. Bounded, converging.

Structure: exp(li(P^{1−s})) = e^γ (1−s) log P · exp(entire) — the log of li cancels in exp, so the Ward-renormalized
product R_P(s) = ∏_{p≤P}(1−p^{−s})·exp(li(P^{1−s})) is entire with a simple zero at s = 1 (the photon pole becomes a
zero). Local boundedness of R_P on Re s > ½ ⟹ (Vitali) R_P → analytic F = 1/ζ ⟹ RH; RH ⟹ R_P → 1/ζ locally uniformly
(explicit formula). So the Ward-Grassmann bound is RH-equivalent, and numerically holds to P = 10⁷.
Lean status (10-22): `OAI/Bridge/WardGrassmann.lean` builds, standard axioms. Counterterm K_L = ∫₀^L (e^{(1−s)u} − e^{−u})/u
(e^{K} = e^{li(P^{1−s})}·e^{E₁(log P)}/(s−1)); Frullani closed form; RH from `WardConvergence` (locally uniform convergence
on Re s > ½), via the identity theorem (no Vitali needed for the convergence form).
