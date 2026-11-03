# screw_psi — 2026-11-03
Proposal (written before the run, in conversation): Suzuki's Ψ in the repo normalisation (Ψ = ½ W_{eᵗ}(box_{t/2})) must, if
the constants are right and RH holds at these heights, satisfy 0 ≤ Ψ ≤ 2Σ_ρ 1/γ² ≈ 0.0924 and oscillate about Σ_ρ 1/γ² ≈ 0.0462.
Command: `/usr/bin/python3 -I compute/sage/screw/psi_check.py` (stdlib; primes ≤ 1.3e6; t = 0.01 … 14.00, step 0.01).
Result: min 0.01604, max 0.06854; values about 0.03–0.06; lerch(1) partial sum 17.1973287 vs π² + 8G = 17.1973292.
VERDICT: the normalisation is right (a sanity check, not a test of RH; the heights are RH-verified territory).
