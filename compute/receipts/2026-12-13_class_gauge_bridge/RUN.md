# class_gauge_bridge — 2026-12-13

Tom, 2026-12-13: "Yes, build it" (the class–gauge bridge: a Ramanujan class walk at q against the one-link SU(2) class law).

## Proposal
- QUESTION: For the one-link SU(2) class law at coupling β (density ∝ e^{2β cos θ} sin²θ on [0, π]), what is the spin-½ ratio r1(β) = ∫ 2cos θ w / (2 ∫ w), does it equal I₂(2β)/I₁(2β), and what is the coupling β*(q) with r1(β*) = sech(½ log q) = 2√q/(q + 1) for q = 2, 3, 5, 7, 11, 2¹¹, 2¹⁴? Does β*(2) land on the SU(2) deconfinement crossover β_W ≈ 2.30 (time extent 4)?
- HYPOTHESIS: r1 = I₂(2β)/I₁(2β) to quadrature precision; β*(q) decreases in q and sits inside the Lean bounds 3 sech η/2 ≤ β* < 1/(1 − sech η) (`RH.ClassGaugeBridge.couplingStar_bounds`); β*(2), read in Wilson units, lies at the crossover β_W ≈ 2.30.
- REFUTES: (a) any |r1 − I₂/I₁| > 1e−10 on the grid, any β* outside the Lean bounds, or r1 not increasing on the grid (a Lean statement contradicted, a stop); (b) for the crossover reading: neither Wilson normalisation considered (plaquette, β_W = 2β'; 4D link with all six staples aligned, β_W = β'/3) puts β*(2) within 10 % of 2.30.
- NODES: (none)

## Run
- command: `/usr/bin/python3 -I compute/sage/class_gauge_bridge/class_gauge_bridge.py`
- machine: Darwin arm64
- parameters: trapezoid rule on [0, π] (the integrand is smooth, even and 2π-periodic, so the rule converges geometrically), N = 4000 and N = 8000 compared; I_n by its power series; β* by bisection to 1e−12; q = 2, 3, 5, 7, 11, 2¹¹, 2¹⁴
- log: log.txt
