# weinberg_phi_running — 2026-12-13

Tom, 2026-12-13: "would it be a phi^?"; "yeah because it doesn't ahve the vaccume corrections"; "yes and they will be higher
dimenasional fix phi^".

## Proposal
- QUESTION: Where does the running sin²θ_W (MS-bar, leading-log fermion loops below the Z pole, checked against the low-energy value 0.23867 ± 0.00016) equal φ⁻³ = √5 − 2 = 0.236068 (the scale μ* at which φ⁻³ would be the uncorrected value), and does the fixed rule "one step of eight dimensions", φ⁻³ − φ⁻¹¹, give the Z-pole value 0.23122 ± 0.00003?
- HYPOTHESIS: μ* is a definite scale, stable under the light-quark and heavy-quark thresholds; φ⁻³ − φ⁻¹¹ is within the Z-pole error.
- REFUTES: μ* moving by more than a factor 2 under the thresholds; φ⁻³ − φ⁻¹¹ more than 3 × 0.00003 from 0.23122.
- NODES: (none)

## Run
- command: `python3 -I compute/sage/weinberg_phi_running/weinberg_phi_running.py`
- machine: Darwin arm64
- repo commit: cb06271a7b7c93533f6edf0f701c38667ecae95d (script uncommitted at the run; this RUN.md written after it, the rule φ⁻³ − φ⁻¹¹ stated before)
- parameters: M_Z = 91.1876 GeV, sin²θ̂(M_Z) = 0.23122, 1/α̂(M_Z) = 127.95; thresholds e, μ, τ, u, d, s, c, b (light quarks 0.1–0.5 GeV, m_c 1.27–1.67, m_b 4.18–4.78); no QCD corrections
- wall time: 0.6 s
- log: log.txt
