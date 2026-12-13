# neighbour_exchange_coupling — 2026-12-13

Tom, 2026-12-13: "Neighbour exchange is coupling, compression is time dilaration and not violating lorentz"; "we have the how
erogrophese touch and the heck frenqeuncies and gallois".

## Proposal
- QUESTION: Taking the coupling to be the neighbour exchange of the rank-16 glued genus {E8 ⊕ E8, D16⁺}: the equilibrium one-way exchange flux of the gluing walk at p, π_E · b(p)/N(p) = π_E π_D · gap16(p)/N(p) (b, c the off-diagonal neighbour counts, N the photon count, π the mass weights 1/|Aut|, c/b = |Aut D16⁺|/|Aut E8⊕E8| by reciprocity), what values does it take across primes, and does any equal a measured sin²θ_W?
- HYPOTHESIS: its values lie near sin²θ_W and run between the Z-pole and low-energy values.
- REFUTES: no prime within 3 standard errors of a measured value.
- NODES: (none)

## Run
- command: `python3 -I compute/sage/neighbour_exchange_coupling/neighbour_exchange_coupling.py`
- machine: Darwin arm64
- repo commit: b0df96f956959ac3b5179bc7c420d2e2d586eb49 (script uncommitted at the run; the rule stated to Tom before it, this RUN.md written after)
- parameters: |Aut(E8⊕E8)| = 2·|W(E8)|², |Aut(D16⁺)| = 2¹⁵·16!; gap16(p) = (1+p+p²+p³)(1+p¹¹−τ(p)), N(p) = Σ_{j<15} p^j + p⁷ (record: `massGap_rank16_lattice`, `CLSpectrum`; odd p rests on the Chenevier–Lannes spectrum); τ(2..13) from Δ
- wall time: 0.03 s
- log: log.txt
