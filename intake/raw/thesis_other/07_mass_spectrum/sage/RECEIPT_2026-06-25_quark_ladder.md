# Receipt 2026-06-25 — the quark ladder from first principles (golden 167)

**Scripts:** `21_cascade_why_167.sage`, `22_quark_ladder_first_principles.sage`,
`23_connes_boyle_turok_yukawa.sage` (outputs in `_out/`).
**Frame correction (Tom):** 167 is the **golden α prime / cascade terminus**, not a
prime selected by conditions; the lepton levels {197,263,349} are **non-golden** matter
primes. Derive from golden 167 first-principles — do NOT import non-golden class numbers.

---

## 1. WHY 167 — the golden cascade terminates there (script 21) — [computation]

Empirical scan of all primes to 300 for `(triangular dim) AND (T²+T−1 | charpoly)`:

| T_k | dim | golden primes |
|---|---|---|
| T₂ | 3 | [23] |
| T₃ | 6 | [67] |
| T₄ | 10 | [107]  (= n_e, the electron depth) |
| T₅ | 15 | **[167]** |
| T₆ | 21 | []  — no golden prime → **CASCADE TERMINATES** |

Exactly one golden prime per triangular dim; the sequence {23,67,107,167} grows by steps
**+3,+4,+5 = (n_c,σ₁,S)** to the SO(6)≅SU(4)/CP³ closure. 167 is the terminus — derived,
not selected. The **matter sector (orbit-b) is grown by the same (3,4,5)**: orbit-b dim =
{0, 3, 7, 12} = {0, n_c, b, Z_A} across the four rungs (seed 23 has NO orbit-b — pure
photon + golden chirality; matter is added down the cascade). The golden pair {1/φ,−φ} is
present at every rung (carried from the seed). Connes Yukawa-trace a(p)=3Q_b'(1)+Q_a'(1)
builds 3→3→81→**165** = n_c·S·β₀ at the terminus.

## 2. THE QUARK LADDER from golden 167 + m_e + φ only (script 22) — [computation], all ≤0.21%

The lepton-import replacements (no non-golden prime used):
- **17 = H(197)  →  σ₃(167)/2 = 34/2** (a 167 three-walk, not the electron class number)
- **m_μ  →  m_e·φ^(N_B6/N₊) = m_e·φ^(144/13)** (the muon depth is built from 167 invariants)
- m_π = (σ₄−S)·m_e = 273·m_e ;  m₆ = H+σ₁ = 19

| q | golden form (167 only) | mass (MeV) | PDG | dev |
|---|---|---|---|---|
| u | φ³ | 2.165 | 2.16 | 0.21% |
| d | φ⁴·(σ₁/n_c) | 4.670 | 4.67 | 0.00% |
| s | φ⁹·(Z_A/S) | 93.222 | 93.4 | 0.19% |
| c | Z_A·m_μ + m_π/m₆ | 1273.66 | 1275 | 0.11% |
| b | Z_A·m_μ·56/(σ₃/2) + b·m_π/(σ₃/2)² | 4174.77 | 4180 | 0.13% |
| t | Z_A·m_μ·56·248/((σ₃/2)·Z_B) − S·m_π/(Z_A−1) | 172353.9 | 172570 | 0.13% |

φ-depth ladder log_φ(m_q/m_e) = {3.00, 4.60, 10.82, 16.25, 18.72, 26.45}.
- **Light (u,d,s):** golden powers φ^{3,4,9} at the Kerr cell orbit radii {spin axes 3,
  trace σ₁=4, retro-ISCO n_c²=9} — pure cell geometry.
- **Heavy (c,b,t):** muon golden-core m_e·φ^(144/13) × the cell's coordination→exceptional
  climb Z_A → 56/(σ₃/2) → 56·248/((σ₃/2)·Z_B) (the Freudenthal E₇-fund → E₈ ladder).

**Honest precision line:** golden-167 alone reaches ≤0.21%; the ~0.1% residual in the
heavies is the golden-power muon (m_e·φ^(144/13)=105.53) vs the exact Banach muon (105.658)
— so the *structure* is golden-167, the last sub-0.01σ digit is what the Banach iteration at
the non-golden level 263 adds.

## 3. Connes / Latham-Boyle / Turok tie-together (script 23) — [computation]/[identification]

- **Connes pole-mass relation** Σ(m_ℓ²+3m_u²+3m_d²)/(8M_W²) = 1.7301 = √n_c (0.11%); the
  color factor is the QCD running m_t(pole)/m_t(cutoff)=1.3156=3^(1/4). [computation]
- **Connes Yukawa traces** from B₂(167): Q_b'(1)=54=σ₁+σ₂=2·dimJ₃(O) → Tr(k_u*k_u+k_d*k_d);
  Q_a'(1)=3=n_c → Tr(k_ν*k_ν+k_e*k_e); a=165=n_c·S·β₀. [computation/identification]
- **Krein (8⁺,7⁻)=(rank E₈, b)**; n₊·n₋=56=dim(E₇ fund); index +1. = Connes' real structure
  J = Atkin-Lehner W = BFT CPT = BTV gravitational-fixed-point split. [computation]
- **Quartic Connes-b made real:** orbit-b power sums p_k={2,38,11,190,52}; odd ones are the
  force constants (p₃=β₀, p₅=dimF₄); the quartic is **p₄=190=2·S·m₆** — correcting the
  chapter's tentative "σ₃=34?".
- The C3 quark shifts are cross-level (carry vacuum-167 + lepton-level data), but per §2
  every such quantity is re-expressible as a 167-golden invariant.

## Open / forward
- Close the heavy-quark φ-depths to **exact golden** quantities (so even the 0.1% is golden).
- Derive the coordination→exceptional climb {Z_A, 56/(σ₃/2), 248/Z_B} as the cascade's own
  Freudenthal growth (3,4,5) → (E₇,E₈).
- Supersedes the stale `HANDOFF_NEXT_SESSION.md` (2026-06-06) for the quark sector.
