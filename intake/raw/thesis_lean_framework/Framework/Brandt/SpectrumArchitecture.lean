import Framework.Bedrock.Constants
import LeanSage

/-!
# `SpectrumArchitecture` — the cross-particle architecture of the mass spectrum

## The claim

The Standard-Model particles derived in Chapter 7 are **not independent**. Their
generating-function values satisfy integer identities *across the entire spectrum* —
inter-particle sum rules, an exceptional-Lie-algebra chain mapped onto specific
particles, a dimensionality→walk-order backbone-selection rule, frustration
conservation `f(1) = 0`, and a triple link tying α, the pion, and the tau through a
single shared digit. This file ports the *decidable integer core* of that architecture
(old thesis `thesis/chapters/ch2_spectrum.md` §2.2; the deepest reason is the
Jacquet-Langlands tower over the four framework levels {167, 197, 263, 349}, Chapter 5
§5.4).

The point of the architecture is epistemic: if each particle's vacuum digits were fit
in isolation, the cross-particle identities below could not hold. They are the
single most fitting-resistant feature of the spectrum (memory
`framework-results-are-forced-not-fitted`).

## The inter-particle sum rules (§2.2)

Pairs of particles' total-vacuum-sums `g(1)` land on framework constants:

| pair | g(1) sum | framework |
|---|---|---|
| α + Λ | 32 + (−32) = 0   | exact cancellation — strangeness negates EM |
| p + n | 40 + 176 = 216    | Z_B³ = 6³ — nucleon pair cubes the interface |
| Z + H | 143 + 1 = 144     | Z_A² = F₁₂ — EW sector fills the FCC backbone |
| π + K | −4 + 248 = 244    | dim E₈ − σ₁ |

**Tier**: the arithmetic is theorem-grade (`decide`); the *no-fitting reading* is
identification-grade — the overall hit rate (12/66 pairs ≈ 18%) is comparable to
vocabulary density (§13.6), but the qualitative structure of the hits (an exact
cancellation, a Fibonacci square, a coordination cube) is what resists a density null.

## The exceptional-algebra chain (§2.2, Chapter 8 §8.3)

Each exceptional Lie algebra appears in a specific particle, in chain order
G₂ → F₄ → E₆ → E₇ → E₈ mapping onto α → α → Z → H/K → K:

  dim G₂ = 14   (α: genus(X₀(167)))
  dim F₄ = 52   (α: Re g(i) = −(52−7))
  dim E₆ = 78   (Z: odd-index digit sum)
  dim E₇ = 133  (Higgs backbone, kaon Im g(i))
  dim E₈ = 248  (kaon g(1))

Three of these rungs are **level-167-exclusive** Brandt identities reaching the mass
spine (tested across all 104 primes in [11,600], 2026-05-19; the joint signature lands
at {167} only):

  - E₆ / proton:  |det B₂(167)| = 27 = n_c³ = dim J₃(𝕆);  Q_b'(1) = 2·27 = 54
  - E₇ / Higgs:   NB₆ − β₀ = 144 − 11 = 133 = dim E₇   (at 197/263/349: 99/85/121)
  - E₈ / kaon:    D₄(167) + rank E₈ = 240 + 8 = 248 = dim E₈

**Tier**: the universal exceptional dimensions are theorem-grade; the level-specificity
lives on the Brandt side (`[computation]`, Sage-verified); the "backbone = tower
dimension" identification is `[identification]`. The three Brandt *forms* differ per
rung (|det|; NB₆−β₀; D₄+rank) — they do NOT unify on the Brandt side (probe 86), so
this is a gate-validated three-instance pattern, NOT a proven law.

## Frustration conservation `f(1) = 0` (§2.2)

Every particle's generating function decomposes as `g(x) = a·x(1+x)^k + f(x)` with
`f(1) = 0`. The backbone carries the entire mode count `g(1) = a · 2^k`; the exponent
k counts independent binary degrees of freedom (k = n_c = 3 for baryons → 2³ = 8
substates; k = 1 for mesons; k = S or σ₁ for the vacuum coupling; k = 0 for leptons and
EW bosons). We capture the `g(1) = a · 2^k` mode-count identities here.

## The triple link (§2.2)

  c_{α,8} = g_π(−1) = g_τ(−1) = −26 = −2·N₊ = −2·13

α's last vacuum digit, the pion's alternating constraint sum, and the tau's
alternating constraint sum coincide — three particles, three sectors, three evaluation
points, one integer. The probability under independent fitting is the per-match
probability *cubed*.

## Source pointers

- `thesis/chapters/ch2_spectrum.md` §2.2 ("The particles know about each other") —
  sum rules, exceptional chain, backbone selection rule, frustration conservation,
  triple link.
- §2.2 "Update (2026-05-18)" + Sage `fresh_derivation/220_continuum_derivative/85_NB_gated_E7_E8_pattern.sage`
  (gate-validated three ways) and `..._test_jordan_seam_full_scan.sage` (104-prime scan)
  — the level-167-exclusive exceptional-Jordan seam.
- Chapter 5 §5.4 — the Jacquet-Langlands tower wiring (the structural reason the
  particles know about each other).
- Cross-references:
  - `Framework/Brandt/MassBackbones.lean` — the five core backbones (π/p/n/Z/Higgs).
  - `Framework/Brandt/MatterBridgeHecke.lean` — dim SU(3) = dim G₂ − 6 = 8.
  - `Framework/Alpha/CavityBackbone.lean` — NB₆ = 144 = Z_A², the dual-role cavity.
  - memory `central-open-problem-orbitb-e8-state` (the exceptional-Jordan seam),
    `framework-results-are-forced-not-fitted`.
-/

namespace Framework.Brandt

/-! ### Inter-particle sum rules (Int — negatives appear) -/

/-- α + Λ: `32 + (−32) = 0` — exact cancellation (strangeness negates EM). -/
theorem sumRule_alpha_lambda : (32 : Int) + (-32) = 0 := by decide

/-- p + n: `40 + 176 = 216 = Z_B³ = 6³` — the nucleon pair cubes the interface. -/
theorem sumRule_proton_neutron : (40 : Int) + 176 = 6 ^ 3 := by decide

/-- Z + H: `143 + 1 = 144 = Z_A² = F₁₂` — the EW sector fills the FCC backbone. -/
theorem sumRule_Z_Higgs : (143 : Int) + 1 = 12 ^ 2 := by decide

/-- π + K: `−4 + 248 = 244 = dim E₈ − σ₁`. -/
theorem sumRule_pion_kaon : (-4 : Int) + 248 = 248 - 4 := by decide

/-! ### The exceptional-algebra chain dimensions -/

/-- The exceptional Lie algebra dimensions, in chain order
    G₂ → F₄ → E₆ → E₇ → E₈. -/
abbrev exceptionalChain : List Nat := [14, 52, 78, 133, 248]

/-- The chain is strictly increasing (the order G₂ < F₄ < E₆ < E₇ < E₈). -/
theorem exceptionalChain_sorted :
    List.Pairwise (· < ·) exceptionalChain := by decide

/-- `dim J₃(𝕆) = 27 = n_c³` — the exceptional (Albert) Jordan algebra dimension,
    equal to `|det B₂(167)|` (level-167-exclusive among {167,197,263,349}). -/
theorem dim_J3O : (27 : Nat) = 3 ^ 3 := by decide

/-- E₆ / proton rung: the proton phase-locking factor `Q_b'(1) = 54 = 2·dim J₃(𝕆)`.
    The knot's phase quantum is twice the SM-bearing exceptional-Jordan dimension. -/
theorem proton_phaseLock_is_twice_J3O : (54 : Nat) = 2 * 27 := by decide

/-- E₇ / Higgs rung: `NB₆ − β₀ = 144 − 11 = 133 = dim E₇` (level-167-exclusive;
    at 197/263/349 the value is 99/85/121). -/
theorem higgs_rung_dim_E7 : (133 : Nat) = 144 - 11 := by decide

/-- E₈ / kaon rung: `D₄(167) + rank E₈ = 240 + 8 = 248 = dim E₈` (level-167-exclusive;
    D₄(167) = 240 = |Φ(E₈)|, the 4-step backtracking excess; g_K(1) = 248). -/
theorem kaon_rung_dim_E8 : (240 : Nat) + 8 = 248 := by decide

/-! ### Frustration conservation: `g(1) = a · 2^k` mode counts

The backbone carries the whole mode count; k counts binary degrees of freedom
(baryons k = n_c = 3, mesons k = 1, leptons/EW k = 0, the α coupling k = S = 5). -/

/-- α: `g(1) = 32 = 1 · 2^S = 2^5` (k = S = 5 coplanar channels). -/
theorem frustration_alpha : (32 : Int) = 1 * 2 ^ 5 := by decide

/-- pion: `g(1) = −4 = −σ₁^(b) · 2^1` (k = 1, meson; a = −2 = −orbit-b trace). -/
theorem frustration_pion : (-4 : Int) = (-2) * 2 ^ 1 := by decide

/-- proton: `g(1) = 40 = S · 2^{n_c} = 5 · 2^3` (k = n_c = 3, baryon → 2³ = 8 substates). -/
theorem frustration_proton : (40 : Int) = 5 * 2 ^ 3 := by decide

/-- Λ: `g(1) = −32 = −σ₁ · 2^{n_c} = −4 · 2^3` (k = n_c = 3, baryon; a = −σ₁). -/
theorem frustration_lambda : (-32 : Int) = (-4) * 2 ^ 3 := by decide

/-- Z: `g(1) = 143 = (Z_A²−1) · 2^0` (k = 0, EW boson). -/
theorem frustration_Z : (143 : Int) = 143 * 2 ^ 0 := by decide

/-- Higgs: `g(1) = 1 = 1 · 2^0` (k = 0, scalar). -/
theorem frustration_higgs : (1 : Int) = 1 * 2 ^ 0 := by decide

/-- muon: `g(1) = −1 = −1 · 2^0` (k = 0, lepton). -/
theorem frustration_muon : (-1 : Int) = (-1) * 2 ^ 0 := by decide

/-! ### The triple link -/

/-- The triple link: `c_{α,8} = g_π(−1) = g_τ(−1) = −26 = −2·N₊ = −2·13`.
    Three particles (coupling, hadron, lepton), three evaluation points, one integer. -/
theorem triple_link : (-26 : Int) = -2 * 13 := by decide

end Framework.Brandt
