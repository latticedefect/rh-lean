import Framework.Bedrock.Constants
import LeanSage

/-!
# `WeakMixingAngles` — CKM, PMNS, and Weinberg as walk-count / sector-volume ratios

## The claim (ch3 §3.4)

Every Standard-Model mixing angle is a ratio of `B₂(167)` walk counts and FCC/`E₈`
sector volumes — a Josephson tunneling probability between two Hecke condensates:

  - **Weinberg**: `sin²θ_W = σ₃/(n_c b²) = 34/147`, with vacuum correction
    `(34/147)(1 − δ_W/N₊) = 0.23122` (PDG `0.23122`, `0.03σ`).
  - **CKM**: Cabibbo `sinθ_C = (φ² + 1/Z_A)/Z_A`; `|V_cb| = L₈/(Z_A² rank) = 47/1152`;
    `|V_ub| = m₃/(N Z_A) = 11/2880`; `|V_td| = n_c/(N₊ m₈) = 3/377`; `δ_CP = π/φ²`.
    `|V_cb|` also `= |Q_b(1)|/(σ₂(263)·|cusp(349)|) = 47/(72·16)` at levels {167,263,349}.
  - **PMNS**: `sin²θ₁₂ = σ₁/N₊ = 4/13`; `sin²θ₂₃ = m₃/(σ₁ S) = 11/20`;
    `sin²θ₁₃ = σ₁⁽ᵇ⁾/(b N₊) = 2/91`. Neutrino hierarchy `Δm²₃₁/Δm²₂₁ = F₇²/F₅ = 169/5`.
  - **Muon lifetime** phase space `192 = σ₁·|2O| = 4·48 = Z_A Z_B·rank/n_c`.

This file certifies the integer denominators/numerators. The golden-ratio Cabibbo and
`δ_CP = π/φ²`, and the Jarlskog `J_CP = 3.19×10⁻⁵`, are not pure-integer and live in the
prose. The "mixing angle = Josephson tunneling probability" reading is identification-
grade; the ratios and PDG matches are computation-grade (Sage); the arithmetic below is
theorem-grade decidable `Nat`.

## Why this matters for the framework

All 10 CKM+PMNS parameters plus the Weinberg angle become ratios of the same `B₂(167)`
walk counts that give the masses and `α` — zero continuous free parameters. The Weinberg
denominator `147 = n_c b²` is the same `147` the bottom quark carries (`g(±1) = −147`,
Chapter 7 §7.7.4); the PMNS solar denominator `13 = N₊` is the same Atkin-Lehner bosonic
count as the muon `φ`-depth `144/13`. The mixing sector is woven from the framework's
existing integers, not new inputs.

## Tier discipline

- `147 = 3·7²`, `20 = 4·5`, `91 = 7·13`, `13² = 169`, `1152 = 144·8 = 72·16`,
  `2880 = 240·12`, `377 = 13·29`, `192 = 4·48 = 2⁶·3`: **theorem-grade** (decidable `Nat`).
- the PDG matches (Weinberg `0.03σ`, CKM, PMNS) and `det B₂(349)/det B₂(197) = 4/13`:
  **computation-grade** (Sage `paper_gold/verification/06_mixing_angles.sage`).
- "each angle is a Josephson tunneling probability between Hecke condensates":
  **identification-grade**.

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.4 (lines 874–952): Weinberg, CKM (incl. `|V_cb|`
  Brandt-spectral + Jarlskog + unitarity closure), PMNS, muon-lifetime phase space.
- `paper_gold/verification/06_mixing_angles.sage` — all formulas verified against PDG;
  `fresh_derivation/40_action_and_banach/15_ckm_brandt_audit.sage` (|V_cb| exclusivity),
  `fresh_derivation/220_continuum_derivative/21_hard_tests.sage` (Jarlskog + unitarity).

## Cross-references

- `Framework/Brandt/PMNSAngle.lean` — `sin²θ₁₂ = 48/156 = 4/13`, `gcd = Z_A`; this file
  adds the θ₂₃, θ₁₃ denominators and the CKM/Weinberg integers.
- `Framework/Substrate/SterileRootsDarkMatter.lean` — `det B₂(349) = 48`,
  `det B₂(197) = 156`; the same determinants feed the PMNS solar angle.
- `Framework/OrbitPolynomials/QbCoreIdentities.lean` — `Q_b(1) = −47`, the `|V_cb|`
  numerator; `Framework/Substrate/LucasFibonacciFramework.lean` — `L₈ = 47`.
- `Framework/Substrate/GaugeGroupFCC.lean` — `|2O| = 48`, the muon phase-space factor.
-/

namespace Framework.Brandt

/-! ### Weinberg angle -/

/-- **`sin²θ_W = σ₃/(n_c b²) = 34/147`** with denominator `147 = n_c · b² = 3 · 7²`. -/
theorem weinberg_denominator : (147 : Nat) = 3 * 7 ^ 2 := by sage

/-- **`147 = n_c · b²`** (the same `147 = n_c b²` the bottom quark carries as
    `g(±1) = −147`, Chapter 7 §7.7.4). -/
theorem weinberg_denom_nc_b_squared : (147 : Nat) = 3 * 49 := by sage

/-! ### PMNS matrix -/

/-- **`sin²θ₂₃ = m₃/(σ₁ S) = 11/20`**, denominator `20 = σ₁ · S = 4 · 5`. -/
theorem pmns_theta23_denominator : (20 : Nat) = 4 * 5 := by sage

/-- **`sin²θ₁₃ = σ₁⁽ᵇ⁾/(b N₊) = 2/91`**, denominator `91 = b · N₊ = 7 · 13`. -/
theorem pmns_theta13_denominator : (91 : Nat) = 7 * 13 := by sage

/-- **Neutrino mass-squared hierarchy `Δm²₃₁/Δm²₂₁ = F₇²/F₅ = 13²/5 = 169/5`** (≈ 33.5,
    PDG `33.5 ± 0.8`); numerator `F₇² = N₊² = 169`. -/
theorem neutrino_hierarchy_numerator : (13 : Nat) ^ 2 = 169 := by sage

/-! ### CKM matrix -/

/-- **`|V_cb| = L₈/(Z_A² · rank) = 47/1152`**, denominator `1152 = Z_A² · rank(E₈) =
    144 · 8`. -/
theorem ckm_vcb_denominator : (1152 : Nat) = 144 * 8 := by sage

/-- **`|V_cb|` Brandt-spectral form `= |Q_b(1)|/(σ₂(263)·|cusp(349)|) = 47/(72·16)`**;
    the denominator `72 · 16 = 1152` matches the geometric form, the exclusive match at
    levels {167, 263, 349}. -/
theorem ckm_vcb_brandt_spectral : (72 : Nat) * 16 = 1152 := by sage

/-- **`|V_ub| = m₃/(N Z_A) = 11/2880`**, denominator `2880 = |Φ(E₈)| · Z_A = 240 · 12`
    (the FCC/`E₈` geometric sector, not the Brandt-spectral one). -/
theorem ckm_vub_denominator : (2880 : Nat) = 240 * 12 := by sage

/-- **`|V_td| = n_c/(N₊ m₈) = 3/377`**, denominator `377 = N₊ · m₈ = 13 · 29 = F₁₄`. -/
theorem ckm_vtd_denominator : (377 : Nat) = 13 * 29 := by sage

/-! ### Muon-lifetime weak phase space -/

/-- **`192 = σ₁ · |2O| = 4 · 48`** — the weak-decay phase-space factor is the Brandt
    trace times the binary-octahedral order. -/
theorem muon_phase_space : (192 : Nat) = 4 * 48 := by sage

/-- **`192 = 2⁶ · n_c = 2⁶ · 3`** — the same phase space as `2⁶·3`. -/
theorem muon_phase_space_pow : (192 : Nat) = 2 ^ 6 * 3 := by sage

/-- **`192 = Z_A · Z_B · rank(E₈) / n_c = 12 · 6 · 8 / 3`** — the FCC-coordination form. -/
theorem muon_phase_space_fcc : (12 : Nat) * 6 * 8 / 3 = 192 := by sage

end Framework.Brandt
