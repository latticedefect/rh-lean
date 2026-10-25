import Framework.Bedrock.Constants
import LeanSage

/-!
# `NuclearBindingSEMF` — the nuclear binding curve from five framework fractions

## The claim (ch3 §3.3)

The phenomenological Bethe–Weizsäcker semi-empirical mass formula (SEMF, 1935) has five
fit coefficients; every one is a framework ratio of FCC / Brandt / Lie-algebra constants,
with three matching the AME-2020 best-fit to 0.00 %:

  | coef | AME 2020 | framework | value |
  |------|----------|-----------|-------|
  | `a_V` | 15.75 | `b·h⁰(F₄)/σ₁ = 63/4` | 15.75 |
  | `a_S` | 17.80 | `σ₂(349)/S = F₁₁/S = 89/5` | 17.80 |
  | `a_C` | 0.711 | `S/b = 5/7` | 0.7143 |
  | `a_A` | 23.70 | `2 Z_A = |2T| = 24` | 24.00 |
  | `a_P` | 11.18 | `S^{3/2} = 5√5` | 11.180 |

The deuteron binding ratio `BE(d)/m_π = 1/(b·h⁰(F₄)) = 1/63` shares the `63` with `a_V`.
The seven nuclear magic numbers `{2,8,20,28,50,82,126}` are all walk-count products of
`B₂(167)` (`20 = N_B₂ = σ₁ S`, `50 = σ₂(167)`, …). Binding saturation `BE/A = m_p/n_e =
938.272/107 = 8.769 MeV` (0.29 % from the Ni-62 peak); the stable-abundance iron peak is
at `A = 56 = dim(E₇ fund) = rank(E₈)·b`.

This file certifies the integer arithmetic. The SEMF *functional form* is Bethe-1935
phenomenology (the framework supplies the five coefficients, not the form — an honest
*identification*, not a derivation of the form); the coefficient/magic-number values are
computation-grade (Sage, AME 2020); the arithmetic below is theorem-grade decidable `Nat`.

## Tier discipline

- `63 = 7·9`, `24 = 2·12`, `20 = 4·5`, `28 = 4·7`, `50 = 2·5²`, `82 = 2(4²+5²)`,
  `126 = 9·14`, `56 = 8·7 = 2·4·7`, the shell capacities, the light-nucleus values:
  **theorem-grade** (decidable `Nat`).
- the AME-2020 coefficient matches and the BE/A saturation: **computation-grade** (Sage).
- "the SEMF coefficients ARE framework fractions": **identification-grade** (the form is
  Bethe phenomenology; deriving the form from `B₂(167)` is open).

## Source pointers

- `thesis/chapters/ch3_forces.md` §3.3 (lines 811–870): the five SEMF fractions, the
  deuteron `1/63`, the magic numbers + shell capacities, BE/A saturation, the iron peak,
  the four light-nucleus identifications, and the honest "identification not derivation"
  caveat.

## Cross-references

- `Framework/Brandt/WalkCountVector.lean` — `N_B₂ = 20`, `σ₂ = 50`; the magic numbers.
- `Framework/Substrate/GaugeGroupFCC.lean` — `dim(E₇ fund) = 56 = rank·b`, the iron peak.
- `Framework/Brandt/MassBackbones.lean` — the `m_p`, `n_e` used in BE/A saturation.
-/

namespace Framework.Brandt

/-! ### SEMF coefficients + the deuteron -/

/-- **`a_V = b·h⁰(F₄)/σ₁ = 63/4`** and the deuteron `BE(d)/m_π = 1/63`; the shared
    `63 = b · h^∨(F₄) = 7 · 9` is the framework's nuclear-scale invariant. -/
theorem nuclear_invariant_63 : (63 : Nat) = 7 * 9 := by sage

/-- **`a_A = 2 Z_A = |2T| = 24`** — the asymmetry coefficient as twice the FCC kissing
    number (= the binary-tetrahedral order). -/
theorem aA_coefficient : (24 : Nat) = 2 * 12 := by sage

/-! ### The seven nuclear magic numbers as `B₂(167)` walk counts -/

/-- **Magic `20 = N_B₂(167) = σ₁ · S = 4 · 5`** — the non-backtracking 2-walk. -/
theorem magic_20 : (20 : Nat) = 4 * 5 := by sage

/-- **Magic `28 = σ₁ · b = 4 · 7`** — trace × frustration. -/
theorem magic_28 : (28 : Nat) = 4 * 7 := by sage

/-- **Magic `50 = σ₂(167) = 2 · 5²`** — the 2-walk count on the vacuum Brandt matrix. -/
theorem magic_50 : (50 : Nat) = 2 * 5 ^ 2 := by sage

/-- **Magic `82 = 2(σ₁² + S²) = 2(4² + 5²)`** — doubled Pythagorean-legs-squared. -/
theorem magic_82 : (82 : Nat) = 2 * (4 ^ 2 + 5 ^ 2) := by sage

/-- **Magic `126 = h⁰(F₄) · dim(G₂) = 9 · 14`.** -/
theorem magic_126 : (126 : Nat) = 9 * 14 := by sage

/-! ### Shell capacities (magic-number differences) -/

/-- **Shell capacity `22 = σ₁⁽ᵇ⁾ · β₀ = 2 · 11`.** -/
theorem shell_capacity_22 : (2 : Nat) * 11 = 22 := by sage

/-- **Shell capacity `44 = σ₁ · β₀ = 4 · 11`.** -/
theorem shell_capacity_44 : (4 : Nat) * 11 = 44 := by sage

/-! ### Iron peak + light-nucleus identifications -/

/-- **The iron peak `A = 56 = dim(E₇ fund) = rank(E₈)·b = σ₁⁽ᵇ⁾·σ₁·b`** — three framework
    routes to the stable-abundance anchor Fe-56. -/
theorem iron_peak_three_routes : (56 : Nat) = 8 * 7 ∧ (56 : Nat) = 2 * 4 * 7 := by sage

/-- **Li-6 `BE ≈ 32 = 2^S = g_α(1)`** (0.02 %) — the first `α` constraint value. -/
theorem li6_binding : (32 : Nat) = 2 ^ 5 := by sage

/-- **O-16 `BE ≈ 128 = 2^b`** (0.30 %) — the `E₈` spinor-sector count. -/
theorem o16_binding : (128 : Nat) = 2 ^ 7 := by sage

/-- **F-19 `BE ≈ 147 = n_c · b²`** (0.54 %) — the Weinberg-angle denominator. -/
theorem f19_binding : (147 : Nat) = 3 * 7 ^ 2 := by sage

end Framework.Brandt
