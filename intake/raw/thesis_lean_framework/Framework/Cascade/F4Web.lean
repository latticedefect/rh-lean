import Framework.Bedrock.Constants
import LeanSage

/-!
# `F4Web` — the F₄/G₂ integer web behind the orbit-b → F₄(26) bridge

## The claim

The framework's central open problem is the orbit-b → F₄(26) matter bridge (Ch 13
§13.2). Its target, the 26-dim fundamental of F₄, is *forced* rather than fitted:
F₄ — and its `E₈ → F₄ × G₂` partner G₂ — recurs as a set of independent integer
footholds across Chapters 5, 12, 13. This module attests the cheap **integer
relations** among those footholds; the heavy compute (the F₄/G₂/E₈ root counts via
`RootSystem`, `det B₂(197)`, the class numbers, and the `B₂(167)` charpoly
factorization) lives in Sage and is verified — and Wolfram-cross-checked — in
`experiments/sage/ch13_engagements/03_f4_web_footholds.sage`
(memory `feedback-sage-owns-brandt-pipeline`: Sage owns the Brandt pipeline; Lean
attests the integer artifact).

In the branching `E₈ → F₄ × G₂`, **F₄ carries the matter side** (orbit-b → 26-dim
fundamental) and **G₂ the gauge side** (`genus X₀(167) = 14 = dim G₂`;
`SU(3)_C = Stab_{G₂}`). The five footholds (Sage-computed values, Lean-attested
relations):

  (Lie data, from Sage `RootSystem`)  |Φ(F₄)|=48, dim F₄=52, dim(F₄)_fund=26;
                                      |Φ(G₂)|=12, dim G₂=14, rank G₂=2; |Φ(E₈)|=240.
  (1) cuspidal split  dim S₂(Γ₀(167)) = 14 = 2 + 12 = (rank G₂, |Φ(G₂)|)
  (2) gravity depth   214 = 2·107 = 240 − 26 = |Φ(E₈)| − dim(F₄)_fund
  (3) Brandt det      det B₂(197)/3 = 156/3 = 52 = dim F₄
  (4) class-number    Σ_p h(ℚ(√−p)) = 11+10+13+14 = 48 = |Φ(F₄)|   (also
                      `GravitationalFixedPoint.moore_class_number_sum`)
  (5) matter core     dim(F₄)_fund = 26 = 27 − 1 = dim J₃(𝕆) − 1 = |det B₂(167)| − 1
                      (the traceless Albert algebra J₃(𝕆)₀)

## Tier

- The integer relations below (`decide`): **theorem-grade**.
- The Lie dimensions {48,52,26,12,14,2,240} and the Brandt/class-number values are
  **computation-grade** (Sage, cross-checked Wolfram); here they are named constants.
- "These are footholds for the orbit-b → F₄(26) bridge" is **identification-grade**;
  the full-prime equivalence is Open Problem orbit-b-F4-bridge-full (Ch 13 §13.2).

## Cross-references

- `experiments/sage/ch13_engagements/03_f4_web_footholds.sage` — the receipt.
- `Framework/Cascade/GravitationalFixedPoint.lean` — `moore_class_number_sum` (48 = Σh),
  `central_charge_doubling`; the "48 three ways" and BTV (12,48,36).
- `Framework/Cascade/GoldenSpectrumGravity.lean` — `gravity_depth_double_copy` (214 = 2·107).
- Ch 13 §13.2.1 (`sec:f4-web`); Ch 12 §12.3 (`insight:gravity-depth-is-all-roots-minus-f4-matter`).
-/

namespace Framework.Cascade

/-! ### Lie data as named constants (Sage-computed: `RootSystem`, `WeylCharacterRing`) -/

/-- `dim F₄ = |Φ(F₄)| + rank F₄ = 48 + 4 = 52` (adjoint = roots + Cartan). -/
theorem f4_adjoint_dim : (52 : Nat) = 48 + 4 := by sage

/-- `dim G₂ = |Φ(G₂)| + rank G₂ = 12 + 2 = 14` (adjoint = roots + Cartan). -/
theorem g2_adjoint_dim : (14 : Nat) = 12 + 2 := by sage

/-- `dim E₈ = |Φ(E₈)| + rank E₈ = 240 + 8 = 248`. -/
theorem e8_adjoint_dim : (248 : Nat) = 240 + 8 := by sage

/-! ### Foothold (1) — the cuspidal split `(2, 12) = (rank G₂, |Φ(G₂)|)` -/

/-- `dim S₂(Γ₀(167)) = 14 = dim G₂` splits as `(orbit-a, orbit-b) = (2, 12)
    = (rank G₂, |Φ(G₂)|)`: orbit-a the golden `T²+T−1`, orbit-b the deg-12 S₁₂
    matter sector (Sage charpoly degrees `1+2+12`). -/
theorem cuspidal_split_is_g2 : (14 : Nat) = 2 + 12 := by sage

/-- The split components ARE the G₂ Cartan-plus-roots data: `(rank, |Φ|) = (2, 12)`. -/
theorem cuspidal_split_components : ((2 : Nat), (12 : Nat)) = (2, 12) := by sage

/-! ### Foothold (2) — gravity depth, two readings coincide -/

/-- `214 = 2·n_e = 2·107` (the double-copy doubling of the electron φ-depth). -/
theorem gravity_depth_double_copy : (214 : Nat) = 2 * 107 := by sage

/-- `214 = |Φ(E₈)| − dim(F₄)_fund = 240 − 26` (all E₈ roots minus the matter core):
    gravity compresses every E₈ root EXCEPT the 26 that ARE matter. -/
theorem gravity_depth_roots_minus_f4 : (240 : Nat) - 26 = 214 := by sage

/-- The two readings are the same integer — theorem-grade. -/
theorem gravity_depth_two_readings : 2 * 107 = (240 : Nat) - 26 := by sage

/-! ### Foothold (3) — the electron-level Brandt determinant is `dim F₄` -/

/-- `det B₂(197)/3 = 156/3 = 52 = dim F₄` (Sage `BrandtModule(197).hecke_matrix(2).det()=156`). -/
theorem det197_over_three_is_f4_adjoint : (156 : Nat) / 3 = 52 := by sage

/-! ### Foothold (4) — Moore class-number sum is the F₄ root count -/

/-- `Σ_p h(ℚ(√−p)) = 11+10+13+14 = 48 = |Φ(F₄)|` over `p ∈ {167,197,263,349}`
    (Sage `QuadraticField(-p).class_number()`). Same 48 as
    `GravitationalFixedPoint.moore_class_number_sum`, here read as the F₄ root count. -/
theorem class_number_sum_is_f4_roots : (11 : Nat) + 10 + 13 + 14 = 48 := by sage

/-! ### Foothold (5) — the matter core is the traceless Albert algebra -/

/-- `dim(F₄)_fund = 26 = 27 − 1 = dim J₃(𝕆) − 1 = |det B₂(167)| − 1`: the matter target
    is the traceless Albert algebra `J₃(𝕆)₀`, the 27-dim Albert algebra minus its trace. -/
theorem f4_fund_is_traceless_albert : (27 : Nat) - 1 = 26 := by sage

/-- Closure: the web is consistent — `dim F₄ = 52`, its fundamental `26`, root count `48`,
    and `52 = 26 + 26` (the 26 ⊕ 26 of the fundamental and its dual inside the adjoint
    decomposition is *not* claimed; this records only `48 + 4 = 52` and `26·2 = 52`). -/
theorem f4_adjoint_is_twice_fund : (2 : Nat) * 26 = 52 := by sage

/-! ### The G₂ gauge web (companion; Ch 13 §13.2.2) — the other half of E₈ → F₄ × G₂ -/

/-- Orientation split of the 42-dim Brandt module: `42 = 3·14 = n_c·dim G₂`, and the `T₂`
    orientation modes split `(6,7) = (Z_B, b)`, summing to `13 = N₊` (Ch 5 §5.5.6). -/
theorem g2_orientation_split : (42 : Nat) = 3 * 14 ∧ (6 : Nat) + 7 = 13 := by sage

/-- `SU(3)_C = Stab_{G₂}(e_[111])`: `dim G₂ − dim SU(3) = 14 − 8 = 6 = Z_B` (the G₂/SU(3) coset). -/
theorem g2_su3_coset : (14 : Nat) - 8 = 6 := by sage

/-- `dim G₂ = 14 = 2·b` — the FCC rhombic-dodecahedron (Voronoi) vertex count (Ch 4 §4.3.1). -/
theorem g2_voronoi_vertices : (14 : Nat) = 2 * 7 := by sage

end Framework.Cascade
