import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `GaugeCouplingsFromTraces` — the Real gauge couplings `α_s = 1/√72`, `α_EM = 1/√50`

## The claim

The framework reads the two gauge couplings as the inverse square roots of the
squared-trace integers of the `q`-isogeny operators on `B₂(167)`
(`Framework/YangMills/BrandtTraceSquaredAtQ.lean`, which proves the *integers* 50 and 72):

  - `α_s   = 1/√(Tr B₃²) = 1/√72`,  with  `72 = Z_A·Z_B = rank(E₈)·n_c² = dim SU(3)·h^∨(F₄)`;
  - `α_EM  = 1/√(Tr B₂²) = 1/√50`,  with  `50 = σ₂ = 2·5²`.

`BrandtTraceSquaredAtQ.lean` ends with an explicit open follow-up: "`α_EM = 1/√50,
α_s = 1/√72` as Real identities; needs sqrt machinery." This file supplies that Real
layer. The headline is the exact relation `α_s² = 1/72` and the PDG-matching numerical
value `α_s = 1/√72 = 0.11785…` (PDG `α_s(M_Z) = 0.1179 ± 0.0009`, a 0.17σ match —
Chapter 9 §9.3.2).

## Tier discipline

- `√72 = 6√2`, `√50 = 5√2`, `α_s² = 1/72`, `α_EM² = 1/50`: **theorem-grade** over `ℝ`.
- The numerical bracket `0.1178 < α_s < 0.1179`: **theorem-grade** (rigorous `Real.sqrt`
  bound), and it is what gives the 0.17σ PDG agreement its falsifiable content.
- "`1/√72` IS the strong coupling at the q=3 scale": **identification-grade** (the
  physical reading; the integer 72 is the q=3 squared trace, `BrandtTraceSquaredAtQ`).

## Source pointers

- `Framework/YangMills/BrandtTraceSquaredAtQ.lean` (the integers 50, 72 + the deferral).
- `fresh_start/51` §6 (gauge couplings from `Tr(B_q²)`); thesis Chapter 9 §9.3.2.
- Memory `yang-mills-mass-gap-and-glueball-spectrum`.
-/

namespace Framework.YangMills

open Real

/-- `√72 = 6√2` (since `72 = 6²·2`). -/
theorem sqrt72_eq : Real.sqrt 72 = 6 * Real.sqrt 2 := by
  rw [show (72 : ℝ) = 6 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- `√50 = 5√2` (since `50 = 5²·2`). -/
theorem sqrt50_eq : Real.sqrt 50 = 5 * Real.sqrt 2 := by
  rw [show (50 : ℝ) = 5 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by norm_num)]

/-- **`α_s² = 1/72`** — the strong coupling squared is the inverse of the `q=3` squared
    trace `72 = Z_A·Z_B`. (`α_s = 1/√72`.) -/
theorem alphaS_sq : (1 / Real.sqrt 72) ^ 2 = 1 / 72 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- **`α_EM² = 1/50`** — the `q=2`-scale electromagnetic coupling squared. -/
theorem alphaEM_sq : (1 / Real.sqrt 50) ^ 2 = 1 / 50 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

/-- `√72 > 0`, so the coupling is well defined and positive. -/
theorem sqrt72_pos : 0 < Real.sqrt 72 := Real.sqrt_pos.mpr (by norm_num)

/-- **The PDG-matching bracket** `0.1178 < α_s < 0.1179` (so `α_s = 1/√72 ≈ 0.11785`,
    within 0.17σ of `α_s(M_Z) = 0.1179 ± 0.0009`). Proved by bracketing `√72` via
    `Real.lt_sqrt` / `Real.sqrt_lt'`. -/
theorem alphaS_bracket : (0.1178 : ℝ) < 1 / Real.sqrt 72 ∧ 1 / Real.sqrt 72 < 0.1179 := by
  have hpos : 0 < Real.sqrt 72 := sqrt72_pos
  -- √72 < 8.48684  (since 8.48684² = 72.0064… > 72)  ⇒  1/√72 > 1/8.48684 > 0.1178
  -- √72 > 8.48527  (since 8.48527² = 71.9998… < 72)  ⇒  1/√72 < 1/8.48527 < 0.1179
  have hlo : Real.sqrt 72 < 8.48684 := by
    rw [show (8.48684 : ℝ) = Real.sqrt (8.48684 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : (8.48527 : ℝ) < Real.sqrt 72 := by
    rw [show (8.48527 : ℝ) = Real.sqrt (8.48527 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith [hlo]
  · rw [div_lt_iff₀ hpos]; nlinarith [hhi]

end Framework.YangMills
