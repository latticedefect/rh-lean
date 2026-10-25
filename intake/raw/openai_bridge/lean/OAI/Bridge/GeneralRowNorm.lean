import OAI.NumberTheory.DirichletL.Detector.LowReflectedLength

/-!
# OpenAI's compensated row norm in general geometry (2026-10-20)

OpenAI's `ProbeLowReflected.compensated_reflected_exponent_with_length` is the arithmetic core of the
compensated completed-row norm (paper `lem:probe-row-norm`). It is stated for their geometry: row
length `M' = 5/6 − 2d` and slot length `ℓ' = 1/6 − d`. Its first step is `T_d ≤ H − 3d`, which is
the identity `M' + ℓ' − 1 = −3d`, true only when `M + ℓ = 1`.

* `general_reflected_exponent`: the same bound for any row length `M` and slot length `ℓ` with
  `M + ℓ ≤ 1`, namely `M' + ((1 + 3ℓ' − 2M')/4)₊ + 40ε`. In OpenAI's geometry the positive part
  is `((d − 1/6)/4)₊ = 0` (`general_recovers_openai`).
* `long_dual_breaks_row_norm`: when `M + ℓ > 1` the bound fails. A dyad meeting every hypothesis
  (empty powerful part, all marks active `z_a = ℓ`, dual length `v = T_d = 2M + ℓ − 1`) has exponent
  at least `M + (M + ℓ − 1)`. So the low-side penalty is `(M + ℓ − 1)/2`, not `(M − 1)/2`.
-/

namespace OAI.Bridge.GeneralRowNorm

open SevenEighths.ProbeLowReflected SevenEighths.InverseTerminalWidths

/-- **The compensated row-norm exponent in general geometry.** Row length `M`, slot length `ℓ`,
rescaled length `d`, with `M + ℓ ≤ 1`. -/
theorem general_reflected_exponent (M ℓ d ell₀ O₀ H A₀ N₀ S₀ B₀ za v ell el θ ε : ℝ)
    (hML : M + ℓ ≤ 1) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hO : -ε ≤ O₀) (hH : H ≤ (M - 2 * d) - O₀ + ε)
    (hA : 2 * A₀ ≤ O₀ + ε) (hN : 0 ≤ N₀) (hNA : N₀ ≤ A₀)
    (hS : 0 ≤ S₀) (hB : 0 ≤ B₀) (hell : ell₀ ≤ ℓ - d + ε) (hz : za ≤ ell₀ + ε)
    (hv : -ε ≤ v) (hl : -ε ≤ ell) (he : -ε ≤ el) (hθ : |θ| ≤ ε)
    (hret : v + 3 * ell + el ≤ 2 * H + 2 * A₀ + 2 * za - 1 - ell₀ - θ - N₀ - 3 * B₀ + ε) :
    reflectedExponent O₀ H S₀ B₀ za v ell el
      (2 * H + 2 * A₀ + 2 * za - 1 - ell₀ - θ - N₀ - 3 * B₀) ≤
      (M - 2 * d) + max 0 ((1 + 3 * (ℓ - d) - 2 * (M - 2 * d)) / 4) + 40 * ε := by
  let Td := 2 * H + 2 * A₀ + 2 * za - 1 - ell₀ - θ - N₀ - 3 * B₀
  have hθlo : -ε ≤ θ := (abs_le.mp hθ).1
  have hθhi : θ ≤ ε := (abs_le.mp hθ).2
  have hpos := le_max_left 0 ((1 + 3 * (ℓ - d) - 2 * (M - 2 * d)) / 4)
  have hexc := le_max_right 0 ((1 + 3 * (ℓ - d) - 2 * (M - 2 * d)) / 4)
  have hTd : Td ≤ H - 3 * d + 6 * ε := by dsimp [Td]; linarith
  have hcol : v + ell ≤ H + 10 * ε := by dsimp [Td] at hTd; linarith
  have hmax : max H (v + ell) ≤ H + 10 * ε := max_le (by linarith) hcol
  have hk := le_max_left 0 (Td - v - 3 * ell - el)
  by_cases hu : hybridSaving v za = za
  · unfold reflectedExponent
    rw [hu]
    change O₀ / 2 + max H (v + ell) - S₀ - B₀ + za - za - ell - 2 * el / 3 -
      max 0 (Td - v - 3 * ell - el) / 2 ≤ _
    linarith
  · have hhalf := hybrid_half_with_error hv hε hu
    have hquarter := retained_kernel_quarter Td (v + 3 * ell + el)
    have hcharge : Td / 4 - 17 * ε / 12 ≤
        hybridSaving v za + ell + 2 * el / 3 + max 0 (Td - v - 3 * ell - el) / 2 := by
      have heq : Td - (v + 3 * ell + el) = Td - v - 3 * ell - el := by ring
      rw [heq] at hquarter
      linarith
    have hbound : reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤
        O₀ / 2 + H - S₀ - B₀ + za - Td / 4 + (10 + 17 / 12) * ε := by
      unfold reflectedExponent
      linarith
    change reflectedExponent O₀ H S₀ B₀ za v ell el Td ≤ _
    apply hbound.trans
    dsimp [Td]
    linarith

/-- In OpenAI's geometry (`M = 5/6`, `ℓ = 1/6`, `d ≤ 1/6`) the extra term vanishes, so the general
lemma gives back their `5/6 − 2d + 40ε`. -/
theorem general_recovers_openai {d : ℝ} (hd1 : d ≤ 1 / 6) :
    max 0 ((1 + 3 * ((1 / 6 : ℝ) - d) - 2 * (5 / 6 - 2 * d)) / 4) = 0 :=
  max_eq_left (by linarith)

/-- **The row-norm bound fails once `M + ℓ > 1`.** At `d = 0`, `ε = 0`, take an empty powerful
part, rows of full length `H = M`, all marks active `z_a = ℓ`, and dual length `v = T_d = 2M + ℓ − 1`.
Every hypothesis of `general_reflected_exponent` except `M + ℓ ≤ 1` holds, and the exponent is at
least `M + (M + ℓ − 1)`. -/
theorem long_dual_breaks_row_norm (M ℓ : ℝ) (hM : 0 ≤ M) (hML : 1 < M + ℓ) :
    let Td := 2 * M + 2 * 0 + 2 * ℓ - 1 - ℓ - 0 - 0 - 3 * 0
    -- the dual length is admissible: `0 ≤ v = T_d` and the retention gate `v ≤ T_d` holds
    (0 ≤ Td ∧ Td + 3 * 0 + 0 ≤ Td + 0) ∧
    M + (M + ℓ - 1) ≤ reflectedExponent 0 M 0 0 ℓ Td 0 0 Td := by
  intro Td
  have hTd : Td = 2 * M + ℓ - 1 := by dsimp [Td]; ring
  refine ⟨⟨by rw [hTd]; linarith, by linarith⟩, ?_⟩
  unfold reflectedExponent hybridSaving
  rw [hTd]
  have hmax : max M (2 * M + ℓ - 1 + 0) = 2 * M + ℓ - 1 := by
    rw [max_eq_right (show M ≤ 2 * M + ℓ - 1 + 0 by linarith)]; ring
  have hk : max 0 (2 * M + ℓ - 1 - (2 * M + ℓ - 1) - 3 * 0 - 0) = 0 := by norm_num
  have hmin : min (2 * M + ℓ - 1) (min ℓ ((2 * M + ℓ - 1 + ℓ) / 3)) ≤ ℓ :=
    (min_le_right _ _).trans (min_le_left _ _)
  rw [hmax, hk]
  linarith

/-- The low-side cost of that dyad: half the energy excess, at `d = 0`, is `(M + ℓ − 1)/2`. With the
paper's 31/36 design (`M = 1`, `ℓ = 1/3`) that is `1/6`, so the design sits at `31/36 + 1/6 = 37/36`. -/
theorem thirtyone_design_penalty :
    ((1 : ℝ) + 1 / 3 - 1) / 2 = 1 / 6 ∧ (31 / 36 : ℝ) + 1 / 6 = 37 / 36 := by norm_num

end OAI.Bridge.GeneralRowNorm

#print axioms OAI.Bridge.GeneralRowNorm.general_reflected_exponent
#print axioms OAI.Bridge.GeneralRowNorm.long_dual_breaks_row_norm
