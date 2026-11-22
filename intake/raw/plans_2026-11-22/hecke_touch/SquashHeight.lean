import RH_StoppedHole

/-!
# Squashing the zeros' heights

Deep RH for `χ` is `ψ₀(χ, x) = o(√x log x)` (`RH.ExplicitPull.PsiLittleO`). By the explicit formula `ψ₀(χ, x)` is minus the
sum of `x^ρ/ρ` over the zeros up to a height `T`, with an error `O(x log²(qxT)/T)`; for that error to be `o(√x log x)` the
zeros must be kept up to a height of about `√x log x`.

Squashing the height, two ways, under GRH for `χ`:
- cut at `H(x)`: the sum over the zeros of height at most `H(x)` is `o(√x log x)` whenever `log² H(x) = o(log x)`, from the
  outside tree's bound `Σ_{|γ| ≤ T} 1/|ρ| = O(log²(qT))` (`squash_littleO`);
- damp above `1/δ(x)`: the pixel flowed for time `δ(x)` tends to `0` whenever `δ(x) log x → ∞`, from
  `RH.StoppedHole.flowPix_bound` (`flow_squash`).
Deep RH is then a statement about the zeros between those heights and `√x log x`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SquashHeight

open Filter Topology GlobalTheory.Mem.An

/-- **The zero sum cut at a squashed height is below deep RH's scale**: for primitive `χ` with GRH and a height
`H(u) ≥ 2` with `log² H(u) / log u → 0`, `Σ_{|γ| ≤ H(u)} u^ρ/ρ = o(√u log u)`. On the deep RH route: deep RH holds for the
zeros below `exp(o(√log u))`; what is left of it is the zeros above. -/
theorem squash_littleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (H : ℝ → ℝ) (hH2 : ∀ᶠ u in atTop, 2 ≤ H u)
    (hH : Tendsto (fun u => Real.log (H u) ^ 2 / Real.log u) atTop (𝓝 0)) :
    Tendsto (fun u => ‖zsum χ 0 (H u) (fun ρ => (u : ℂ) ^ ρ / ρ)‖ / (Real.sqrt u * Real.log u)) atTop (𝓝 0) := by
  obtain ⟨C₂, hC₂, h₂⟩ := GlobalTheory.ExplicitFormulaRight.recip_bound
  set A : ℝ := C₂ * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) + 2 * C₂ * Real.log q ^ 2 with hA
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlim : Tendsto (fun u => A / Real.log u + 2 * C₂ * (Real.log (H u) ^ 2 / Real.log u)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u => A / Real.log u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa using h1.add (hH.const_mul (2 * C₂))
  refine squeeze_zero' ((eventually_gt_atTop 1).mono fun u hu =>
    div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hu.le))) ?_ hlim
  filter_upwards [hH2, eventually_gt_atTop 1] with u hHu hu
  have hu0 : 0 < u := by linarith
  have hS : 0 < Real.sqrt u := Real.sqrt_pos.2 hu0
  have hl : 0 < Real.log u := Real.log_pos hu
  have hz := RH.ExplicitPull.norm_zsum_grh χ hG u (H u) hu0
  have hR := (h₂ q χ hχ (H u) hHu).2
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlH : 0 ≤ Real.log (H u) := Real.log_nonneg (by linarith)
  have hsplit : Real.log (q * H u) ^ 2 ≤ 2 * Real.log q ^ 2 + 2 * Real.log (H u) ^ 2 := by
    rw [Real.log_mul (by linarith) (by linarith)]
    nlinarith [sq_nonneg (Real.log q - Real.log (H u))]
  have hRb : zsumR χ 0 (H u) (fun ρ => 1 / ‖ρ‖) ≤ A + 2 * C₂ * Real.log (H u) ^ 2 := by
    rw [hA]; nlinarith [mul_le_mul_of_nonneg_left hsplit hC₂.le]
  rw [div_le_iff₀ (mul_pos hS hl)]
  calc ‖zsum χ 0 (H u) (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ Real.sqrt u * zsumR χ 0 (H u) (fun ρ => 1 / ‖ρ‖) := hz
    _ ≤ Real.sqrt u * (A + 2 * C₂ * Real.log (H u) ^ 2) := mul_le_mul_of_nonneg_left hRb hS.le
    _ = (A / Real.log u + 2 * C₂ * (Real.log (H u) ^ 2 / Real.log u)) * (Real.sqrt u * Real.log u) := by
        field_simp

/-- **Damping the heights above `1/δ(x)`**: for primitive `χ` with GRH and a flow time `δ(x) ∈ (0, 1]` with
`δ(x) log x → ∞`, the pixel flowed for time `δ(x)` tends to `0`. On the deep RH route: `UniformStop` asks this for every
`δ(x) ∈ (0, 1]`, down to `δ(x) log x` bounded, where the damping lets through the zeros up to height `log x` and beyond. -/
theorem flow_squash {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (δ : ℝ → ℝ) (hδ0 : ∀ᶠ x in atTop, 0 < δ x ∧ δ x ≤ 1)
    (hδ : Tendsto (fun x => δ x * Real.log x) atTop atTop) :
    Tendsto (fun x => ‖RH.StoppedHole.flowPix χ (δ x) x‖) atTop (𝓝 0) := by
  obtain ⟨K, hK0, hK⟩ := RH.StoppedHole.flowPix_bound χ hχ hG
  have hlim : Tendsto (fun x => K / (δ x * Real.log x)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hδ
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hlim
  filter_upwards [hδ0, eventually_ge_atTop (Real.exp 1)] with x hx hxe
  exact hK (δ x) x hx.1 hx.2 hxe

end RH.SquashHeight
