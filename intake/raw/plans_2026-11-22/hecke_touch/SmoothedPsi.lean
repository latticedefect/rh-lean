import RH_ZeroSq

/-!
# The front-averaged prime sum under GRH: smoothed deep RH at the centre, counting form

`ψ₀(χ, u) = Σ_{n ≤ u} Λ(n)χ(n)` (less `u` for the principal character). Deep RH for `χ` in Conrad's counting form is
`ψ₀(χ, u) = o(√u log u)` (`RH.ExplicitPull.PsiLittleO`). GRH gives only `O(√u log² u)` (`RH.ExplicitPull.psi_grh_bound`).

Averaging over the front `u ∈ [x, 2x]`, as `RH.FrontWave` does on the tower, changes this. The outside tree's explicit formula
at the fixed height `T = x` holds for every `u` in the window. The zero sum integrates exactly,
`∫ₓ^{2x} u^ρ du = ((2x)^{ρ+1} − x^{ρ+1})/(ρ + 1)`, which gains a factor `1/|ρ + 1|`. Under GRH it is then at most
`4 x √x Σ 1/(|ρ| |ρ + 1|)`, bounded at every height (`RH.ZeroSq.zsumR_recip_sq_le`). So the front-averaged `ψ₀` is `O(√x)`,
and it satisfies deep RH's condition.
-/

set_option autoImplicit false

namespace RH.SmoothedPsi

open GlobalTheory.Mem.An Filter Topology

/-- The prime sum averaged over the front `[x, 2x]`: `(1/x) ∫ₓ^{2x} ψ₀(χ, u) du`. -/
noncomputable def avgPsi {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ u in x..(2 * x), Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u

/-- `ψ₀(χ, ·)` is integrable on every interval: it is a step function minus a line. -/
theorem psi0_intervalIntegrable {q : ℕ} (χ : DirichletCharacter ℂ q) (a b : ℝ) :
    IntervalIntegrable (fun u => Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u) MeasureTheory.volume a b := by
  sorry

/-- **The explicit formula on the window, at the fixed height `x`**: for `x ≥ 2` and `x ≤ u ≤ 2x`,
`|ψ₀(χ, u) + Σ_{|γ| ≤ x} u^ρ/ρ| ≤ C (2 log²(2q x²) + log(2qx) + Σ_{|γ| ≤ 1} 1/|ρ|)`, from the outside tree's
`explicit_formula_closed` at `T = x`. -/
theorem window_formula : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ x u : ℝ, 2 ≤ x → x ≤ u → u ≤ 2 * x →
      ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u + zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤
        C * (2 * Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) + zsumR χ 0 1 (fun ρ => 1 / ‖ρ‖)) := by
  sorry

/-- **The zero sum integrates exactly over the window**:
`∫ₓ^{2x} Σ_{|γ| ≤ x} u^ρ/ρ du = Σ_{|γ| ≤ x} ((2x)^{ρ+1} − x^{ρ+1})/(ρ (ρ + 1))`. -/
theorem integral_zsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 0 < x) :
    ∫ u in x..(2 * x), zsum χ 0 x (fun ρ => (u : ℂ) ^ ρ / ρ) =
      zsum χ 0 x (fun ρ => (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1))) := by
  sorry

/-- **Its size under GRH**: `|Σ_{|γ| ≤ x} ((2x)^{ρ+1} − x^{ρ+1})/(ρ (ρ + 1))| ≤ 4 x √x Σ_{|γ| ≤ x} 1/(|ρ| |ρ + 1|)`. -/
theorem norm_integrated_zsum_grh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : RH.ExplicitPull.GRHChi χ)
    (x : ℝ) (hx : 0 < x) :
    ‖zsum χ 0 x (fun ρ => (((2 * x : ℝ) : ℂ) ^ (ρ + 1) - (x : ℂ) ^ (ρ + 1)) / (ρ * (ρ + 1)))‖ ≤
      4 * x * Real.sqrt x * zsumR χ 0 x (fun ρ => 1 / (‖ρ‖ * ‖ρ + 1‖)) := by
  sorry

/-- **Under GRH the front-averaged prime sum is `O(√x)`**: for every primitive `χ` mod `q` with GRH and every `x ≥ 2`,
`|(1/x) ∫ₓ^{2x} ψ₀(χ, u) du| ≤ C (√x (log(3q) + 1) + log²(2q x²) + log(2qx) + q² log²(3q))`. On the deep RH route: the
smoothed counterpart of `psi_grh_bound`, with `√x` in place of `√x log² x`. -/
theorem avgPsi_grh_bound : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    RH.ExplicitPull.GRHChi χ → ∀ x : ℝ, 2 ≤ x →
      ‖avgPsi χ x‖ ≤ C * (Real.sqrt x * (Real.log (3 * q) + 1) + Real.log (2 * q * x * x) ^ 2 + Real.log (2 * q * x) +
        (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  sorry

/-- **Smoothed deep RH at the centre, in counting form**: under GRH, the front-averaged prime sum satisfies Conrad's
condition, `|(1/x) ∫ₓ^{2x} ψ₀(χ, u) du| / (√x log x) → 0`. On the deep RH route: the smoothed half of deep RH for `χ`, from
GRH; the sharp half is `RH.ExplicitPull.PsiLittleO`. -/
theorem avgPsi_littleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    Tendsto (fun x : ℝ => ‖avgPsi χ x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) := by
  sorry

end RH.SmoothedPsi
