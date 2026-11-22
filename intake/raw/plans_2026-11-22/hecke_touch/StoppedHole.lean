import RH_DeepEquiv

/-!
# The stopped hole: deep RH as the flip's fixed point of the flow

Deep RH's one term is the pixel `P(v) = ψ₀(v) v^{−½}/log v` (`RH.DeepEquiv`: the sharp Euler product converges iff
`|P| → 0`). Flowing it for time `δ` means averaging it over the front `[x, (1 + δ) x]` (`flowPix`). Flipping the flow's direction
sends `δ` to `−δ` and fixes only `δ = 0`, where no time flows: the pixel itself, the stopped (extremal) hole.

- `flowPix_bound`: for every flow time `δ ∈ (0, 1]`, under GRH, `|flowPix δ x| ≤ K/(δ log x)`, so each flowed pixel tends to 0
  (`flowPix_tendsto_fixed`). The bound has `1/δ` in it and says nothing as the hole stops.
- `psiLittleO_iff_uniformStop`: `ψ₀(x, χ) = o(√x log x)` iff the flowed pixels tend to 0 uniformly in `δ ∈ (0, 1]`. One
  direction averages a small function. The other lets `δ → 0⁺`, where `flowPix δ x → P(x)` because `ψ₀` is right-continuous
  (`flowPix_tendsto_pix`).
- `deepRH_iff_uniformStop`: deep RH in Euler product form, everywhere on the line, for every primitive character, is the
  uniform stop for every primitive character, from `EveryCharacter` and from the outside construction's two inputs.
-/

set_option autoImplicit false

namespace RH.StoppedHole

open Filter Topology RH.ZeroDist RH.IntegralConv RH.EulerLog RH.DeepEquiv Formalism.BasicNotions Formalism.MainNotions
  GlobalTheory.Fc

/-- **The pixel**: deep RH's one term at height 0, `ψ₀(v) v^{−½}/log v`. -/
noncomputable def pix {q : ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ) : ℂ := GlobalTheoryTheory.psi0 χ v * Gw 0 v

/-- **The pixel flowed for time `δ`**: its average over the front `[x, (1 + δ) x]`. -/
noncomputable def flowPix {q : ℕ} (χ : DirichletCharacter ℂ q) (δ x : ℝ) : ℂ :=
  (1 / ((δ * x : ℝ) : ℂ)) * ∫ v in x..((1 + δ) * x), pix χ v

/-- **The stopped hole**: the flowed pixels tend to 0 uniformly in the flow time `δ ∈ (0, 1]`. -/
def UniformStop {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ‖flowPix χ δ x‖ ≤ ε

/-- The pixel's size: `|P(v)| = |ψ₀(v)|/(√v log v)` for `v > 1`. -/
theorem pix_norm {q : ℕ} (χ : DirichletCharacter ℂ q) {v : ℝ} (hv : 1 < v) :
    ‖pix χ v‖ = ‖GlobalTheoryTheory.psi0 χ v‖ / (Real.sqrt v * Real.log v) :=
  boundary_norm χ 0 hv

/-- **As the flow time goes to 0 the flowed pixel is the pixel**: `flowPix δ x → P(x)` as `δ → 0⁺`, for `x > 1` (`ψ₀` is
right-continuous). -/
theorem flowPix_tendsto_pix {q : ℕ} (χ : DirichletCharacter ℂ q) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun δ : ℝ => flowPix χ δ x) (𝓝[>] 0) (𝓝 (pix χ x)) := by
  sorry

/-- **Deep RH is the stopped hole**: `ψ₀(x, χ) = o(√x log x)` iff the flowed pixels tend to 0 uniformly in the flow time. On
the deep RH route: the one open statement, read as the uniform limit at the flip's fixed point. -/
theorem psiLittleO_iff_uniformStop {q : ℕ} (χ : DirichletCharacter ℂ q) :
    RH.ExplicitPull.PsiLittleO χ ↔ UniformStop χ := by
  sorry

/-- **Every flowed pixel tends to 0 under GRH, with the price `1/δ`**: `|flowPix δ x| ≤ K/(δ log x)` for `δ ∈ (0, 1]` and
`x ≥ e`. -/
theorem flowPix_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ x : ℝ, 0 < δ → δ ≤ 1 → Real.exp 1 ≤ x → ‖flowPix χ δ x‖ ≤ K / (δ * Real.log x) := by
  sorry

/-- **For a fixed flow time the flowed pixel tends to 0 under GRH.** -/
theorem flowPix_tendsto_fixed {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Tendsto (fun x : ℝ => flowPix χ δ x) atTop (𝓝 0) := by
  sorry

/-- **Deep RH everywhere on the line is the stopped hole for every primitive character**: under `EveryCharacter`, the sharp
Euler product converges at every non-zero point of the line for every primitive character iff every primitive character's
flowed pixels tend to 0 uniformly in the flow time. -/
theorem deepRH_iff_uniformStop (h : RH.AlpoClose.EveryCharacter) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → UniformStop χ) := by
  rw [deepRH_iff h]
  exact ⟨fun hD q _ χ hχ => (psiLittleO_iff_uniformStop χ).1 (hD q χ hχ),
    fun hU q _ χ hχ => (psiLittleO_iff_uniformStop χ).2 (hU q χ hχ)⟩

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem deepRH_iff_uniformStop_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → UniformStop χ) :=
  deepRH_iff_uniformStop (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH)

end RH.StoppedHole
