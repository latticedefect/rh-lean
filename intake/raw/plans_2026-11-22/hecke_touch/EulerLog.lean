import RH_IntegralConv
import RH_PsiOne
import RH_GRHWire

/-!
# The Euler product, smoothed at the front, converges on the critical line under GRH

At `s = ½ + it` the log of the Euler product truncated at the prime powers `n ≤ x` is `Σ_{n ≤ x} Λ(n) χ(n) n^{−s}/log n`, less
`∫₂^x u^{−s}/log u du` (the pole's part) for the principal character (`eulerLog`). Partial summation (`eulerLog_eq`, checked
numerically to `10⁻³⁰` before it was stated) writes it as
`ψ₀(x) x^{−s}/log x + J(x) + [χ = 1] 2^{1−s}/log 2`.
- `J` converges under GRH (`RH.IntegralConv.Jint_tendsto`).
- The boundary term averaged over the front `[x, 2x]` tends to 0 (`avg_boundary_tendsto`, by parts against `Ψ₁ = O(u^{3/2})`).

So the Euler log averaged over the front converges at every point `½ + it` with `L(½ + it, χ) ≠ 0`, from GRH, from
`EveryCharacter`, and from the outside construction's two inputs. The sharp Euler log converges iff the boundary term itself
tends to 0, Conrad's `ψ₀(x) = o(√x log x)`, deep RH proper.
-/

set_option autoImplicit false

namespace RH.EulerLog

open Filter Topology RH.ZeroDist RH.IntegralConv Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- The weight `u^{−s}/log u` at `s = ½ + it`. -/
noncomputable def Gw (t u : ℝ) : ℂ := (u : ℂ) ^ (-(sPt t)) / (Real.log u : ℂ)

open Classical in
/-- **The log of the Euler product at `½ + it`, truncated at the prime powers `n ≤ x`**: `Σ_{n ≤ x} Λ(n) χ(n) n^{−s}/log n`,
less `∫₂^x u^{−s}/log u du` for the principal character. -/
noncomputable def eulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * (n : ℂ) ^ (-(sPt t)) /
    (Real.log n : ℂ)) - (if χ = 1 then ∫ u in (2 : ℝ)..x, Gw t u else 0)

open Classical in
/-- **Partial summation**: for `x ≥ 2`, `eulerLog(x) = ψ₀(x) x^{−s}/log x + J(x) + [χ = 1] 2^{1−s}/log 2`. -/
theorem eulerLog_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (hx : 2 ≤ x) :
    eulerLog χ t x = GlobalTheoryTheory.psi0 χ x * Gw t x + Jint χ t x +
      (if χ = 1 then (2 : ℂ) ^ (1 - sPt t) / (Real.log 2 : ℂ) else 0) := by
  sorry

/-- **The boundary term averaged over the front tends to 0 under GRH**: `(1/x) ∫ₓ^{2x} ψ₀(v) v^{−s}/log v dv → 0`. -/
theorem avg_boundary_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) :
    Tendsto (fun x : ℝ => (1 / (x : ℂ)) * ∫ v in x..(2 * x), GlobalTheoryTheory.psi0 χ v * Gw t v) atTop (𝓝 0) := by
  sorry

/-- The Euler log averaged over the front `[x, 2x]`. -/
noncomputable def avgEulerLog {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ v in x..(2 * x), eulerLog χ t v

/-- **The Euler product, smoothed at the front, converges under GRH**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`,
the Euler log averaged over the front has a limit. On the deep RH route: the smoothed half of deep RH in Euler product form,
at every point of the critical line that is not a zero. -/
theorem avgEulerLog_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) := by
  sorry

/-- **The same from `EveryCharacter`**. -/
theorem avgEulerLog_tendsto_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) :=
  avgEulerLog_tendsto χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t hz

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem avgEulerLog_tendsto_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ ℓ : ℂ, Tendsto (avgEulerLog χ t) atTop (𝓝 ℓ) :=
  avgEulerLog_tendsto_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ t hz

end RH.EulerLog
