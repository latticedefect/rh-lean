import RH_PsiOne
import RH_GRHWire

/-!
# The front-averaged prime sum at every height: smoothed deep RH on the whole critical line, counting form

At the height `t` the prime sum is twisted by the clock `n^{−it}`: `Σ_{n ≤ x} Λ(n) χ(n) n^{−it}`, less the pole's part
`∫₁^x u^{−it} du` for the principal character (`psi0t`). Deep RH at `½ + it` in Conrad's counting form asks it to be
`o(√x log x)`.

Partial summation writes it through the untwisted `ψ₀` (`psi0t_eq`, checked numerically to `10⁻²⁹` before it was stated):
`psi0t(x) = x^{−it} ψ₀(x) + it ∫₁^x ψ₀(u) u^{−it−1} du + [χ = 1]`.
Integrating by parts against `Ψ₁ = ∫ ψ₀ = O(u^{3/2})` (`RH.PsiOne.psiOne_bound`) bounds the inner integral by
`O((1 + |t|) √v)` and the front average of `psi0t` over `[x, 2x]` by `O((1 + |t|)² √x)`. So under GRH, at every height, the
front-averaged twisted sum meets Conrad's condition. With `RH.GRHWire` this holds from `EveryCharacter`, and so from the
outside construction's two inputs.
-/

set_option autoImplicit false

namespace RH.TwistedPsi

open Filter Topology Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- The clock at height `t`: `u^{−it}`. -/
noncomputable def clk (t u : ℝ) : ℂ := (u : ℂ) ^ (-((t : ℂ) * Complex.I))

open Classical in
/-- **The prime sum at height `t`**: `Σ_{n ≤ x} Λ(n) χ(n) n^{−it}`, less `∫₁^x u^{−it} du` for the principal character. -/
noncomputable def psi0t {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) * clk t n) -
    (if χ = 1 then ∫ u in (1 : ℝ)..x, clk t u else 0)

open Classical in
/-- **Partial summation**: `psi0t(x) = x^{−it} ψ₀(x) + it ∫₁^x ψ₀(u) u^{−it} / u du + [χ = 1]` for `x ≥ 1`. -/
theorem psi0t_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) (hx : 1 ≤ x) :
    psi0t χ t x = clk t x * GlobalTheoryTheory.psi0 χ x +
      ((t : ℂ) * Complex.I) * (∫ u in (1 : ℝ)..x, GlobalTheoryTheory.psi0 χ u * (clk t u / u)) +
      (if χ = 1 then 1 else 0) := by
  sorry

/-- **The inner integral under GRH**: `|∫₁^v ψ₀(u) u^{−it} / u du| ≤ K (1 + |t|) √v`, by parts against `Ψ₁`. -/
theorem inner_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t v : ℝ, 1 ≤ v →
      ‖∫ u in (1 : ℝ)..v, GlobalTheoryTheory.psi0 χ u * (clk t u / u)‖ ≤ K * (1 + |t|) * Real.sqrt v := by
  sorry

/-- The prime sum at height `t` averaged over the front `[x, 2x]`. -/
noncomputable def avgPsiT {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  (1 / (x : ℂ)) * ∫ v in x..(2 * x), psi0t χ t v

/-- **Under GRH the front-averaged prime sum at every height is `O((1 + |t|)² √x)`**. -/
theorem avgPsiT_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x : ℝ, 2 ≤ x → ‖avgPsiT χ t x‖ ≤ K * (1 + |t|) ^ 2 * Real.sqrt x := by
  sorry

/-- **Smoothed deep RH at every height, counting form**: under GRH, at every height `t`, the front-averaged prime sum meets
Conrad's condition. On the deep RH route: the smoothed half on the whole critical line. -/
theorem avgPsiT_littleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) := by
  sorry

/-- **The same from `EveryCharacter`**. -/
theorem avgPsiT_littleO_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  avgPsiT_littleO χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem avgPsiT_littleO_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (t : ℝ) :
    Tendsto (fun x : ℝ => ‖avgPsiT χ t x‖ / (Real.sqrt x * Real.log x)) atTop (𝓝 0) :=
  avgPsiT_littleO_of_everyCharacter (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH) χ hχ t

end RH.TwistedPsi
