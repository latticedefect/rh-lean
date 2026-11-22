import RH_EulerLog

/-!
# Deep RH reduced to one statement per character

For a primitive `χ` under GRH, at every point `½ + it` of the critical line where `L(½ + it, χ) ≠ 0`, the sharp Euler log
(truncated at the prime powers `n ≤ x`) converges if and only if `ψ₀(x, χ) = o(√x log x)` (`RH.ExplicitPull.PsiLittleO χ`).
- `RH.EulerLog.eulerLog_eq`: the Euler log is the boundary term `ψ₀(x) x^{−s}/log x`, plus `J(x)`, plus a constant.
- `RH.IntegralConv.Jint_tendsto`: `J` converges.
- `|ψ₀(x) x^{−s}/log x| = |ψ₀(x)|/(√x log x)` for every `t`.
- If the boundary term converges at all, its front average has the same limit; `RH.EulerLog.avg_boundary_tendsto` says that
  average tends to 0, so the limit is 0.

The condition does not involve `t`, so deep RH for `χ` at one non-zero point of the line is deep RH at all of them
(`sharpEuler_height_independent`). Every primitive `χ` has such a point (`exists_ne_zero_on_line`, from the outside tree's
finiteness of the zeros in a window). So deep RH in Euler product form, everywhere on the line and for every primitive
character, is the single statement `DeepRHPrimitive` (`deepRH_iff`), from GRH, from `EveryCharacter`, and from the outside
construction's two inputs.
-/

set_option autoImplicit false

namespace RH.DeepEquiv

open Filter Topology RH.ZeroDist RH.IntegralConv RH.EulerLog GlobalTheory.Mem.An Formalism.BasicNotions
  Formalism.MainNotions GlobalTheory.Fc

/-- **The sharp Euler product converges at `½ + it`**: the Euler log truncated at the prime powers `n ≤ x` has a limit. -/
def SharpEuler {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) : Prop :=
  ∃ ℓ : ℂ, Tendsto (eulerLog χ t) atTop (𝓝 ℓ)

/-- **Deep RH for every primitive character, in Conrad's counting form**: `ψ₀(x, χ) = o(√x log x)` for every primitive `χ`.
On the deep RH route: the one open statement. -/
def DeepRHPrimitive : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → RH.ExplicitPull.PsiLittleO χ

/-- **The boundary term's size does not depend on the height**: `|ψ₀(x) x^{−s}/log x| = |ψ₀(x)|/(√x log x)` for `x > 1`. -/
theorem boundary_norm {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) {x : ℝ} (hx : 1 < x) :
    ‖GlobalTheoryTheory.psi0 χ x * Gw t x‖ = ‖GlobalTheoryTheory.psi0 χ x‖ / (Real.sqrt x * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx
  have hr : x ^ (-(1 : ℝ) / 2) = (Real.sqrt x)⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow]
  rw [norm_mul, norm_Gw t hx, hr]
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  field_simp

/-- **The boundary term tends to 0 iff `PsiLittleO`**, at every height. -/
theorem tendsto_boundary_iff {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Tendsto (fun x : ℝ => GlobalTheoryTheory.psi0 χ x * Gw t x) atTop (𝓝 0) ↔ RH.ExplicitPull.PsiLittleO χ := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  unfold RH.ExplicitPull.PsiLittleO
  refine tendsto_congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact boundary_norm χ t hx

/-- **Deep RH at `½ + it` is `PsiLittleO`**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, the sharp Euler product
converges at `½ + it` iff `ψ₀(x, χ) = o(√x log x)`. On the deep RH route: the door from the one open statement to deep RH in
Euler product form, and back. -/
theorem sharpEuler_iff_psiLittleO {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    SharpEuler χ t ↔ RH.ExplicitPull.PsiLittleO χ := by
  classical
  obtain ⟨J, hJ⟩ := Jint_tendsto χ hχ hG t hz
  set c : ℂ := if χ = 1 then (2 : ℂ) ^ (1 - sPt t) / (Real.log 2 : ℂ) else 0 with hc
  have heq : ∀ᶠ x in atTop, eulerLog χ t x = GlobalTheoryTheory.psi0 χ x * Gw t x + Jint χ t x + c := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    rw [eulerLog_eq χ t x hx, hc]
    congr 1
    split_ifs <;> rfl
  constructor
  · rintro ⟨ℓ, hℓ⟩
    have hB : Tendsto (fun x : ℝ => GlobalTheoryTheory.psi0 χ x * Gw t x) atTop (𝓝 (ℓ - J - c)) := by
      refine ((hℓ.sub hJ).sub tendsto_const_nhds).congr' ?_
      filter_upwards [heq] with x hx
      rw [hx]; ring
    have hint : ∀ x : ℝ, 2 ≤ x →
        IntervalIntegrable (fun v => GlobalTheoryTheory.psi0 χ v * Gw t v) MeasureTheory.volume x (2 * x) := by
      intro x hx
      refine (RH.SmoothedPsi.psi0_intervalIntegrable χ x (2 * x)).mul_continuousOn (continuousOn_Gw t ?_)
      intro u hu
      rw [Set.uIcc_of_le (by linarith)] at hu
      linarith [hu.1]
    have havg := avg_tendsto_of_tendsto hB hint
    have h0 := tendsto_nhds_unique havg (avg_boundary_tendsto χ hχ hG t)
    rw [← tendsto_boundary_iff χ t, ← h0]
    exact hB
  · intro h
    have hB := (tendsto_boundary_iff χ t).2 h
    refine ⟨0 + J + c, ((hB.add hJ).add tendsto_const_nhds).congr' ?_⟩
    filter_upwards [heq] with x hx
    rw [hx]

/-- **Every primitive `χ` has a point of the critical line that is not a zero**: some `t ∈ [0, 1]` has
`L(½ + it, χ) ≠ 0`, because the zeros with `|Im ρ| ≤ 1` are finitely many (the outside tree's
`GlobalTheory.ExplicitFormulaRight.zfin`). -/
theorem exists_ne_zero_on_line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ t : ℝ, DirichletCharacter.LFunction χ (sPt t) ≠ 0 := by
  by_contra h
  simp only [not_exists, ne_eq, not_not] at h
  have hfin := GlobalTheory.ExplicitFormulaRight.zfin χ 0 1
  have hsub : (fun t : ℝ => sPt t) '' Set.Icc 0 1 ⊆ zerosIn χ 0 1 := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨by norm_num [sPt], by norm_num [sPt], ?_, h t⟩
    simp [sPt, abs_of_nonneg ht0, ht1]
  have hinj : Set.InjOn (fun t : ℝ => sPt t) (Set.Icc 0 1) := by
    intro a _ b _ hab
    have := congrArg Complex.im hab
    simpa [sPt] using this
  have hfin' : (Set.Icc (0 : ℝ) 1).Finite := (hfin.subset hsub).of_finite_image hinj
  exact (Set.Icc_infinite (show (0 : ℝ) < 1 by norm_num)) hfin'

/-- **Deep RH does not depend on the height**: for a primitive `χ` with GRH, the sharp Euler product converges at one non-zero
point of the line iff it converges at any other. -/
theorem sharpEuler_height_independent {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) {t t' : ℝ} (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0)
    (hz' : DirichletCharacter.LFunction χ (sPt t') ≠ 0) : SharpEuler χ t ↔ SharpEuler χ t' :=
  (sharpEuler_iff_psiLittleO χ hχ hG t hz).trans (sharpEuler_iff_psiLittleO χ hχ hG t' hz').symm

/-- **Deep RH everywhere on the line is the one statement**: under `EveryCharacter`, the sharp Euler product converges at
every non-zero point of the critical line for every primitive character iff `DeepRHPrimitive`. On the deep RH route: deep RH
in Euler product form, reduced from the outside tree's GRH to `ψ₀(x, χ) = o(√x log x)`. -/
theorem deepRH_iff (h : RH.AlpoClose.EveryCharacter) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔ DeepRHPrimitive := by
  constructor
  · intro hE q _ χ hχ
    obtain ⟨t, ht⟩ := exists_ne_zero_on_line χ
    exact (sharpEuler_iff_psiLittleO χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t ht).1 (hE q χ hχ t ht)
  · intro hD q _ χ hχ t ht
    exact (sharpEuler_iff_psiLittleO χ hχ (RH.GRHWire.grhChi_of_everyCharacter h χ hχ) t ht).2 (hD q χ hχ)

/-- **The same from the outside construction's two inputs**, through the compiled `TopShape` door. -/
theorem deepRH_iff_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (hH : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
      DirichletCharacter.LFunction χ (sPt t) ≠ 0 → SharpEuler χ t) ↔ DeepRHPrimitive :=
  deepRH_iff (RH.AlpoTopShape.everyCharacter_of_vWin_hyps hV hH)

end RH.DeepEquiv
