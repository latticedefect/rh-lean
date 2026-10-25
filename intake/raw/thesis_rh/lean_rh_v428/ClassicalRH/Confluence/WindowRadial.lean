import ClassicalRH.Confluence.StabilityTheorem
import SpherePacking.ForMathlib.RadialSchwartz.OneSided

/-!
# `WindowRadial` — a window lifts to a radial Schwartz function (DRAFT, unratified)

**Status: statement proposal, awaiting ratification.** Not wired into `Confluence.lean`.

For `g : ℝ → ℝ` and `x : ℝ` with `StabilityTheorem.IsWindow x g` (smooth, even, compactly
supported in `[−(log x)/2, (log x)/2]`), this module builds the radial Schwartz function
`v ↦ g(‖v‖²)` on any real inner-product space `F`, as a pure application of the package's
rank-generic bridge `RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg`
(`SpherePacking.ForMathlib.RadialSchwartz.OneSided`).

The one new piece of mathematics is the hypothesis discharge: a window's smoothness
(`IsWindow.smooth`) and finite support (`IsWindow.support`) together imply the bridge's
one-sided Schwartz-decay hypothesis on the complex lift `r ↦ (g r : ℂ)` — because a smooth,
compactly supported function's iterated derivatives are themselves compactly supported
(`HasCompactSupport.iteratedFDeriv`), so `‖x‖^k * ‖iteratedFDeriv ℝ n f x‖` is a continuous,
compactly supported function of `x` and hence bounded
(`Continuous.bounded_above_of_compact_support`) — no decay estimate is needed, only the
finite support already carried by `IsWindow`.
-/

namespace ClassicalRH.Confluence.WindowRadial

open SchwartzMap

/-- The complex lift of a real window profile — the argument
`RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg` is applied to. -/
def windowProfile (g : ℝ → ℝ) : ℝ → ℂ := fun r => (g r : ℂ)

/-- A window's profile is smooth: `r ↦ (g r : ℂ)` is `Complex.ofRealCLM ∘ g`, a
continuous-linear-map post-composition of the window's own smoothness
(`StabilityTheorem.IsWindow.smooth`). -/
theorem windowProfile_contDiff {x : ℝ} {g : ℝ → ℝ} (hg : StabilityTheorem.IsWindow x g) :
    ContDiff ℝ (⊤ : ℕ∞) (windowProfile g) := by
  have h := Complex.ofRealCLM.contDiff.comp hg.smooth
  simpa [windowProfile, Function.comp_def] using h

/-- **The hypothesis-discharge lemma**: a window's smoothness and finite support
(`StabilityTheorem.IsWindow`) imply the bridge's one-sided Schwartz-decay hypothesis on the
complex lift. The mechanism is pure compact support: the profile is compactly supported
(`IsWindow.support` bounds it inside `[−(log x)/2, (log x)/2]`), so every iterated derivative
is too (`HasCompactSupport.iteratedFDeriv`), so the weighted norm `‖x‖^k * ‖deriv‖` is a
continuous compactly-supported function of `x` and therefore bounded
(`Continuous.bounded_above_of_compact_support`) — no genuine decay estimate is needed. -/
theorem windowProfile_decay {x : ℝ} {g : ℝ → ℝ} (hg : StabilityTheorem.IsWindow x g) :
    ∀ (k n : ℕ), ∃ C, ∀ r : ℝ, 0 ≤ r →
      ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖ ≤ C := by
  intro k n
  -- the profile's support lies in `[−(log x)/2, (log x)/2]`, hence is compact
  have hsupp : Function.support (windowProfile g) ⊆ Set.Icc (-(Real.log x / 2)) (Real.log x / 2) := by
    intro w hw
    simp only [Function.mem_support, windowProfile, ne_eq] at hw
    rw [Set.mem_Icc, ← abs_le]
    by_contra hcon
    push_neg at hcon
    exact hw (by exact_mod_cast hg.support w hcon)
  have hcompact : HasCompactSupport (windowProfile g) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  -- iterated derivatives of a compactly supported smooth function are compactly supported
  have hderiv_compact : HasCompactSupport (iteratedFDeriv ℝ n (windowProfile g)) :=
    hcompact.iteratedFDeriv n
  have hnorm_compact : HasCompactSupport (fun r => ‖iteratedFDeriv ℝ n (windowProfile g) r‖) :=
    hasCompactSupport_norm_iff.mpr hderiv_compact
  have hn : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by
    exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)
  have hderiv_cont : Continuous fun r : ℝ => iteratedFDeriv ℝ n (windowProfile g) r :=
    (windowProfile_contDiff hg).continuous_iteratedFDeriv hn
  have hprod_cont :
      Continuous fun r : ℝ => ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖ :=
    (continuous_norm.pow k).mul (continuous_norm.comp hderiv_cont)
  have hprod_compact :
      HasCompactSupport (fun r : ℝ => ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖) := by
    have h := hnorm_compact.mul_left (f := fun r : ℝ => ‖r‖ ^ k)
    simpa using h
  obtain ⟨C, hC⟩ := hprod_cont.bounded_above_of_compact_support hprod_compact
  refine ⟨C, fun r _ => ?_⟩
  have hnonneg : 0 ≤ ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖ := by positivity
  calc ‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖
      = ‖‖r‖ ^ k * ‖iteratedFDeriv ℝ n (windowProfile g) r‖‖ := (Real.norm_of_nonneg hnonneg).symm
    _ ≤ C := hC r

/-- **`windowToRadial`**: a window at level `x` lifts to a radial Schwartz function on any
real inner-product space `F`, via `v ↦ g(‖v‖²)` — pure application of the package's
rank-generic bridge, discharged by `windowProfile_contDiff` / `windowProfile_decay`. -/
noncomputable def windowToRadial {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : ℝ) (g : ℝ → ℝ) (hg : StabilityTheorem.IsWindow x g) : 𝓢(F, ℂ) :=
  RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg (F := F)
    (windowProfile g) (windowProfile_contDiff hg) (windowProfile_decay hg)

/-- Pointwise evaluation: `windowToRadial` really is `v ↦ g(‖v‖²)`, by the package's own
`_apply` lemma for the bridge construction. -/
@[simp] theorem windowToRadial_apply {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : ℝ) (g : ℝ → ℝ) (hg : StabilityTheorem.IsWindow x g) (v : F) :
    windowToRadial (F := F) x g hg v = (g (‖v‖ ^ 2) : ℂ) := by
  simp [windowToRadial, windowProfile,
    RadialSchwartz.Bridge.schwartzMap_norm_sq_of_contDiff_decay_nonneg_apply]

end ClassicalRH.Confluence.WindowRadial
