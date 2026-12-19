import YMCentre.LogConvexGap
import YMCentre.Toy2D.L2Model
import YMCentre.Toy2D.CylinderCorr

/-!
# The 2D toy closes the decisive one-sided inequality (`YMCentre/Toy2D/Gap.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2 (compiled in scratch; see `logs/`). See `DESIGN.md` §3.

1. `OneSidedGramDecay S Ω D Δ` — the discrete-time analogue of `ScheduleOneSidedRPDecay`
   (`OSGapSchedule.lean:52`) / `ContinuumOneSidedDecay` (`OSGapConverter.lean:45`): same
   quantifier shape (`∀ ψ ∀ δ>0 ∃ K ∀ T₀ ∃ T₁ ≥ T₀ ∀ t ∈ [T₁, 2T₁]`), connected Gram value.
   `discrete_gap_of_oneSided` feeds it to `LogConvexGap.discrete_gap_of_windows`
   (`LogConvexGap.lean:131`) at rate `Δ − δ` and lets `δ → 0`.
2. `Toy2DOneSidedGramDecay β m` — the same inequality stated on the 2D `SU(2)` Wilson cylinder
   for every `L ≥ 1`, every extent `n ≥ t`, every centre-even character polynomial.
   `toy2D_oneSided`: it HOLDS with `m L = −L log ĉ₁`, `ĉ₁ = cHat β 2`.
3. `toy2D_vacuum_gap`: the converter instance — on `Ell2` with `S = diag(ĉ_j^L)`, the window
   hypothesis on `Dfin` is literally the cylinder Gram bound (`cylConnGram_eq` +
   `inner_toH_iterate`); conclusion `‖S^n φ‖ ≤ e^{-m L n} ‖φ‖` on `Ω^⊥`.
4. `toy2D_mass_lower`: `m L ≥ L (4/β)(1 − 2/β)` for every `β > 0`, `L ≥ 1`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open Filter Topology

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discrete one-sided RP Gram decay (toy analogue of the decisive interface). -/
def OneSidedGramDecay (S : E →L[ℝ] E) (Ω : E) (D : Set E) (Δ : ℝ) : Prop :=
  ∀ ψ ∈ D, ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℕ, ∃ T₁ ≥ T₀, ∀ t ∈ Set.Icc T₁ (2 * T₁),
    inner ℝ ψ (S^[t] ψ) - inner ℝ Ω ψ ^ 2 ≤ K * Real.exp (-((Δ - δ) * t))

theorem inner_iterate_add {S : E →L[ℝ] E} (hS : ∀ x y : E, inner ℝ (S x) y = inner ℝ x (S y))
    (ψ : E) (a : ℕ) : ∀ b : ℕ, inner ℝ (S^[a] ψ) (S^[b] ψ) = inner ℝ ψ (S^[a + b] ψ) := by
  induction a with
  | zero => intro b; simp
  | succ a ih =>
    intro b
    rw [Function.iterate_succ_apply', hS, ← Function.iterate_succ_apply' S b, ih (b + 1)]
    congr 2; omega

/-- **One-sided ⇒ gap** (discrete converter instance). -/
theorem discrete_gap_of_oneSided (Ω : E) {S : E →L[ℝ] E}
    (hS : ∀ x y : E, inner ℝ (S x) y = inner ℝ x (S y)) (hSΩ : S Ω = Ω) (D : Set E)
    (hDΩ : ∀ ψ ∈ D, inner ℝ Ω ψ = 0) (hDdense : ∀ φ, inner ℝ Ω φ = 0 → φ ∈ closure D) {Δ : ℝ}
    (h : OneSidedGramDecay S Ω D Δ) :
    ∀ (n : ℕ) (φ : E), inner ℝ Ω φ = 0 → ‖S^[n] φ‖ ≤ Real.exp (-Δ * n) * ‖φ‖ := by
  have hδ : ∀ δ > 0, ∀ (n : ℕ) (φ : E), inner ℝ Ω φ = 0 →
      ‖S^[n] φ‖ ≤ Real.exp (-(Δ - δ) * n) * ‖φ‖ := by
    intro δ hδ
    refine YMCentre.LogConvexGap.discrete_gap_of_windows Ω hS hSΩ D hDdense ?_
    intro ψ hψ
    obtain ⟨K, hK⟩ := h ψ hψ δ hδ
    refine ⟨K, fun s₀ => ?_⟩
    obtain ⟨T₁, hT₁, hw⟩ := hK s₀
    refine ⟨T₁, hT₁, ?_⟩
    have ht := hw (2 * T₁) ⟨by omega, le_rfl⟩
    rw [hDΩ ψ hψ, show 2 * T₁ = T₁ + T₁ by ring, ← inner_iterate_add hS,
      real_inner_self_eq_norm_sq] at ht
    calc ‖S^[T₁] ψ‖ ^ 2 ≤ K * Real.exp (-((Δ - δ) * ((T₁ + T₁ : ℕ) : ℝ))) := by simpa using ht
      _ = K * Real.exp (-(2 * (Δ - δ) * T₁)) := by push_cast; ring_nf
  intro n φ hφ
  have hc : Continuous fun δ : ℝ => Real.exp (-(Δ - δ) * n) * ‖φ‖ := by fun_prop
  have hlim : Tendsto (fun δ : ℝ => Real.exp (-(Δ - δ) * n) * ‖φ‖) (𝓝[>] 0)
      (𝓝 (Real.exp (-Δ * n) * ‖φ‖)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ' => hδ δ hδ' n φ hφ)

end Abstract

/-! ## The 2D toy -/

/-- `λ_j = ĉ_j^L = cHat β (2j) ^ L`. -/
def toyLam (L : ℕ) (β : ℝ) (j : ℕ) : ℝ := cHat β (2 * j) ^ L

theorem abs_toyLam_le (L : ℕ) {β : ℝ} (hβ : 0 < β) (j : ℕ) : |toyLam L β j| ≤ 1 := by
  rw [toyLam, abs_of_nonneg (pow_nonneg (cHat_pos hβ _).le L)]
  exact pow_le_one₀ (cHat_pos hβ _).le (cHat_even_le_one hβ j)

/-- The toy transfer operator on the centre-even sector. -/
def toyS (L : ℕ) {β : ℝ} (hβ : 0 < β) : Ell2 →L[ℝ] Ell2 :=
  diag (toyLam L β) (abs_toyLam_le L hβ)

/-- **Decisive one-sided inequality on the 2D `SU(2)` Wilson cylinder**: for every spatial
extent `L ≥ 1` and every time extent `n ≥ t`. -/
def Toy2DOneSidedGramDecay (β : ℝ) (m : ℕ → ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L] (a : ℕ →₀ ℝ), ∀ δ > 0, ∃ K : ℝ, ∀ T₀ : ℕ, ∃ T₁ ≥ T₀,
    ∀ t ∈ Set.Icc T₁ (2 * T₁), ∀ n ≥ t,
      cylConnGram L β n a t ≤ K * Real.exp (-((m L - δ) * t))

variable (H : OpenSU2CharacterStatements)
include H

/-- Clustering at the exact rate: `Gram ≤ (Σ_{j≥1} a_j²) ĉ₁^{L t}`. -/
theorem cylConnGram_le {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] (a : ℕ →₀ ℝ) {n t : ℕ}
    (ht : t ≤ n) :
    cylConnGram L β n a t ≤ (∑ j ∈ a.support.erase 0, a j ^ 2) * cHat β 2 ^ (L * t) := by
  rw [cylConnGram_eq L H hβ a ht, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (cHat_pos hβ _).le (cHat_even_le_two hβ hj1) _) (sq_nonneg _)

omit H in
theorem cHat_two_pow_eq_exp {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    cHat β 2 ^ N = Real.exp (N * Real.log (cHat β 2)) := by
  rw [Real.exp_nat_mul, Real.exp_log (cHat_pos hβ 2)]

/-- **The toy closes the one-sided inequality** with `m L = −L log ĉ₁`. -/
theorem toy2D_oneSided {β : ℝ} (hβ : 0 < β) :
    Toy2DOneSidedGramDecay β (fun L => -((L : ℝ) * Real.log (cHat β 2))) := by
  intro L _ a δ hδ
  refine ⟨∑ j ∈ a.support.erase 0, a j ^ 2, fun T₀ => ⟨T₀, le_rfl, fun t _ n hn => ?_⟩⟩
  refine (cylConnGram_le H hβ L a hn).trans ?_
  have hK : 0 ≤ ∑ j ∈ a.support.erase 0, a j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hK
  rw [cHat_two_pow_eq_exp hβ]
  apply Real.exp_le_exp.mpr
  push_cast
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-- **Converter instance on the toy**: `‖S^n φ‖ ≤ e^{-m n} ‖φ‖` on `Ω^⊥`, `m = −L log ĉ₁`,
with the window hypothesis taken from the cylinder measure. -/
theorem toy2D_vacuum_gap {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] :
    ∀ (n : ℕ) (φ : Ell2), inner ℝ vacuum φ = 0 →
      ‖(toyS L hβ)^[n] φ‖ ≤ Real.exp (-(-((L : ℝ) * Real.log (cHat β 2))) * n) * ‖φ‖ := by
  refine discrete_gap_of_oneSided vacuum (diag_symm _ _)
    (diag_vacuum _ _ (by simp [toyLam, cHat_zero hβ])) Dfin (fun ψ hψ => inner_vacuum_of_mem_Dfin hψ)
    perp_mem_closure_Dfin ?_
  rintro _ ⟨a, ha, rfl⟩ δ hδ
  obtain ⟨K, hK⟩ := toy2D_oneSided H hβ L a δ hδ
  refine ⟨K, fun T₀ => ?_⟩
  obtain ⟨T₁, hT₁, hw⟩ := hK T₀
  refine ⟨T₁, hT₁, fun t ht => ?_⟩
  have h0 : 0 ∉ a.support := by simpa [Finsupp.mem_support_iff] using ha
  have hbridge : inner ℝ (toH a) ((toyS L hβ)^[t] (toH a)) - inner ℝ vacuum (toH a) ^ 2 =
      cylConnGram L β t a t := by
    rw [toyS, inner_toH_iterate, inner_vacuum, toH_apply, show a 0 = 0 from ha,
      zero_pow two_ne_zero, sub_zero, cylConnGram_eq L H hβ a le_rfl, Finset.erase_eq_of_notMem h0]
    exact Finset.sum_congr rfl fun j _ => by rw [toyLam, ← pow_mul]; ring
  exact (le_of_eq hbridge).trans (hw t ht t le_rfl)

/-- PATH_PLAN T3 shape: one transfer step contracts `Ω^⊥` by `ĉ₁^L`. -/
theorem toy2D_vacuum_gap_one {β : ℝ} (hβ : 0 < β) (L : ℕ) [NeZero L] (φ : Ell2)
    (hφ : inner ℝ vacuum φ = 0) : ‖toyS L hβ φ‖ ≤ cHat β 2 ^ L * ‖φ‖ := by
  have h := toy2D_vacuum_gap H hβ L 1 φ hφ
  rw [cHat_two_pow_eq_exp hβ]
  simpa using h

omit H in
/-- **Uniform mass**: `m L = −L log ĉ₁ ≥ L (4/β)(1 − 2/β)`, so `≥ (4/β)(1 − 2/β)` for all `L ≥ 1`. -/
theorem toy2D_mass_lower {β : ℝ} (hβ : 0 < β) (L : ℕ) :
    (L : ℝ) * ((4 / β) * (1 - 2 / β)) ≤ -((L : ℝ) * Real.log (cHat β 2)) := by
  have h := mul_le_mul_of_nonneg_left (cHat_one_scaling hβ) (Nat.cast_nonneg L : (0 : ℝ) ≤ L)
  linarith

end YMCentre.Toy2D
