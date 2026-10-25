import Mathlib
import BrandtBridge.LevelExplicit

/-!
# L3e: the left edge is zero-free for `Re s ≤ A` (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/BrandtProbe/LeftEdge.lean` to the Mathlib-only tree (2026-10-25).
OpenAI's `StripLevel η` is the clean `StripLevel Tg` (`Tg : StripTarget`; the name `T` is kept for the box height).

`LevelExplicit.boundary_zero_free` had one explicit assumption, `hleft : Λ ≠ 0` on the left segment. Here it is
discharged: for `Re w ≥ 3` the remainder `R(w) = Σ_{n>N₀} (D n/D N₀)(n/N₀)^{−w}` satisfies
`‖R w‖ ≤ C · ρ^{Re w − 3}` with `ρ = N₀/(N₀+1) < 1` and `C` a fixed convergent sum (`norm_R_le`), so `R → 0`
(`R_tendsto_zero`) and `‖R w‖ < 1` for `Re w ≥ W` (`exists_R_lt_one`). Then on `Re s ≤ A := 2 − max W 3` the identity
`Λ(s) = −(√q/2π)^{2−s} Γ(2−s) · D N₀ · N₀^{−(2−s)} · (1 + R(2−s))` (`completed_dual_eq_LSeries` and
`LSeries_dual_factor`) has every factor nonzero (`Lam_ne_zero_of_small_re`).
-/

namespace BrandtBridge

noncomputable section
open Filter Topology Complex MeasureTheory intervalIntegral
open scoped Real

namespace Bridge.CMStrip
open Bridge.WeilWindow Bridge.CMWindow Theta
open BrandtBridge.Bridge.ArgumentPrinciple

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-! ### 0. A first nonzero dual index exists -/

/-- The dual has a nonzero coefficient (else `Λ ≡ 0` on `Re s < −1/2`, hence everywhere). -/
lemma exists_D_ne_zero : ∃ n, L.D n ≠ 0 := by
  by_contra hcon'
  have hcon : ∀ n, L.D n = 0 := fun n => by_contra fun h => hcon' ⟨n, h⟩
  have hLS : ∀ w, LSeries L.D w = 0 := by
    intro w
    have : L.D = 0 := funext hcon
    rw [this, LSeries_zero]; rfl
  have hzero : ∀ s : ℂ, s.re < -1 / 2 → L.Lam s = 0 := by
    intro s hs
    show completed L.coeff L.D L.q s = 0
    rw [completed_dual_eq_LSeries L hs, hLS]; simp
  have hopen : IsOpen {s : ℂ | s.re < -1 / 2} := isOpen_lt Complex.continuous_re continuous_const
  have h0 : ((-1 : ℂ)) ∈ {s : ℂ | s.re < -1 / 2} := by simp; norm_num
  have hev : L.Lam =ᶠ[𝓝 (-1 : ℂ)] 0 := by
    filter_upwards [hopen.mem_nhds h0] with s hs
    exact hzero s hs
  have hall := (Lam_analyticOnNhd L).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) hev
  obtain ⟨s, hs⟩ := Lam_not_identically_zero L
  exact hs (hall (Set.mem_univ s))

/-- The first nonzero dual index `N₀`: nonzero, and all earlier coefficients vanish. -/
lemma exists_first_D : ∃ N₀ : ℕ, L.D N₀ ≠ 0 ∧ ∀ n < N₀, L.D n = 0 := by
  classical
  refine ⟨Nat.find (exists_D_ne_zero L), Nat.find_spec (exists_D_ne_zero L), fun n hn => ?_⟩
  have := Nat.find_min (exists_D_ne_zero L) hn
  simpa using this

/-! ### 1. The remainder `R` tends to `0` -/

section RBound

variable {N₀ : ℕ} (hN₀ : L.D N₀ ≠ 0)

include hN₀ in
lemma N₀_ne_zero : N₀ ≠ 0 := fun h => hN₀ (h ▸ D_zero L)

/-- The majorant at `Re w = 3`: `g n = ‖D n / D N₀‖ · (n/N₀)^{−3}` for `n > N₀`. -/
def Rmaj (N₀ : ℕ) (n : ℕ) : ℝ :=
  if N₀ < n then ‖L.D n / L.D N₀‖ * (((n : ℝ) / N₀) ^ (-(3 : ℝ))) else 0

include hN₀ in
lemma summable_Rmaj : Summable (Rmaj L N₀) := by
  have hN0 := N₀_ne_zero L hN₀
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hDN : 0 < ‖L.D N₀‖ := norm_pos_iff.mpr hN₀
  have hs : Summable (fun n : ℕ => (6 * (N₀ : ℝ) ^ (3 : ℝ) / ‖L.D N₀‖) * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · unfold Rmaj; split_ifs <;> positivity
  · unfold Rmaj
    split_ifs with h
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
      have hb := L.dual_bound n
      have e1 : (((n : ℝ) / N₀) ^ (-(3 : ℝ))) = (N₀ : ℝ) ^ (3 : ℝ) * ((n : ℝ) ^ (3 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow hn0.le hNpos.le, inv_div]
        field_simp
      have e2 : ((n : ℝ) ^ (3 : ℝ))⁻¹ = ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
        rw [← mul_inv, ← Real.rpow_add hn0]; norm_num
      rw [norm_div, e1, e2]
      have hpos : 0 < ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by positivity
      have hnn : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc ‖L.D n‖ / ‖L.D N₀‖ * ((N₀ : ℝ) ^ (3 : ℝ) *
            (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹))
          ≤ (6 * (n : ℝ) ^ ((3 : ℝ) / 2)) / ‖L.D N₀‖ * ((N₀ : ℝ) ^ (3 : ℝ) *
            (((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)) := by
            gcongr
        _ = _ := by field_simp
    · positivity

include hN₀ in
/-- **Norm bound for the remainder.** For `Re w ≥ 3`, `‖R w‖ ≤ C · ρ^{Re w − 3}` with `ρ = N₀/(N₀+1)` and
`C = Σ_{n>N₀} ‖D n/D N₀‖ (n/N₀)^{−3}` (finite, `summable_Rmaj`; `C ≤ (6 N₀³/‖D N₀‖) Σ n^{−3/2}`). -/
theorem norm_R_le {w : ℂ} (hw : 3 ≤ w.re) :
    ‖R L N₀ w‖ ≤ (∑' n, Rmaj L N₀ n) * (((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ (w.re - 3)) := by
  have hN0 := N₀_ne_zero L hN₀
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN0
  set ρ : ℝ := (N₀ : ℝ) / ((N₀ : ℝ) + 1) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  set t : ℝ := w.re - 3 with ht
  have ht0 : 0 ≤ t := by linarith
  have hHS : HasSum (fun n => Rmaj L N₀ n * ρ ^ t) ((∑' n, Rmaj L N₀ n) * ρ ^ t) :=
    (summable_Rmaj L hN₀).hasSum.mul_right _
  unfold R
  refine tsum_of_norm_bounded hHS (fun n => ?_)
  by_cases h : N₀ < n
  · simp only [h, ite_true, Rmaj]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) h)
    set x : ℝ := (n : ℝ) / N₀ with hx
    have hx0 : 0 < x := by positivity
    have hcast : ((n : ℂ) / N₀) = (x : ℂ) := by rw [hx]; push_cast; rfl
    have hxge : ((N₀ : ℝ) + 1) / N₀ ≤ x := by
      rw [hx]; gcongr
      exact_mod_cast h
    have hxinv : x⁻¹ ≤ ρ := by
      calc x⁻¹ ≤ (((N₀ : ℝ) + 1) / N₀)⁻¹ := inv_anti₀ (by positivity) hxge
        _ = ρ := by rw [hρ, inv_div]
    rw [norm_mul, hcast, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
    have e1 : x ^ (-w).re = x ^ (-(3 : ℝ)) * x⁻¹ ^ t := by
      rw [Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
      congr 1
      simp [ht]; ring
    rw [e1]
    have e2 : x⁻¹ ^ t ≤ ρ ^ t := Real.rpow_le_rpow (by positivity) hxinv ht0
    calc ‖L.D n / L.D N₀‖ * (x ^ (-(3 : ℝ)) * x⁻¹ ^ t)
        = (‖L.D n / L.D N₀‖ * x ^ (-(3 : ℝ))) * x⁻¹ ^ t := by ring
      _ ≤ (‖L.D n / L.D N₀‖ * x ^ (-(3 : ℝ))) * ρ ^ t := by gcongr
  · simp [h, Rmaj]

include hN₀ in
/-- The geometric factor tends to `0`. -/
lemma tendsto_geom : Tendsto (fun t : ℝ => ((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ t) atTop (𝓝 0) := by
  have hNpos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero (N₀_ne_zero L hN₀)
  have hpos : 0 < (N₀ : ℝ) / ((N₀ : ℝ) + 1) := by positivity
  refine tendsto_rpow_atTop_of_base_lt_one _ (by linarith) ?_
  rw [div_lt_one (by positivity)]; linarith

include hN₀ in
/-- **`R → 0` as `Re w → ∞`.** -/
theorem R_tendsto_zero :
    Tendsto (fun w : ℂ => R L N₀ w) (comap Complex.re atTop) (𝓝 0) := by
  have hre : Tendsto Complex.re (comap Complex.re atTop) atTop := tendsto_comap
  have hg : Tendsto (fun w : ℂ => (∑' n, Rmaj L N₀ n) *
      (((N₀ : ℝ) / ((N₀ : ℝ) + 1)) ^ (w.re - 3))) (comap Complex.re atTop) (𝓝 0) := by
    have h1 := (tendsto_geom L hN₀).comp (tendsto_atTop_add_const_right _ (-3) hre)
    have := h1.const_mul (∑' n, Rmaj L N₀ n)
    simpa [Function.comp_def, sub_eq_add_neg] using this
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [hre.eventually (eventually_ge_atTop 3)] with w hw
  exact norm_R_le L hN₀ hw

include hN₀ in
/-- **`‖R w‖ < 1` for `Re w` large.** -/
theorem exists_R_lt_one : ∃ W : ℝ, ∀ w : ℂ, W ≤ w.re → ‖R L N₀ w‖ < 1 := by
  have h := (R_tendsto_zero L hN₀).eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos)
  rw [eventually_comap] at h
  obtain ⟨W, hW⟩ := (h.and (eventually_ge_atTop 0)).exists_forall_of_atTop |>.imp fun W hW => hW
  refine ⟨W, fun w hw => ?_⟩
  have := (hW w.re hw).1 w rfl
  simpa using this

end RBound

/-! ### 2. `Λ ≠ 0` far to the left -/

/-- **The left edge is zero-free far enough left.** There is `A ≤ −1` with `Λ(s) ≠ 0` whenever `Re s ≤ A`. -/
theorem exists_A_le : ∃ A : ℝ, A ≤ -1 ∧ ∀ s : ℂ, s.re ≤ A → L.Lam s ≠ 0 := by
  obtain ⟨N₀, hN₀, hbelow⟩ := exists_first_D L
  obtain ⟨W, hW⟩ := exists_R_lt_one L hN₀
  refine ⟨2 - max W 3, ?_, fun s hs => ?_⟩
  · have := le_max_right W 3; linarith
  have hw3 : 3 ≤ (2 - s).re := by
    have := le_max_right W 3; simp; linarith
  have hwW : W ≤ (2 - s).re := by
    have := le_max_left W 3; simp; linarith
  have hs : s.re < -1 / 2 := by simp at hw3; linarith
  have hR := hW _ hwW
  have h1R : 1 + R L N₀ (2 - s) ≠ 0 := by
    intro h
    have : R L N₀ (2 - s) = -1 := by linear_combination h
    rw [this] at hR; simp at hR
  have hN0 := N₀_ne_zero L hN₀
  have hNc : (N₀ : ℂ) ≠ 0 := by exact_mod_cast hN0
  have hw0 : (2 - s) ≠ 0 := fun h => by simp [h] at hw3; linarith
  have hNp : (N₀ : ℂ) ^ (-(2 - s)) ≠ 0 :=
    (Complex.cpow_ne_zero_iff_of_exponent_ne_zero (neg_ne_zero.mpr hw0)).mpr hNc
  have hA : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ^ (2 - s) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (sqrtScale_ne L)
  have hΓ : Complex.Gamma (2 - s) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  show completed L.coeff L.D L.q s ≠ 0
  rw [completed_dual_eq_LSeries L hs, LSeries_dual_factor L N₀ hN₀ hbelow (by linarith)]
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hA hΓ) (mul_ne_zero (mul_ne_zero hN₀ hNp) h1R))

/-- **Item 2.** `∃ A, Λ ≠ 0` on `Re s ≤ A`. -/
theorem Lam_ne_zero_of_small_re : ∃ A : ℝ, ∀ s : ℂ, s.re ≤ A → L.Lam s ≠ 0 :=
  let ⟨A, _, h⟩ := exists_A_le L; ⟨A, h⟩

/-- The left-edge threshold `A_L` (a choice from `exists_A_le`; `A_L ≤ −1`). -/
def Aleft : ℝ := Classical.choose (exists_A_le L)

lemma Aleft_le : Aleft L ≤ -1 := (Classical.choose_spec (exists_A_le L)).1

/-- `Λ ≠ 0` on `Re s ≤ A_L`. -/
theorem Lam_ne_zero_of_le_Aleft {s : ℂ} (hs : s.re ≤ Aleft L) : L.Lam s ≠ 0 :=
  (Classical.choose_spec (exists_A_le L)).2 s hs

/-- **`hleft` discharged.** For every `a ≤ A_L` the left segment `Re s = a` is zero-free (all `Im s`). -/
theorem hleft_of_le {a : ℝ} (ha : a ≤ Aleft L) (T : ℝ) :
    ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0 :=
  fun _ hs _ => Lam_ne_zero_of_le_Aleft L (hs ▸ ha)

/-! ### 3. The explicit formula without `hleft` -/

/-- **`level_explicit_formula_edges` with `hleft` discharged.** -/
theorem level_explicit_formula_edges_unconditional {a b T : ℝ} {h : ℂ → ℂ} (ha : a ≤ Aleft L)
    (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) :=
  level_explicit_formula_edges L (by linarith [Aleft_le L]) hb hT hhor (hleft_of_le L ha T) hh

/-- **The finite-height explicit formula, unconditionally.** For `a ≤ A_L`, `9/2 < b`, `0 ≤ T₀`, there is
`T ∈ [T₀, T₀+1]` such that for every `h` differentiable on the rectangle the edge-split formula holds. -/
theorem exists_level_explicit_formula {a b : ℝ} (ha : a ≤ Aleft L) (hb : 9 / 2 < b) {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧ ∀ h : ℂ → ℂ,
      (∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) →
      2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
        hEdge L a b (-T) h - hEdge L a b T h
          + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
              (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
                - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
          - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
              (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))) := by
  obtain ⟨T, h1, h2, hhor⟩ := exists_window L a b T₀
  exact ⟨T, h1, h2, fun h hh =>
    level_explicit_formula_edges_unconditional L ha hb (hT₀.trans h1) hhor hh⟩

/-- The unconditional zero-freeness of the whole boundary. -/
theorem boundary_zero_free_unconditional {a b T : ℝ} (ha : a ≤ Aleft L) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0 :=
  boundary_zero_free L (by linarith [Aleft_le L]) hb hT hhor (hleft_of_le L ha T)

end StripLevel

end Bridge.CMStrip
end
end BrandtBridge

#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.exists_D_ne_zero
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.exists_first_D
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.summable_Rmaj
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.norm_R_le
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.R_tendsto_zero
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.exists_R_lt_one
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.exists_A_le
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Lam_ne_zero_of_small_re
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.Lam_ne_zero_of_le_Aleft
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.hleft_of_le
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.level_explicit_formula_edges_unconditional
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.exists_level_explicit_formula
#print axioms BrandtBridge.Bridge.CMStrip.StripLevel.boundary_zero_free_unconditional
