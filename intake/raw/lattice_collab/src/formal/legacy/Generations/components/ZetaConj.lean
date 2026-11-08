import Mathlib

/-!
# ζ's lens makes `Z` real

* `riemannZeta_conj`: `ζ(s̄) = conj ζ(s)` for `s ≠ 1` (identity theorem on `ℂ \ {1}`, seeded by the
  Dirichlet series on `Re s > 1`).
* `Gammaℝ_conj`: `Γ_ℝ(s̄) = conj Γ_ℝ(s)`.
* `completedRiemannZeta_critical_real`: `Λ(1/2 + it)` is real.
-/

open Complex ComplexConjugate

namespace Generations

/-- `ζ` commutes with complex conjugation away from the pole. -/
theorem riemannZeta_conj {s : ℂ} (hs : s ≠ 1) : riemannZeta (conj s) = conj (riemannZeta s) := by
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat) _)
      |>.isPreconnected
  have hne : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by norm_num
  have hconj_ne : ∀ {w : ℂ}, w ≠ 1 → conj w ≠ 1 := by
    intro w hw h
    apply hw
    have := congrArg conj h
    simpa using this
  have key : Set.EqOn riemannZeta (fun w => conj (riemannZeta (conj w))) {1}ᶜ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) ?_ ?_ hpc hne ?_
    · refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_compl_singleton
      exact (differentiableAt_riemannZeta hw).differentiableWithinAt
    · refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) isOpen_compl_singleton
      have h := (differentiableAt_riemannZeta (hconj_ne hw)).conj_conj
      rw [Complex.conj_conj] at h
      exact h.differentiableWithinAt
    · refine Filter.eventually_of_mem ?_ (fun w (hw : 1 < w.re) ↦ ?_)
      · exact (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by simp : 1 < (2 : ℂ).re)
      · have hw' : 1 < (conj w).re := by simpa using hw
        show riemannZeta w = conj (riemannZeta (conj w))
        rw [zeta_eq_tsum_one_div_nat_cpow hw, zeta_eq_tsum_one_div_nat_cpow hw']
        show _ = star (∑' n : ℕ, 1 / (n : ℂ) ^ (conj w))
        rw [tsum_star]
        congr 1
        funext n
        have harg : (n : ℂ).arg ≠ Real.pi := by
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, arg_ofReal_of_nonneg (by positivity)]
          exact Real.pi_ne_zero.symm
        rw [cpow_conj _ _ harg]
        simp
  have := key (show conj s ∈ ({1}ᶜ : Set ℂ) from hconj_ne hs)
  simpa using this

/-- The archimedean factor commutes with conjugation. -/
theorem Gammaℝ_conj (s : ℂ) : Gammaℝ (conj s) = conj (Gammaℝ s) := by
  have harg : ((Real.pi : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_ne_zero.symm
  have h2 : conj (2 : ℂ) = 2 := map_ofNat _ 2
  unfold Gammaℝ
  rw [map_mul, ← Gamma_conj]
  congr 1
  · have : -conj s / 2 = conj (-s / 2) := by rw [map_div₀, map_neg, h2]
    rw [this, cpow_conj _ _ harg]
    simp
  · congr 1
    rw [map_div₀, h2]

/-- `Λ(s) = Γ_ℝ(s) ζ(s)` for `Re s > 0`. -/
lemma completed_eq_Gammaℝ_mul {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hs)]

/-- `Λ` is real on the critical line. -/
theorem completedRiemannZeta_critical_real (t : ℝ) :
    (completedRiemannZeta (1 / 2 + t * I)).im = 0 := by
  set s : ℂ := 1 / 2 + t * I with hsdef
  have hre : 0 < s.re := by simp [hsdef]
  have hre' : 0 < (conj s).re := by simp [hsdef]
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg re h
    simp [hsdef] at this
  have hcs : conj s = 1 - s := by
    apply Complex.ext <;> norm_num [hsdef]
  have hconj : conj (completedRiemannZeta s) = completedRiemannZeta s := by
    rw [completed_eq_Gammaℝ_mul hre, map_mul, ← Gammaℝ_conj, ← riemannZeta_conj hs1,
      ← completed_eq_Gammaℝ_mul hre', hcs, completedRiemannZeta_one_sub, completed_eq_Gammaℝ_mul hre]
  exact conj_eq_iff_im.mp hconj

end Generations
