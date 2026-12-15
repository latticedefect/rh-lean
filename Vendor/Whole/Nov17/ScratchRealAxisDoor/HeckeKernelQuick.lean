-- MOVED from intake/raw/plans_2026-11-17/real_axis_door/scratch/HeckeKernelQuick.lean@3844aae6e (whole file, raw; scratch-only result).
/-
Quick test (scratch): do the record's dilation operator on windows (`RH.NaturalHodge.heckeW`, frozen), its symmetry for
the Weil form (`RH.Plans.FillM3M7.weilBilin_heckeW_symm`, sealed 2026-11-03), its pole eigenvalue `p + 1`
(`RH.NaturalHodge.poleMoment_heckeW`, sealed) and the kernel of `ξ` as a null vector of the whole-line form
(`weilBInf_xiCut_tendsto_zero`, `kernelTransform`, sealed 2026-11-17) compose?

Asked of Lean:
* `weilBInf_heckeW_symm`: on windows the whole-line form is symmetric under `heckeW p`.
* `weilBInf_heckeW_xiCut_tendsto_zero`: the Hecke image of the cut kernel is null in the limit, against every window.
* `kernel_hecke_eigen`: in the pole-free form (`weilBInf − 2 M₀ M₀`), the Hecke image of the cut kernel and `p + 1`
  times the cut kernel have the same pairing with every window, in the limit: the kernel of `ξ` is an eigenvector of the
  dilation with the eigenvalue `p + 1` of the pole (the photon's `σ₁(p)`), as far as the form can see.
* `heckeW_kernelTransform`: the transform of the Hecke image of the kernel is `(p^s + p^(1−s)) ξ(s)`, `s = ½ + z`:
  the Hecke value of `s` at `p` (the object of `RH.WalkAngle.tree_real_iff`) times `ξ`.

Run from the repository root:
  lake env lean intake/raw/plans_2026-11-17/real_axis_door/scratch/HeckeKernelQuick.lean
-/
import Vendor.Whole.Nov17.KernelLimit
import Vendor.Whole.Nov03.FillM3M7
import Theorems.Thm_RH_NaturalHodge_isWindow_heckeW
import Theorems.Thm_RH_NaturalHodge_poleMoment_heckeW

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.NaturalHodge

/-- A window of level `a` vanishes outside the window of any level `x ≥ a`. -/
theorem vanish_of_le {a x : ℝ} {g : ℝ → ℝ} (ha : 0 < a) (hax : a ≤ x) (hg : IsWindow a g) :
    ∀ w, Real.log x / 2 < |w| → g w = 0 := fun w hw =>
  hg.support w (lt_of_le_of_lt (by have := Real.log_le_log ha hax; linarith) hw)

/-- The Hecke image of a window of level `y` is a window of level `y p²`. -/
theorem isWindow_heckeW_sq {y : ℝ} {g : ℝ → ℝ} (p : ℕ) (hp : 0 < p) (hy : 0 < y) (hg : IsWindow y g) :
    IsWindow (y * (p : ℝ) ^ 2) (heckeW p g) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  refine isWindow_heckeW p hg ?_
  rw [Real.log_mul hy.ne' (pow_ne_zero 2 hpR.ne'), Real.log_pow]
  push_cast
  linarith

/-- On windows the whole-line form is symmetric under the dilation operator. -/
theorem weilBInf_heckeW_symm {y y' : ℝ} (hy : 1 < y) (hy' : 1 < y') {f h : ℝ → ℝ} (hf : IsWindow y f)
    (hh : IsWindow y' h) {p : ℕ} (hp : 0 < p) :
    weilBInf (heckeW p f) h = weilBInf f (heckeW p h) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := one_le_pow₀ hpR
  have hy0 : (0 : ℝ) < y := by linarith
  have hy'0 : (0 : ℝ) < y' := by linarith
  have h1 : y * (p : ℝ) ^ 2 ≤ max y y' * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have h2 : y' * (p : ℝ) ^ 2 ≤ max y y' * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have h3 : y ≤ max y y' * (p : ℝ) ^ 2 := le_trans (le_mul_of_one_le_right hy0.le hp2) h1
  have h4 : y' ≤ max y y' * (p : ℝ) ^ 2 := le_trans (le_mul_of_one_le_right hy'0.le hp2) h2
  have hTf : IsWindow (y * (p : ℝ) ^ 2) (heckeW p f) := isWindow_heckeW_sq p hp hy0 hf
  have hTh : IsWindow (y' * (p : ℝ) ^ 2) (heckeW p h) := isWindow_heckeW_sq p hp hy'0 hh
  have hy'p : 1 < y' * (p : ℝ) ^ 2 := lt_of_lt_of_le hy' (le_mul_of_one_le_right hy'0.le hp2)
  rw [weilBInf_eq_weilB hy' h4 (vanish_of_le (by positivity) h1 hTf) hh.support,
    weilBInf_eq_weilB hy'p h2 (vanish_of_le hy0 h3 hf) hTh.support,
    weilB_eq_weilBilin hTf.even hh.even, weilB_eq_weilBilin hf.even hTh.even]
  exact RH.Plans.FillM3M7.weilBilin_heckeW_symm hf hh hp _

/-- The Hecke image of the cut kernel of `ξ` is null in the limit, against every window. -/
theorem weilBInf_heckeW_xiCut_tendsto_zero {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} (hh : IsWindow y h) {p : ℕ}
    (hp : 0 < p) : Tendsto (fun X : ℝ => weilBInf (heckeW p (xiCut X)) h) atTop (𝓝 0) := by
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hy0 : (0 : ℝ) < y := by linarith
  have hTh : IsWindow (y * (p : ℝ) ^ 2) (heckeW p h) := isWindow_heckeW_sq p hp hy0 hh
  have hyp : 1 < y * (p : ℝ) ^ 2 := lt_of_lt_of_le hy (le_mul_of_one_le_right hy0.le (one_le_pow₀ hpR))
  refine (weilBInf_xiCut_tendsto_zero hyp hTh).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact (weilBInf_heckeW_symm (Real.one_lt_exp_iff.mpr (by linarith)) hy (xiCut_isWindow hX) hh hp).symm

/-- In the pole-free form the Hecke image of the cut kernel and `p + 1` times the cut kernel pair equally with every
window, in the limit. -/
theorem kernel_hecke_eigen {y : ℝ} (hy : 1 < y) {h : ℝ → ℝ} (hh : IsWindow y h) {p : ℕ} (hp : 0 < p) :
    Tendsto (fun X : ℝ =>
      (weilBInf (heckeW p (xiCut X)) h - 2 * poleMoment (heckeW p (xiCut X)) * poleMoment h)
        - ((p : ℝ) + 1) * (weilBInf (xiCut X) h - 2 * poleMoment (xiCut X) * poleMoment h)) atTop (𝓝 0) := by
  have t := (weilBInf_heckeW_xiCut_tendsto_zero hy hh hp).sub
    ((weilBInf_xiCut_tendsto_zero hy hh).const_mul ((p : ℝ) + 1))
  rw [mul_zero, sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [poleMoment_heckeW p hp (xiCut_isWindow hX)]
  ring

/-- The transform of the Hecke image of the kernel of `ξ` is the Hecke value `p^s + p^(1−s)` times `ξ(s)`,
`s = ½ + z`. -/
theorem heckeW_kernelTransform {p : ℕ} (hp : 0 < p) (z : ℂ) :
    ∫ u : ℝ, ((heckeW p xiKernel u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
      = ((p : ℂ) ^ (1 / 2 + z) + (p : ℂ) ^ (1 - (1 / 2 + z))) * RH.Thesis.Xi.xi (1 / 2 + z) := by
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hI : Integrable fun v : ℝ => (xiKernel v : ℂ) * Complex.exp (z * (v : ℂ)) := xiKernel_integrable_cexp z
  have hT := kernelTransform z
  have a3 : Complex.exp (-(z * (Real.log p : ℂ))) * Complex.exp (z * (Real.log p : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have e : ∀ u : ℝ, ((heckeW p xiKernel u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))
      = ((Real.sqrt p : ℝ) : ℂ) * Complex.exp (-(z * (Real.log p : ℂ)))
          * ((fun v : ℝ => (xiKernel v : ℂ) * Complex.exp (z * (v : ℂ))) (u + Real.log p))
        + ((Real.sqrt p : ℝ) : ℂ) * Complex.exp (z * (Real.log p : ℂ))
          * ((fun v : ℝ => (xiKernel v : ℂ) * Complex.exp (z * (v : ℂ))) (u - Real.log p)) := by
    intro u
    have a1 : Complex.exp (z * (((u + Real.log p : ℝ)) : ℂ))
        = Complex.exp (z * u) * Complex.exp (z * (Real.log p : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have a2 : Complex.exp (z * (((u - Real.log p : ℝ)) : ℂ))
        = Complex.exp (z * u) * Complex.exp (-(z * (Real.log p : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    show ((Real.sqrt p * (xiKernel (u + Real.log p) + xiKernel (u - Real.log p)) : ℝ) : ℂ)
        * Complex.exp (z * (u : ℂ)) = _
    simp only []
    rw [a1, a2, Complex.ofReal_mul, Complex.ofReal_add]
    linear_combination (-(((Real.sqrt p : ℝ) : ℂ) * (xiKernel (u + Real.log p) : ℂ) * Complex.exp (z * u))
      - ((Real.sqrt p : ℝ) : ℂ) * (xiKernel (u - Real.log p) : ℂ) * Complex.exp (z * u)) * a3
  have i1 := hI.comp_add_right (Real.log p)
  have i2 := hI.comp_sub_right (Real.log p)
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add (i1.const_mul _) (i2.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add_right_eq_self (fun v : ℝ => (xiKernel v : ℂ) * Complex.exp (z * (v : ℂ))) (Real.log p),
    integral_sub_right_eq_self (fun v : ℝ => (xiKernel v : ℂ) * Complex.exp (z * (v : ℂ))) (Real.log p), hT]
  have hs : Real.sqrt p = Real.exp (Real.log p / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpR]; congr 1; ring
  have hsC : ((Real.sqrt p : ℝ) : ℂ) = Complex.exp ((Real.log p : ℂ) / 2) := by
    rw [hs, Complex.ofReal_exp]; congr 1; push_cast; ring
  have c1 : (p : ℂ) ^ (1 / 2 + z) = Complex.exp ((Real.log p : ℂ) / 2) * Complex.exp (z * (Real.log p : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hpC, Complex.natCast_log, ← Complex.exp_add]; congr 1; ring
  have c2 : (p : ℂ) ^ (1 - (1 / 2 + z))
      = Complex.exp ((Real.log p : ℂ) / 2) * Complex.exp (-(z * (Real.log p : ℂ))) := by
    rw [Complex.cpow_def_of_ne_zero hpC, Complex.natCast_log, ← Complex.exp_add]; congr 1; ring
  rw [c1, c2, hsC]
  ring

#print axioms weilBInf_heckeW_symm
#print axioms weilBInf_heckeW_xiCut_tendsto_zero
#print axioms kernel_hecke_eigen
#print axioms heckeW_kernelTransform

end RH.Connections.NullWindow
