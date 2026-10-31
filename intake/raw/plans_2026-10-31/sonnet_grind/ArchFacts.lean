import Definitions.Def_RH_Thesis_WeilForm
import Theorems.Thm_RH_FreeItems_archWeight_abs_le_linear
import Theorems.Thm_RH_FreeItems_continuous_archWeight
import Theorems.Thm_RH_FreeItems_archWeight_eq_digamma
import Theorems.Thm_RH_Thesis_Golden_archKernel_mono

open RH.Thesis

namespace RH.Thesis.SonnetGrind

lemma archKernel_eq_archWeight_sub (τ : ℝ) :
    archKernel τ = RH.WeilParity.archWeight τ - Real.log Real.pi := by
  rw [RH.FreeItems.archWeight_eq_digamma]
  unfold archKernel
  push_cast
  ring_nf

theorem archKernel_continuous : Continuous archKernel := by
  have h : archKernel = fun τ => RH.WeilParity.archWeight τ - Real.log Real.pi := by
    funext τ; exact archKernel_eq_archWeight_sub τ
  rw [h]
  exact RH.FreeItems.continuous_archWeight.sub continuous_const

theorem archKernel_abs_le_linear : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, |archKernel τ| ≤ C * (1 + |τ|) := by
  refine ⟨(60 + |Real.eulerMascheroniConstant|) + |Real.log Real.pi|, by positivity, fun τ => ?_⟩
  rw [archKernel_eq_archWeight_sub]
  have h1 := RH.FreeItems.archWeight_abs_le_linear τ
  have h2 : (1 : ℝ) ≤ 1 + |τ| := by linarith [abs_nonneg τ]
  calc |RH.WeilParity.archWeight τ - Real.log Real.pi|
      ≤ |RH.WeilParity.archWeight τ| + |Real.log Real.pi| := abs_sub _ _
    _ ≤ (60 + |Real.eulerMascheroniConstant|) * (1 + |τ|) + |Real.log Real.pi| * (1 + |τ|) := by
        have h3 : |Real.log Real.pi| ≤ |Real.log Real.pi| * (1 + |τ|) := by
          nlinarith [abs_nonneg (Real.log Real.pi), abs_nonneg τ]
        linarith
    _ = _ := by ring

end RH.Thesis.SonnetGrind
