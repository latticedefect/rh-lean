import Mathlib
import Theorems
import Vendor.Nov01.Polya
open Complex RH.Thesis.Polya
example : Differentiable ℂ xiLine := by
  have : xiLine = fun z => RH.Thesis.Xi.xi (1/2 + z * I) := funext fun z => rfl
  rw [this]; exact RH.Thesis.Xi.xi_differentiable.comp (by fun_prop)
example (t : ℂ) : RH.Thesis.Xi.xi t = (starRingEnd ℂ) (RH.Thesis.Xi.xi ((starRingEnd ℂ) t)) := by
  rw [RH.Thesis.Xi.xi_conj, Complex.conj_conj]
example {u : ℂ} (h : RH.Thesis.Xi.xi u = 0) : RH.Thesis.Xi.xi (1 - u) = 0 := by rw [RH.Thesis.Reflection.xi_one_sub]; exact h
example : xiLine (-I / 2) = 1 / 2 := by
  have := xiLine_neg (I/2)
  sorry
