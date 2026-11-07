import Mathlib
import Theorems
import Vendor
import Definitions
set_option autoImplicit false
example : ∀ (s : ℂ) {y : ℝ}, 0 < y → HasDerivAt (fun (t : ℝ) => (↑t : ℂ) ^ s) (s * (↑y : ℂ) ^ (s - 1)) y :=
  fun s y hy => P2MW.S_RH_Bessel_ArchBessel_mul_besselKernel_eq_mul_sub.RH.Bessel.ArchBessel.IndexRecAux.hasDerivAt_ofReal_cpow s y hy
example : RH.Thesis.FLT167.frobMat * RH.Thesis.GoldenFive.brandt167 = RH.Thesis.GoldenFive.brandt167 * RH.Thesis.FLT167.frobMat :=
  RH.Thesis.FLT167.frobMat_comm
example : RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Ramanujan167.brandt167 := by exact Matrix.ext fun i => congrFun rfl
