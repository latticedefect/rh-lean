import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_gaussian_convolution
open MeasureTheory

theorem DeBruijnNewman.Dobner.gaussian_convolution (t : ℝ) (ht : t < 0) (s : ℂ) :
    (1 / (Real.sqrt (Real.pi * |t|) : ℂ)) *
      (∫ v : ℝ, DeBruijnNewman.Dobner.xiT 0 (2 + (v : ℂ) * Complex.I) *
        Complex.exp ((s - (2 + (v : ℂ) * Complex.I)) ^ 2 / ((|t| : ℝ) : ℂ))) =
      DeBruijnNewman.Dobner.xiT t s := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_gaussian_convolution.solution

