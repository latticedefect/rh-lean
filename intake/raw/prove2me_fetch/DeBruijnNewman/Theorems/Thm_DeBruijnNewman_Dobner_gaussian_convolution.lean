import Definitions.Def_DeBruijnNewman_Dobner
open MeasureTheory

theorem DeBruijnNewman.Dobner.gaussian_convolution (t : ℝ) (ht : t < 0) (s : ℂ) :
    (1 / (Real.sqrt (Real.pi * |t|) : ℂ)) *
      (∫ v : ℝ, DeBruijnNewman.Dobner.xiT 0 (2 + (v : ℂ) * Complex.I) *
        Complex.exp ((s - (2 + (v : ℂ) * Complex.I)) ^ 2 / ((|t| : ℝ) : ℂ))) =
      DeBruijnNewman.Dobner.xiT t s := by sorry

