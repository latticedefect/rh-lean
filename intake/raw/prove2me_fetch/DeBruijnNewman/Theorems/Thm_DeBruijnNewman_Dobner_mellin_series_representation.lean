import Definitions.Def_DeBruijnNewman_Dobner_Mellin

theorem DeBruijnNewman.Dobner.mellin_series_representation (t : ℝ) (ht : t < 0) (s : ℂ) :
    HasSum (fun n : ℕ => DeBruijnNewman.Dobner.mellinTerm t s n)
      (DeBruijnNewman.Dobner.xiT t (DeBruijnNewman.Dobner.J t s)) := by sorry

