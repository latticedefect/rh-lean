import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner_Mellin
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_mellin_series_representation

theorem DeBruijnNewman.Dobner.mellin_series_representation (t : ℝ) (ht : t < 0) (s : ℂ) :
    HasSum (fun n : ℕ => DeBruijnNewman.Dobner.mellinTerm t s n)
      (DeBruijnNewman.Dobner.xiT t (DeBruijnNewman.Dobner.J t s)) := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_mellin_series_representation.solution

