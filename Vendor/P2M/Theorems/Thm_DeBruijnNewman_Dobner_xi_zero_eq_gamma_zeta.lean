import Vendor.P2M.Definitions.Def_DeBruijnNewman_Dobner
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_Dobner_xi_zero_eq_gamma_zeta

theorem DeBruijnNewman.Dobner.xi_zero_eq_gamma_zeta (s : ℂ) (hs : 1 < s.re) :
    DeBruijnNewman.Dobner.xiT 0 s =
      DeBruijnNewman.Dobner.gammaFactor s * riemannZeta s := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_Dobner_xi_zero_eq_gamma_zeta.solution

