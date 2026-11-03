import Vendor.P2M.Definitions.Def_Kawahira_zeta
import Vendor.P2M.Theorems.Thm_riemannZeta_neg_odd_ne_zero
import P2M.Util
import Vendor.P2M.Sol.S_Kawahira_nontrivial_zero_mem_strip

open Complex Topology

namespace Kawahira

theorem nontrivial_zero_mem_strip (s : ℂ) (hz : riemannZeta s = 0)
    (htrivial : ∀ n : ℕ, s ≠ -2 * (n + 1)) :
    0 < s.re ∧ s.re < 1 := by p2m_exact_reverting @_root_.P2MW.S_Kawahira_nontrivial_zero_mem_strip.solution
