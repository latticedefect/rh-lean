import Definitions.Def_Kawahira_zeta
import Theorems.Thm_riemannZeta_neg_odd_ne_zero

open Complex Topology

namespace Kawahira

theorem nontrivial_zero_mem_strip (s : ℂ) (hz : riemannZeta s = 0)
    (htrivial : ∀ n : ℕ, s ≠ -2 * (n + 1)) :
    0 < s.re ∧ s.re < 1 := by sorry
