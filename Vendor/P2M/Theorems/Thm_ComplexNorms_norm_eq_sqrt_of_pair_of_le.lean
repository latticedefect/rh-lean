import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_ComplexNorms_norm_eq_sqrt_of_pair_of_le

namespace ComplexNorms

theorem norm_eq_sqrt_of_pair_of_le (α β : ℂ) (q : ℝ) (hq : 0 ≤ q) (hprod : ‖α * β‖ = q)
    (hα : ‖α‖ ≤ Real.sqrt q) (hβ : ‖β‖ ≤ Real.sqrt q) :
    ‖α‖ = Real.sqrt q ∧ ‖β‖ = Real.sqrt q := by p2m_exact_reverting @_root_.P2MW.S_ComplexNorms_norm_eq_sqrt_of_pair_of_le.solution

end ComplexNorms
