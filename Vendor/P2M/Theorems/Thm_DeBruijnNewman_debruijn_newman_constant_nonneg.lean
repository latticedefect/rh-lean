import Mathlib
import Vendor.P2M.Definitions.Def_DeBruijnNewman_core
import P2M.Util
import Vendor.P2M.Sol.S_DeBruijnNewman_debruijn_newman_constant_nonneg

namespace DeBruijnNewman

theorem debruijn_newman_constant_nonneg :
    0 ≤ Lambda ∧ ∀ t : ℝ, HasOnlyRealZeros t → 0 ≤ t := by p2m_exact_reverting @_root_.P2MW.S_DeBruijnNewman_debruijn_newman_constant_nonneg.solution

end DeBruijnNewman

