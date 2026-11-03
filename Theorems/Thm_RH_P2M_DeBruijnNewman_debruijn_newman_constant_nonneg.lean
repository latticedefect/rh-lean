-- GENERATED statement from Prove2me a5dad6cf-f790-4169-a742-2bcdcc8c9c6a (accepted submission f839a91a-4be0-46a4-a431-884be320b6e1, adobner; statement by Lucas) :: DeBruijnNewman.debruijn_newman_constant_nonneg
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/DeBruijnNewman/Theorems/Thm_DeBruijnNewman_debruijn_newman_constant_nonneg.lean; its proof is the vendored theorem DeBruijnNewman.debruijn_newman_constant_nonneg of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.DeBruijnNewman.debruijn_newman_constant_nonneg.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_DeBruijnNewman_debruijn_newman_constant_nonneg
import Mathlib
import Vendor.P2M.Definitions.Def_DeBruijnNewman_core

open DeBruijnNewman

namespace RH.P2M

@[blueprint "thm:rh-p2m-debruijnnewman-debruijn-newman-constant-nonneg"]
theorem DeBruijnNewman.debruijn_newman_constant_nonneg :
    0 ≤ Lambda ∧ ∀ t : ℝ, HasOnlyRealZeros t → 0 ≤ t := by p2m_exact_reverting @P2MW.S_RH_P2M_DeBruijnNewman_debruijn_newman_constant_nonneg.solution

end RH.P2M
