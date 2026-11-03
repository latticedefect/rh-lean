-- GENERATED statement from Prove2me a0324462-4e7c-44ad-8f0e-c9deed69f739 (accepted submission af1297a0-8f24-4fd8-9466-b4933603b812, adobner; statement by adobner) :: DeBruijnNewman.H_entire_negative
-- (platform statement verbatim from intake/raw/prove2me_fetch@0fcc3b59/DeBruijnNewman/Theorems/Thm_DeBruijnNewman_H_entire_negative.lean; its proof is the vendored theorem DeBruijnNewman.H_entire_negative of Vendor/P2M, mathlib_rev 0df444a).
-- Generator: scripts/pipeline/nodes_p2m.py (unit 31). The platform name is taken by the vendored theorem, so the node is RH.P2M.DeBruijnNewman.H_entire_negative.
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_P2M_DeBruijnNewman_H_entire_negative
import Vendor.P2M.Definitions.Def_DeBruijnNewman_core

open DeBruijnNewman

namespace RH.P2M

@[blueprint "thm:rh-p2m-debruijnnewman-h-entire-negative"]
theorem DeBruijnNewman.H_entire_negative (t : ℝ) (ht : t < 0) :
    Differentiable ℂ (DeBruijnNewman.H t) := by p2m_exact_reverting @P2MW.S_RH_P2M_DeBruijnNewman_H_entire_negative.solution

end RH.P2M
