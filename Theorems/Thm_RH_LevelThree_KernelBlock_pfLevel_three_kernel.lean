-- GENERATED statement from intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/LevelThree.lean@ad79f0d8 (whole file; commit ad79f0d8, PFLevel 3 from the band reduction and the proved block) :: RH.LevelThree.KernelBlock.pfLevel_three_kernel
-- (intake copy intake/raw/plans_2026-11-08/level_three/kernel_block/KernelBlock/LevelThree.lean; laid out at the pin as module Plans.Nov08.Lvl3LevelThree = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit50 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevelThree_KernelBlock_pfLevel_three_kernel
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.LevelThree.KernelBlock

section

/-- Photon-free positivity at level 3: `0 ≤ weilForm 3 g` for every level-3 window `g` (`IsWindow 3 g`) with zero pole moment, which is `PFLevel 3`. Proof path: `widen_core` at `n = 2`; by `widen_core_iff`, `widen_core` at `n` is `PFLevel (n+1)`, so this is the first level of the one open statement. -/
@[blueprint "thm:rh-levelthree-kernelblock-pflevel-three-kernel"]
theorem pfLevel_three_kernel : RH.Thesis.Transfer.PFLevel 3 := by p2m_exact_reverting @P2MW.S_RH_LevelThree_KernelBlock_pfLevel_three_kernel.solution

end

end RH.LevelThree.KernelBlock
