-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/PacketFlip.lean@a3f53b2a (whole file; commit a3f53b2a, Riemann's packet identity under the flip) :: RH.Plans.Hammer.PacketFlip.theta_flip
-- (intake copy intake/raw/plans_2026-11-05/hammer/PacketFlip.lean; laid out at the pin as module Plans.Nov05.PacketFlip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_PacketFlip_theta_flip
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Instances.AddCircle.Real

namespace RH.Hammer.PacketFlip

section
open HurwitzZeta

/-- The theta function satisfies $\theta(x)=x^{-1/2}\theta(1/x)$. -/
@[blueprint "thm:rh-hammer-packetflip-theta-flip"]
lemma theta_flip {x : ℝ} : evenKernel 0 x = 1 / x ^ (1 / 2 : ℝ) * evenKernel 0 (1 / x) := by p2m_exact_reverting @P2MW.S_RH_Hammer_PacketFlip_theta_flip.solution

end

end RH.Hammer.PacketFlip
