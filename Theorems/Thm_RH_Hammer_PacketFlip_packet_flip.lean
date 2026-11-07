-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/PacketFlip.lean@a3f53b2a (whole file; commit a3f53b2a, Riemann's packet identity under the flip) :: RH.Plans.Hammer.PacketFlip.packet_flip
-- (intake copy intake/raw/plans_2026-11-05/hammer/PacketFlip.lean; laid out at the pin as module Plans.Nov05.PacketFlip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_PacketFlip_packet_flip
import Definitions.Def_RH_Jensen_PacketFlip
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Hammer.PacketFlip

section
open HurwitzZeta

/-- Under $u\mapsto 1/u$ the packet $P$ transforms as $P(u)=P(1/u)/u+1/(2u)-1/2$. Proof path: none (context: photon term of PhotonFree/photon_double doors; not wired) — P(u)=P(1/u)/u+1/(2u)-1/2 (Riemann packet identity) -/
@[blueprint "thm:rh-hammer-packetflip-packet-flip"]
theorem packet_flip {u : ℝ} (hu : 0 < u) :
    packet u = packet (1 / u) / u + 1 / (2 * u) - 1 / 2 := by p2m_exact_reverting @P2MW.S_RH_Hammer_PacketFlip_packet_flip.solution

end

end RH.Hammer.PacketFlip
