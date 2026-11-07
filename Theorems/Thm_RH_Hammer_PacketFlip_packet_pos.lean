-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/PacketFlip.lean@a3f53b2a (whole file; commit a3f53b2a, Riemann's packet identity under the flip) :: RH.Plans.Hammer.PacketFlip.packet_pos
-- (intake copy intake/raw/plans_2026-11-05/hammer/PacketFlip.lean; laid out at the pin as module Plans.Nov05.PacketFlip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_PacketFlip_packet_pos
import Definitions.Def_RH_Jensen_PacketFlip
import Mathlib.Data.Real.Basic

namespace RH.Hammer.PacketFlip

section
open HurwitzZeta

/-- For `u > 0`, `packet u` is positive. Proof path: none (context: photon term of PhotonFree/photon_double doors; not wired) — P(u)>0 -/
@[blueprint "thm:rh-hammer-packetflip-packet-pos"]
theorem packet_pos {u : ℝ} (hu : 0 < u) : 0 < packet u := by p2m_exact_reverting @P2MW.S_RH_Hammer_PacketFlip_packet_pos.solution

end

end RH.Hammer.PacketFlip
