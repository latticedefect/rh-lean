import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_IsRegularLocalRing_isDomain

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open IsLocalRing

theorem IsRegularLocalRing.isDomain (R : Type*) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R := by p2m_exact_reverting @_root_.P2MW.S_IsRegularLocalRing_isDomain.solution
