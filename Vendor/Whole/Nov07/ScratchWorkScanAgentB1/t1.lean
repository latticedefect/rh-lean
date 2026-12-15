-- MOVED from intake/raw/scratch_2026-11-07/work_scan/agent_B1/t1.lean@3844aae6e (whole file, raw; scratch-only result).
import Vendor.Whole.Nov05.DimCascade
import Theorems.Thm_RH_CascadeBridge_rh_of_cascadeBridge
open RH.CascadeBridge RH.DimCascade

/-- shift DimCascade to the tail k ≥ 3 : a CascadeBridge -/
def toBridge (C : DimCascade) : CascadeBridge where
  ι := ℕ
  L := fun k => C.L (k + 3)
  e := fun {i j} h => C.e (by omega : i + 3 ≤ j + 3)
  e_id := fun h v => C.e_id _ v
  e_comp := fun h₁ h₂ v => C.e_comp _ _ v
  e_B := fun h a b => C.e_B _ a b
  e_H := fun h => C.e_H _
  e_F := fun h v => C.e_F _ v
  e_T := fun h p hp hq v => C.e_T _ p hp hq v
  first := 0
  first_le := fun i => Nat.zero_le i
  first_eq := C.eq167
  vis := fun k x => C.vis (k + 3) x
  vis_window := fun k x hx g hg => C.vis_window (k+3) x hx g hg
  vis_mono := fun {i j} h x => C.vis_mono (by omega) x
  vis_exhaust := fun x hx g hg hM => by
    obtain ⟨k, hk⟩ := C.vis_exhaust x hx g hg hM
    exact ⟨k, C.vis_mono (by omega : k ≤ k + 3) x hk⟩
  U := fun k x => C.U (k+3) x
  U_orth := fun k x hx g => C.U_orth (k+3) x hx g
  U_weil := fun k x hx g => C.U_weil (k+3) x hx g
  U_F := fun k x hx g => C.U_F (k+3) x hx g
  U_T := fun k x hx p hp g h hh => C.U_T (k+3) x hx p hp g h hh
  U_compat := fun {i j} h x g => C.U_compat _ x g

example (C : DimCascade) : RiemannHypothesis := RH.CascadeBridge.rh_of_cascadeBridge (toBridge C)
