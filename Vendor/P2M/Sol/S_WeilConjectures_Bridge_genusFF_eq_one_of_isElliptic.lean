import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_RiemannRochFLT
import Vendor.P2M.Theorems.Thm_WeierstrassCurve_Affine_genus_eq_one
import Vendor.P2M.Theorems.Thm_WeilConjectures_Bridge_genusFF_eq_genus
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_eq_genusFF_of_forall_ell_sub_ell_eq
import Vendor.P2M.Theorems.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_isSeparable
import P2M.Util -- rule WRAP: p2m_open

namespace P2MW.S_WeilConjectures_Bridge_genusFF_eq_one_of_isElliptic -- rule WRAP: raw platform solution laid under its own namespace (vendor_p2m.py)
p2m_open "WeilConjectures WeilConjectures.Bridge" -- rule WRAP: the root namespaces the file works in stay open
set_option linter.style.haveILetI false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open MonoidWithZeroHom
open WeilConjectures.Bridge
open scoped Polynomial RatFunc
variable {k : Type*} [Field k] [PerfectField k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
  (K : Type*) [Field K] [Algebra W.CoordinateRing K] [IsFractionRing W.CoordinateRing K]
  [Algebra k[X] K] [IsScalarTower k[X] W.CoordinateRing K]
  [Algebra k⟮X⟯ K] [IsScalarTower k[X] k⟮X⟯ K]
  [FunctionField k K] [Algebra.IsSeparable k⟮X⟯ K]
  [Algebra k K] [IsScalarTower k k[X] K] [FunctionField.IsFullConstantField k K]
include W
namespace WeilConjectures.Bridge
theorem _root_.P2MW.S_WeilConjectures_Bridge_genusFF_eq_one_of_isElliptic.solution : AlgebraicCurve.genusFF k K = 1 := by
  rw [genusFF_eq_genus k K]
  exact WeierstrassCurve.Affine.genus_eq_one W K
end WeilConjectures.Bridge
