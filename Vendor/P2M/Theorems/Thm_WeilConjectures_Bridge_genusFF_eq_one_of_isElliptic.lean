import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_RiemannRochFLT
import P2M.Util
import Vendor.P2M.Sol.S_WeilConjectures_Bridge_genusFF_eq_one_of_isElliptic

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

theorem WeilConjectures.Bridge.genusFF_eq_one_of_isElliptic : AlgebraicCurve.genusFF k K = 1 := by p2m_exact_reverting @_root_.P2MW.S_WeilConjectures_Bridge_genusFF_eq_one_of_isElliptic.solution
