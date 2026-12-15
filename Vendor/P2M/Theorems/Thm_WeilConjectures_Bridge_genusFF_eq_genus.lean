import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_RiemannRochFLT
import P2M.Util
import Vendor.P2M.Sol.S_WeilConjectures_Bridge_genusFF_eq_genus

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open scoped WithZero
open MonoidWithZeroHom
open WeilConjectures.Bridge
open scoped Polynomial RatFunc
variable (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [FunctionField.IsFullConstantField k K]

theorem WeilConjectures.Bridge.genusFF_eq_genus [PerfectField k] :
    AlgebraicCurve.genusFF k K = FunctionField.genus k K := by p2m_exact_reverting @_root_.P2MW.S_WeilConjectures_Bridge_genusFF_eq_genus.solution
