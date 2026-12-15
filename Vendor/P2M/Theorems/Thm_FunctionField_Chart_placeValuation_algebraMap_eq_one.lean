import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_Places
import P2M.Util
import Vendor.P2M.Sol.S_FunctionField_Chart_placeValuation_algebraMap_eq_one
/-
Contains code from riemann-roch-function-fields
(https://github.com/vaca22/riemann-roch-function-fields, commit dbca5bee),
Copyright (c) 2026 Guanghao Li, released under the Apache License 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
Modified: ported to Lean v4.33.1 / Mathlib 0df444a (module headers converted, some proofs
adapted to this Mathlib, a few names qualified, `picTorsor` omitted; statements unchanged), then
split into prove2.me definitions and theorems, with comments removed.
-/

open scoped nonZeroDivisors Polynomial RatFunc WithZero
open FunctionField
variable (k K : Type*) [Field k] [Field K]
open MonoidWithZeroHom
open FunctionField.Chart
attribute [local instance] FunctionField.Chart.instDecidableEqRatFuncRiemannRoch
variable [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k[X] k⟮X⟯ K] [FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K]
variable [Algebra k K] [IsScalarTower k k[X] K]

theorem FunctionField.Chart.placeValuation_algebraMap_eq_one (v : PlaceA k K) (c : kˣ) :
    placeValuation k K v (algebraMap k K (c : k)) = 1 := by p2m_exact_reverting @_root_.P2MW.S_FunctionField_Chart_placeValuation_algebraMap_eq_one.solution
