import Mathlib
import Vendor.P2M.Definitions.Def_RiemannRoch_WeilDifferentials
import P2M.Util
import Vendor.P2M.Sol.S_FunctionField_riemann_roch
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
open Chart
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable [Algebra k[X] K] [Algebra k⟮X⟯ K]
  [IsScalarTower k k[X] K] [IsScalarTower k[X] k⟮X⟯ K] [_root_.FunctionField k K]
  [Algebra.IsSeparable k⟮X⟯ K] [IsFullConstantField k K]

theorem FunctionField.riemann_roch {W : Divisor k K} (hW : IsCanonical k K W) (D : Divisor k K) :
    (ell k K D : ℤ) = D.deg + 1 - (genus k K : ℤ) + ell k K (W - D) := by p2m_exact_reverting @_root_.P2MW.S_FunctionField_riemann_roch.solution
