/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row13

namespace RHClose.HomShellData167

open Matrix

theorem certificate_hessian_symmetric_row_13 :
    ∀ j, (hessianRow13 j)ᵀ = hessianRow13 j :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
